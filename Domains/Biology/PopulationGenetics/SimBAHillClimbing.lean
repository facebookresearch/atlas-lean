/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.DominanceLD
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.UniformOn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Hill climbing on the signed cost graph for LD fitting

SimBA (Parida and Haiminen 2015) builds a binary haplotype matrix one column at a time. Given the
`n` rows `M i : Fin k → Fin 2` of `k` columns already built, it fits a new column
`y : Fin n → Fin 2` to target linkage disequilibria with each of them, by moving the `1`s of `y`
between rows. A pattern `Z : Fin k → Fin 2` of the assigned columns has `f(Z)` rows with a `0`
in the new column (`zeroCount`) and `t(Z)` rows with a `1` (`oneCount`). The move
`Move(Z₁ → Z₂, x)` (`IsMove`) puts a `1` in place of the `0` of `x` rows with pattern `Z₁`, and a
`0` in place of the `1` of `x` rows with pattern `Z₂`; it exists exactly when
`x ≤ min (f(Z₁), t(Z₂))` (`exists_isMove_iff`), and it changes the counts as the source's Eq. (8)
says (`IsMove.zeroCount_eq`, `IsMove.oneCount_eq`). The cost `c(a, b) = a - b` of a change of
position (`cost`) labels the edges of the signed cost graph for integer targets `G`
(`signedCostGraph`), and the observed linkage disequilibrium `D^obs_l` of column `l` with the new
column (`observedLD`) is the gametic linkage disequilibrium
`MathlibExt.Biology.StatisticalGenetics.DominanceLD.RandomUnion.ldD` of a row drawn uniformly at
random (`sampleUnion`).

## Main results

* `signedCostGraph_acyclic_and_move_invariants`: the signed cost graph is acyclic; every move
  keeps `f(Z) + t(Z)` for each pattern and `∑ Z, t(Z)`, so the minor allele frequency of the new
  column never changes; and, with at least one row, `D^obs_l` is given by Eq. (5) and a move
  changes `n D^obs_l` by `x c(Z₁[l], Z₂[l])`, the update of Eq. (9).

## Implementation notes

Acyclicity comes from the potential `∑ l, sign (G l) * Z[l]`, which drops by the number of nonzero
coordinates of the label along every edge. The invariants hold for every move, not only along the
edges of the signed cost graph. Moves change a count of rows `#{i | P (M i) (y i)}` by
`x (P(Z₁, 1) - P(Z₁, 0)) + x (P(Z₂, 0) - P(Z₂, 1))` (`IsMove.count_eq`), from which the changes of
`f`, `t`, the number of `1`s and `Q₁₀` follow. The running time of the hill climbing, linear in
`n` per column in the source (Lemma 3), depends on its hash tables and is not stated here.

## References

* L. Parida and N. Haiminen, *SimBA: simulation algorithm to fit extant-population distributions*,
  BMC Bioinformatics 16 (2015), 82, Problem k-CMP, Eqs. (5)–(9), Lemmas 1 and 2 and Corollary 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.SimBA

variable {n k : ℕ}

/-! ### The signed cost graph -/

-- The cost `c(a, b) = a - b` of a change of position: `c(0, 1) = -1`, `c(1, 0) = +1` and
-- `c(0, 0) = c(1, 1) = 0`.
def cost (a b : Fin 2) : ℤ := (a.val : ℤ) - b.val

-- The signed cost graph for the target deviations `G`: an edge `Z₁ → Z₂` between patterns of
-- the first `k` columns whenever every coordinate `c(Z₁[l], Z₂[l])` is `0` or has the sign of
-- `G l`, and some coordinate is not `0`.
def signedCostGraph (G : Fin k → ℤ) : Digraph (Fin k → Fin 2) where
  Adj Z₁ Z₂ := (∀ l, cost (Z₁ l) (Z₂ l) = 0 ∨ cost (Z₁ l) (Z₂ l) = (G l).sign) ∧
    ∃ l, cost (Z₁ l) (Z₂ l) ≠ 0

-- The cost is the difference of the indicators of position `1`.
theorem cost_eq_ite (a b : Fin 2) :
    cost a b = (if a = 1 then 1 else 0) - (if b = 1 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> rfl

instance (G : Fin k → ℤ) : DecidableRel (signedCostGraph G).Adj := fun _ _ => by
  unfold signedCostGraph
  infer_instance

-- The potential `∑ l, sign (G l) * Z[l]`, which drops by at least one along every edge.
private def potential (G : Fin k → ℤ) (Z : Fin k → Fin 2) : ℤ :=
  ∑ l, (G l).sign * (Z l).val

private theorem potential_lt_of_adj {G : Fin k → ℤ} {Z₁ Z₂ : Fin k → Fin 2}
    (h : (signedCostGraph G).Adj Z₁ Z₂) : potential G Z₂ < potential G Z₁ := by
  obtain ⟨hall, l₀, hl₀⟩ := h
  have hterm : ∀ l, 0 ≤ (G l).sign * cost (Z₁ l) (Z₂ l) := fun l => by
    rcases hall l with h | h
    · rw [h, mul_zero]
    · rw [h]
      exact mul_self_nonneg _
  have hpos : 0 < (G l₀).sign * cost (Z₁ l₀) (Z₂ l₀) := by
    rcases hall l₀ with h | h
    · exact absurd h hl₀
    · rw [h] at hl₀ ⊢
      exact mul_self_pos.mpr hl₀
  have hdiff : potential G Z₁ - potential G Z₂ = ∑ l, (G l).sign * cost (Z₁ l) (Z₂ l) := by
    simp only [potential, cost, ← Finset.sum_sub_distrib, mul_sub]
  have : 0 < ∑ l, (G l).sign * cost (Z₁ l) (Z₂ l) :=
    Finset.sum_pos' (fun l _ => hterm l) ⟨l₀, Finset.mem_univ _, hpos⟩
  linarith

private theorem potential_lt_of_transGen {G : Fin k → ℤ} {Z₁ Z₂ : Fin k → Fin 2}
    (h : Relation.TransGen (signedCostGraph G).Adj Z₁ Z₂) : potential G Z₂ < potential G Z₁ := by
  induction h with
  | single h => exact potential_lt_of_adj h
  | tail _ h ih => exact (potential_lt_of_adj h).trans ih

/-! ### Counts and moves -/

-- `f(Z)`: the number of rows with pattern `Z` in the first `k` columns and `0` in the new column.
def zeroCount (M : Fin n → Fin k → Fin 2) (y : Fin n → Fin 2) (Z : Fin k → Fin 2) : ℕ :=
  (Finset.univ.filter fun i => M i = Z ∧ y i = 0).card

-- `t(Z)`: the number of rows with pattern `Z` in the first `k` columns and `1` in the new column.
def oneCount (M : Fin n → Fin k → Fin 2) (y : Fin n → Fin 2) (Z : Fin k → Fin 2) : ℕ :=
  (Finset.univ.filter fun i => M i = Z ∧ y i = 1).card

-- The number of `1`s in a column.
def onesCount (y : Fin n → Fin 2) : ℕ := (Finset.univ.filter fun i => y i = 1).card

-- The minor allele frequency of a column: the proportion of `1`s in it.
noncomputable def alleleFreq (y : Fin n → Fin 2) : ℝ := onesCount y / n

-- `Move(Z₁ → Z₂, x)`: the column `y'` is obtained from `y` by setting to `1` the entries of `x`
-- rows with pattern `Z₁` whose entry is `0`, and to `0` the entries of `x` rows with pattern
-- `Z₂` whose entry is `1`.
def IsMove (M : Fin n → Fin k → Fin 2) (Z₁ Z₂ : Fin k → Fin 2) (x : ℕ) (y y' : Fin n → Fin 2) :
    Prop :=
  ∃ A B : Finset (Fin n), A.card = x ∧ B.card = x ∧ (∀ i ∈ A, M i = Z₁ ∧ y i = 0) ∧
    (∀ i ∈ B, M i = Z₂ ∧ y i = 1) ∧ ∀ i, y' i = if i ∈ A then 1 else if i ∈ B then 0 else y i

-- A count of rows, as a sum of indicators.
private theorem card_filter_eq_sum (p : Fin n → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℤ) = ∑ i, if p i then 1 else 0 := by
  rw [Finset.card_filter]
  push_cast
  rfl

-- The change of a sum `∑ i, φ i (y i)` when the entries of `y` on `A`, which are `0`, are set to
-- `1` and those on `B`, which are `1`, are set to `0`.
private theorem sum_move {A B : Finset (Fin n)} {y y' : Fin n → Fin 2}
    (hA : ∀ i ∈ A, y i = 0) (hB : ∀ i ∈ B, y i = 1)
    (hy' : ∀ i, y' i = if i ∈ A then 1 else if i ∈ B then 0 else y i) (φ : Fin n → Fin 2 → ℤ) :
    ∑ i, φ i (y' i) = ∑ i, φ i (y i) + ∑ i ∈ A, (φ i 1 - φ i 0) + ∑ i ∈ B, (φ i 0 - φ i 1) := by
  have hdisj : ∀ i ∈ A, i ∉ B := fun i hiA hiB => by
    have h0 := hA i hiA
    have h1 := hB i hiB
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hpt : ∀ i, φ i (y' i) = φ i (y i) + (if i ∈ A then φ i 1 - φ i 0 else 0) +
      (if i ∈ B then φ i 0 - φ i 1 else 0) := by
    intro i
    rw [hy' i]
    by_cases hiA : i ∈ A
    · simp [hiA, hdisj i hiA, hA i hiA]
    · by_cases hiB : i ∈ B
      · simp [hiA, hiB, hB i hiB]
      · simp [hiA, hiB]
  rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter]

-- The change of a count of rows `#{i | P i (y i)}` under a move.
private theorem IsMove.count_eq {M : Fin n → Fin k → Fin 2} {Z₁ Z₂ : Fin k → Fin 2} {x : ℕ}
    {y y' : Fin n → Fin 2} (h : IsMove M Z₁ Z₂ x y y') (P : (Fin k → Fin 2) → Fin 2 → Prop)
    [∀ Z v, Decidable (P Z v)] :
    ((Finset.univ.filter fun i => P (M i) (y' i)).card : ℤ) =
      (Finset.univ.filter fun i => P (M i) (y i)).card +
        x * ((if P Z₁ 1 then 1 else 0) - (if P Z₁ 0 then 1 else 0)) +
        x * ((if P Z₂ 0 then 1 else 0) - (if P Z₂ 1 then 1 else 0)) := by
  obtain ⟨A, B, hAx, hBx, hA, hB, hy'⟩ := h
  rw [card_filter_eq_sum, card_filter_eq_sum,
    sum_move (fun i hi => (hA i hi).2) (fun i hi => (hB i hi).2) hy'
      (fun i v => if P (M i) v then 1 else 0)]
  have hsA : ∑ i ∈ A, ((if P (M i) 1 then (1 : ℤ) else 0) - (if P (M i) 0 then 1 else 0)) =
      x * ((if P Z₁ 1 then 1 else 0) - (if P Z₁ 0 then 1 else 0)) := by
    rw [Finset.sum_eq_card_nsmul (b := (if P Z₁ 1 then (1 : ℤ) else 0) - (if P Z₁ 0 then 1 else 0))
      fun i hi => by rw [(hA i hi).1], hAx, nsmul_eq_mul]
  have hsB : ∑ i ∈ B, ((if P (M i) 0 then (1 : ℤ) else 0) - (if P (M i) 1 then 1 else 0)) =
      x * ((if P Z₂ 0 then 1 else 0) - (if P Z₂ 1 then 1 else 0)) := by
    rw [Finset.sum_eq_card_nsmul (b := (if P Z₂ 0 then (1 : ℤ) else 0) - (if P Z₂ 1 then 1 else 0))
      fun i hi => by rw [(hB i hi).1], hBx, nsmul_eq_mul]
  rw [hsA, hsB]

-- A move lowers `f(Z₁)` by `x` and raises `f(Z₂)` by `x` (Eq. 8).
theorem IsMove.zeroCount_eq {M : Fin n → Fin k → Fin 2} {Z₁ Z₂ : Fin k → Fin 2} {x : ℕ}
    {y y' : Fin n → Fin 2} (h : IsMove M Z₁ Z₂ x y y') (Z : Fin k → Fin 2) :
    (zeroCount M y' Z : ℤ) =
      zeroCount M y Z - x * (if Z₁ = Z then 1 else 0) + x * (if Z₂ = Z then 1 else 0) := by
  have := h.count_eq fun Z' v => Z' = Z ∧ v = 0
  simp only [zeroCount]
  rw [this]
  by_cases h₁ : Z₁ = Z <;> by_cases h₂ : Z₂ = Z <;> simp [h₁, h₂, sub_eq_add_neg]

-- A move raises `t(Z₁)` by `x` and lowers `t(Z₂)` by `x` (Eq. 8).
theorem IsMove.oneCount_eq {M : Fin n → Fin k → Fin 2} {Z₁ Z₂ : Fin k → Fin 2} {x : ℕ}
    {y y' : Fin n → Fin 2} (h : IsMove M Z₁ Z₂ x y y') (Z : Fin k → Fin 2) :
    (oneCount M y' Z : ℤ) =
      oneCount M y Z + x * (if Z₁ = Z then 1 else 0) - x * (if Z₂ = Z then 1 else 0) := by
  have := h.count_eq fun Z' v => Z' = Z ∧ v = 1
  simp only [oneCount]
  rw [this]
  by_cases h₁ : Z₁ = Z <;> by_cases h₂ : Z₂ = Z <;> simp [h₁, h₂, sub_eq_add_neg]

-- `f(Z) + t(Z)` is the number of rows with pattern `Z`, whatever the new column.
theorem zeroCount_add_oneCount (M : Fin n → Fin k → Fin 2) (y : Fin n → Fin 2)
    (Z : Fin k → Fin 2) :
    zeroCount M y Z + oneCount M y Z = (Finset.univ.filter fun i => M i = Z).card := by
  have h : ∀ i, (M i = Z ∧ y i = 0 ∨ M i = Z ∧ y i = 1) ↔ M i = Z := fun i => by
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases Fin.exists_fin_two.mp ⟨y i, rfl⟩ with hy | hy
      · exact .inl ⟨h, hy⟩
      · exact .inr ⟨h, hy⟩
  rw [zeroCount, oneCount, ← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · simp only [h]
  · exact Finset.disjoint_filter.mpr fun i _ h₀ h₁ => by
      rw [h₀.2] at h₁
      exact absurd h₁.2 (by decide)

-- `∑ Z, t(Z)` is the number of `1`s in the new column.
theorem sum_oneCount (M : Fin n → Fin k → Fin 2) (y : Fin n → Fin 2) :
    ∑ Z, oneCount M y Z = onesCount y := by
  simp only [oneCount, onesCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hy : y i = 1 <;> simp [hy]

-- A move does not change the number of `1`s in the new column.
theorem IsMove.onesCount_eq {M : Fin n → Fin k → Fin 2} {Z₁ Z₂ : Fin k → Fin 2} {x : ℕ}
    {y y' : Fin n → Fin 2} (h : IsMove M Z₁ Z₂ x y y') : onesCount y' = onesCount y := by
  have := h.count_eq fun _ v => v = 1
  simp only [onesCount]
  have h' : ((Finset.univ.filter fun i => y' i = 1).card : ℤ) =
      (Finset.univ.filter fun i => y i = 1).card := by
    rw [this]
    simp
  exact_mod_cast h'

-- A move `Move(Z₁ → Z₂, x)` exists exactly when `x ≤ min (f(Z₁), t(Z₂))`.
theorem exists_isMove_iff (M : Fin n → Fin k → Fin 2) (Z₁ Z₂ : Fin k → Fin 2) (x : ℕ)
    (y : Fin n → Fin 2) :
    (∃ y', IsMove M Z₁ Z₂ x y y') ↔ x ≤ min (zeroCount M y Z₁) (oneCount M y Z₂) := by
  constructor
  · rintro ⟨y', A, B, hAx, hBx, hA, hB, -⟩
    refine le_min ?_ ?_
    · rw [← hAx]
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA i hi⟩
    · rw [← hBx]
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB i hi⟩
  · intro hx
    obtain ⟨A, hA, hAx⟩ := Finset.exists_subset_card_eq (le_min_iff.mp hx).1
    obtain ⟨B, hB, hBx⟩ := Finset.exists_subset_card_eq (le_min_iff.mp hx).2
    exact ⟨fun i => if i ∈ A then 1 else if i ∈ B then 0 else y i, A, B, hAx, hBx,
      fun i hi => (Finset.mem_filter.mp (hA hi)).2, fun i hi => (Finset.mem_filter.mp (hB hi)).2,
      fun _ => rfl⟩

/-! ### Observed linkage disequilibrium -/

-- The uniform distribution on the rows.
noncomputable abbrev rowLaw (n : ℕ) : Measure (Fin n) := uniformOn Set.univ

private theorem integral_rowLaw [NeZero n] (f : Fin n → ℝ) :
    ∫ i, f i ∂rowLaw n = (∑ i, f i) / n := by
  rw [integral_fintype (.of_finite)]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
    smul_eq_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_div]
  simp only [ENNReal.toReal_one, ENNReal.toReal_natCast]
  ring

-- Two haplotypes drawn independently and uniformly from the rows, the codings of the two loci
-- being the columns `a` and `b`.
noncomputable def sampleUnion [NeZero n] (a b : Fin n → Fin 2) :
    MathlibExt.Biology.StatisticalGenetics.DominanceLD.RandomUnion ((rowLaw n).prod (rowLaw n))
    where
  x1 ω := (a ω.1).val
  y1 ω := (b ω.1).val
  x2 ω := (a ω.2).val
  y2 ω := (b ω.2).val
  memLp_x1 := .of_bound .of_discrete 1 (ae_of_all _ fun ω => by
    have := (a ω.1).isLt
    simp only [Real.norm_natCast]
    exact_mod_cast Nat.lt_succ_iff.mp this)
  memLp_y1 := .of_bound .of_discrete 1 (ae_of_all _ fun ω => by
    have := (b ω.1).isLt
    simp only [Real.norm_natCast]
    exact_mod_cast Nat.lt_succ_iff.mp this)
  memLp_x2 := .of_bound .of_discrete 1 (ae_of_all _ fun ω => by
    have := (a ω.2).isLt
    simp only [Real.norm_natCast]
    exact_mod_cast Nat.lt_succ_iff.mp this)
  memLp_y2 := .of_bound .of_discrete 1 (ae_of_all _ fun ω => by
    have := (b ω.2).isLt
    simp only [Real.norm_natCast]
    exact_mod_cast Nat.lt_succ_iff.mp this)
  indep := indepFun_prod (X := fun i => (((a i).val : ℝ), ((b i).val : ℝ)))
    (Y := fun i => (((a i).val : ℝ), ((b i).val : ℝ))) .of_discrete .of_discrete
  ident := by
    have h : IdentDistrib (Prod.fst : Fin n × Fin n → Fin n) Prod.snd
        ((rowLaw n).prod (rowLaw n)) ((rowLaw n).prod (rowLaw n)) :=
      ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by simp⟩
    exact h.comp (u := fun i => (((a i).val : ℝ), ((b i).val : ℝ))) .of_discrete

-- `D^obs_l`: the gametic linkage disequilibrium between column `l` and the new column, for a
-- haplotype drawn uniformly from the rows; it is `0` when there are no rows.
noncomputable def observedLD (M : Fin n → Fin k → Fin 2) (y : Fin n → Fin 2) (l : Fin k) : ℝ :=
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    (sampleUnion (fun i => M i l) y).ldD

-- A count of rows, as a real sum of indicators.
private theorem card_filter_eq_sum_real (p : Fin n → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ i, if p i then 1 else 0 := by
  rw [Finset.card_filter]
  push_cast
  rfl

private theorem val_eq_ite (v : Fin 2) : ((v.val : ℕ) : ℝ) = if v = 1 then 1 else 0 := by
  fin_cases v <;> simp

private theorem ite_and_eq (a b : Fin 2) :
    (if a = 1 ∧ b = 0 then (1 : ℝ) else 0) = (a.val : ℝ) * (1 - (b.val : ℝ)) := by
  fin_cases a <;> fin_cases b <;> simp

-- Eq. (5): `D^obs_l = (n p_l (1 - p_{k+1}) - Q₁₀) / n`.
theorem observedLD_eq_counts (M : Fin n → Fin k → Fin 2) (y : Fin n → Fin 2) (l : Fin k)
    (hn : 0 < n) :
    observedLD M y l = 1 / n * (n * (((Finset.univ.filter fun i => M i l = 1).card : ℝ) / n) *
      (1 - alleleFreq y) - (Finset.univ.filter fun i => M i l = 1 ∧ y i = 0).card) := by
  have hn' : n ≠ 0 := hn.ne'
  have : NeZero n := ⟨hn'⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn'
  have hfun : ∀ f : Fin n → ℝ,
      ∫ ω, f ω.1 ∂((rowLaw n).prod (rowLaw n)) = (∑ i, f i) / n := fun f => by
    rw [integral_fun_fst]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    exact integral_rowLaw f
  set a : Fin n → ℝ := fun i => ((M i l).val : ℝ) with ha
  set b : Fin n → ℝ := fun i => ((y i).val : ℝ) with hb
  have hLD : observedLD M y l = (∑ i, (a i - (∑ j, a j) / n) * (b i - (∑ j, b j) / n)) / n := by
    simp only [observedLD, hn', ↓reduceDIte,
      MathlibExt.Biology.StatisticalGenetics.DominanceLD.RandomUnion.ldD,
      MathlibExt.Biology.StatisticalGenetics.DominanceLD.RandomUnion.freqA,
      MathlibExt.Biology.StatisticalGenetics.DominanceLD.RandomUnion.freqB, sampleUnion]
    rw [hfun (fun i => ((M i l).val : ℝ)), hfun (fun i => ((y i).val : ℝ))]
    exact hfun fun i => (a i - (∑ j, a j) / n) * (b i - (∑ j, b j) / n)
  have hA : ((Finset.univ.filter fun i => M i l = 1).card : ℝ) = ∑ i, a i := by
    rw [card_filter_eq_sum_real]
    exact Finset.sum_congr rfl fun i _ => (val_eq_ite _).symm
  have hB : (onesCount y : ℝ) = ∑ i, b i := by
    rw [onesCount, card_filter_eq_sum_real]
    exact Finset.sum_congr rfl fun i _ => (val_eq_ite _).symm
  have hQ : ((Finset.univ.filter fun i => M i l = 1 ∧ y i = 0).card : ℝ) =
      ∑ i, a i - ∑ i, a i * b i := by
    rw [card_filter_eq_sum_real, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [ite_and_eq]; ring
  have hsum : ∑ i, (a i - (∑ j, a j) / n) * (b i - (∑ j, b j) / n) =
      ∑ i, a i * b i - (∑ i, a i) * (∑ i, b i) / n := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hLD, hsum, hA, hQ, alleleFreq, hB]
  field_simp
  ring

-- A move changes `n D^obs_l` by `x c(Z₁[l], Z₂[l])` (Eq. 9).
theorem IsMove.mul_observedLD_eq {M : Fin n → Fin k → Fin 2} {Z₁ Z₂ : Fin k → Fin 2} {x : ℕ}
    {y y' : Fin n → Fin 2} (h : IsMove M Z₁ Z₂ x y y') (l : Fin k) (hn : 0 < n) :
    n * observedLD M y' l = n * observedLD M y l + x * cost (Z₁ l) (Z₂ l) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hq : alleleFreq y' = alleleFreq y := by rw [alleleFreq, alleleFreq, h.onesCount_eq]
  have hQ := h.count_eq fun Z v => Z l = 1 ∧ v = 0
  have hQR : ((Finset.univ.filter fun i => M i l = 1 ∧ y' i = 0).card : ℝ) =
      (Finset.univ.filter fun i => M i l = 1 ∧ y i = 0).card - x * cost (Z₁ l) (Z₂ l) := by
    have hQ' : ((Finset.univ.filter fun i => M i l = 1 ∧ y' i = 0).card : ℤ) =
        (Finset.univ.filter fun i => M i l = 1 ∧ y i = 0).card - x * cost (Z₁ l) (Z₂ l) := by
      rw [hQ, cost_eq_ite]
      by_cases h₁ : Z₁ l = 1 <;> by_cases h₂ : Z₂ l = 1 <;> simp [h₁, h₂, sub_eq_add_neg]
    exact_mod_cast hQ'
  rw [observedLD_eq_counts M y' l hn, observedLD_eq_counts M y l hn, hq, hQR]
  field_simp
  ring

/-! ### Main result -/

/-- **The signed cost graph is acyclic, and moves keep the minor allele frequency.** Let a binary
matrix have $n$ rows (haplotypes), $k$ assigned columns $j_1, \dots, j_k$ and a new column
$j_{k+1}$. For a pattern $Z \in \{0, 1\}^k$ of the assigned columns, let $f(Z)$ and $t(Z)$ count
the rows with pattern $Z$ and a $0$, respectively a $1$, in the new column. Let
$c(0, 1) = -1$, $c(1, 0) = +1$ and $c(0, 0) = c(1, 1) = 0$. For integer targets
$G_1, \dots, G_k$, the signed cost graph has the $2^k$ patterns as vertices and an edge
$Z_1 \to Z_2$ when every $c(Z_1[l], Z_2[l])$ is $0$ or has the sign of $G_l$ (so it is $0$ when
$G_l = 0$) and some $c(Z_1[l], Z_2[l])$ is not $0$. For patterns $Z_1, Z_2$ and $x \ge 0$, the
move $\mathrm{Move}(Z_1 \to Z_2, x)$ changes the new column by putting a $1$ in place of the $0$
of $x$ rows with pattern $Z_1$, and a $0$ in place of the $1$ of $x$ rows with pattern $Z_2$,
leaving the other rows unchanged. Let $p_l$ and $p_{k+1}$ be the proportions of $1$s in the
columns $j_l$ and $j_{k+1}$, $Q_{10}$ the number of rows with a $1$ in column $j_l$ and a $0$ in
the new column, and $D^{\mathrm{obs}}_l$ the gametic linkage disequilibrium of columns $j_l$ and
$j_{k+1}$ for a row drawn uniformly at random. Then:

1. the signed cost graph has no directed cycle;
2. every move leaves $f(Z) + t(Z)$ unchanged for each pattern $Z$, and leaves
   $\sum_Z t(Z)$ unchanged;
3. after any finite sequence of moves, $\sum_Z t(Z)$ is the number $n_1$ of $1$s in the new
   column before the moves, and the proportion of $1$s in the new column, its minor allele
   frequency, is the same as before the moves;
4. if $n \ge 1$, then $D^{\mathrm{obs}}_l = \frac{1}{n}\bigl(n p_l (1 - p_{k+1}) - Q_{10}\bigr)$,
   and every move $\mathrm{Move}(Z_1 \to Z_2, x)$ adds $x\,c(Z_1[l], Z_2[l])$ to
   $n D^{\mathrm{obs}}_l$, for every assigned column $j_l$.

Source's version: Parida and Haiminen state the second and third statements for the moves of
their hill climbing, which follow edges of the signed cost graph (Lemma 2 and Corollary 1,
pp. 4–5).

Source: L. Parida and N. Haiminen, *SimBA: simulation algorithm to fit extant-population
distributions*, BMC Bioinformatics 16 (2015), 82: Problem k-CMP and Eq. (5), p. 3; the cost
graph, Eqs. (6)–(9), Lemmas 1 and 2 and Corollary 1, pp. 4–5, with the edges of the signed cost
graph read as in its instances in Figures 2 and 3. In the fourth statement the formula for
$D^{\mathrm{obs}}_l$ is Eq. (5), and the change of $n D^{\mathrm{obs}}_l$ under a move is derived
here; the source writes that its cost function tracks the LD deviations exactly (p. 4), and its
Eq. (9) adds $x\,c(Z_1[l], Z_2[l])$ to a running value $G^t_l$ at each move. -/
theorem signedCostGraph_acyclic_and_move_invariants (M : Fin n → Fin k → Fin 2) (G : Fin k → ℤ) :
    (∀ Z, ¬Relation.TransGen (signedCostGraph G).Adj Z Z) ∧
    (∀ (Z₁ Z₂ : Fin k → Fin 2) (x : ℕ) (y y' : Fin n → Fin 2), IsMove M Z₁ Z₂ x y y' →
      (∀ Z, zeroCount M y' Z + oneCount M y' Z = zeroCount M y Z + oneCount M y Z) ∧
        ∑ Z, oneCount M y' Z = ∑ Z, oneCount M y Z) ∧
    (∀ y₀ y : Fin n → Fin 2,
      Relation.ReflTransGen (fun y y' => ∃ Z₁ Z₂ x, IsMove M Z₁ Z₂ x y y') y₀ y →
        ∑ Z, oneCount M y Z = onesCount y₀ ∧ alleleFreq y = alleleFreq y₀) ∧
    (0 < n →
      (∀ (y : Fin n → Fin 2) (l : Fin k), observedLD M y l =
        1 / n * (n * (((Finset.univ.filter fun i => M i l = 1).card : ℝ) / n) *
          (1 - alleleFreq y) - (Finset.univ.filter fun i => M i l = 1 ∧ y i = 0).card)) ∧
      ∀ (Z₁ Z₂ : Fin k → Fin 2) (x : ℕ) (y y' : Fin n → Fin 2), IsMove M Z₁ Z₂ x y y' →
        ∀ l, n * observedLD M y' l = n * observedLD M y l + x * cost (Z₁ l) (Z₂ l)) := by
  refine ⟨fun Z h => (potential_lt_of_transGen h).false, fun Z₁ Z₂ x y y' h =>
    ⟨fun Z => by rw [zeroCount_add_oneCount, zeroCount_add_oneCount], by
      rw [sum_oneCount, sum_oneCount, h.onesCount_eq]⟩, fun y₀ y h => ?_,
    fun hn => ⟨fun y l => observedLD_eq_counts M y l hn,
      fun Z₁ Z₂ x y y' h l => h.mul_observedLD_eq l hn⟩⟩
  have hones : onesCount y = onesCount y₀ := by
    induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨Z₁, Z₂, x, h⟩ := h
      exact h.onesCount_eq.trans ih
  exact ⟨by rw [sum_oneCount, hones], by rw [alleleFreq, alleleFreq, hones]⟩

end Domains.Biology.PopulationGenetics.SimBA
