/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.ContextPairHMM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathlibExt.Dynamics.Ergodic.Kingman
import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Convergence of the normalized criterion

Arribas-Gil and Matias (arXiv:1107.2798, 2011), Section 3, Theorem, part i): for the
context-dependent pair HMM, the normalized criterion `t⁻¹ w_t(θ)` along the true alignment
converges almost surely and in `L¹` to the limit of `t⁻¹ E w_t(θ)`.

## Proof

The columns read by the hidden path form a Markov chain on the finite set of columns, whose
transition weights are all positive on the valid columns. It starts from the law of the first
column (`ContextPairHMM.toAutomaton`), which in general is not stationary. We push the observed
process forward to the path space of columns and reweight its first coordinate by the ratio of a
stationary law of the column chain (`FiniteMarkovChainConvergence.exists_stationary`) to the law
of the first column. The new measure is invariant under the shift, and the old one is absolutely
continuous with respect to it. A Doeblin lower bound on the transitions gives ergodicity, by
approximating invariant sets with cylinders. The criterion is superadditive up to the constant
`2 log δ` (`ContextPairHMM.Param.criterion_append_ge`) and bounded by a multiple of `t`, so
Kingman's subadditive ergodic theorem
(`MathlibExt.Dynamics.Ergodic.KingmanWanted.kingman_subadditive`) and ergodicity give an almost
surely constant limit. Almost sure convergence carries over to the observed process, and
dominated convergence gives the `L¹` convergence and the convergence of the expectations.

## Main statements

* `tendsto_pathCriterion_div`: part i) of the theorem.

## References

* A. Arribas-Gil and C. Matias, *A context dependent pair hidden Markov model for statistical
  alignment*, arXiv:1107.2798 (2011), Section 3, Theorem, part i).
* J. F. C. Kingman, *The ergodic theory of subadditive stochastic processes*, J. Roy. Statist.
  Soc. Ser. B 30 (1968), 499–510.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

open MeasureTheory Filter Topology
open Cslib.Algorithms.Lean Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM

variable {α : Type*}

/-- The parameter set `Θ₀` of the source: the rows of `π` and the laws of `θ` have total mass
`1` (`Param.IsStochastic`), `θ` satisfies the identifiability conditions (i)–(iii)
(`Param.Identifiable`), and all coordinates of `θ` are positive (`Param.Pos`). -/
def InThetaZero [Fintype α] (θ : Param α) : Prop :=
  θ.IsStochastic ∧ θ.Identifiable ∧ θ.Pos

/-- **The law of the observed process.** For random steps `e`, random letter sequences `x`, `y`
on `(Ω, P)` and a parameter `θ`: for every `t` and every list of columns `A` of length `t`, the
event that the first `t` steps with the letters they read form `A` is measurable, and its
probability is the joint weight `θ.toHMM.alignProb A`. -/
def IsPathLaw {Ω : Type*} [MeasurableSpace Ω] (θ : Param α) (P : Measure Ω)
    (e : Ω → ℕ → PairState) (x y : Ω → ℕ → α) : Prop :=
  ∀ (t : ℕ) (A : Alignment α), A.length = t →
    MeasurableSet {ω | pathAlignment (e ω) (x ω) (y ω) t = A} ∧
      P.real {ω | pathAlignment (e ω) (x ω) (y ω) t = A} = θ.toHMM.alignProb A

/-! ### Finiteness bounds -/

private theorem exists_pos_le {β : Type*} [Finite β] (f : β → ℝ) (hf : ∀ b, 0 < f b) :
    ∃ δ > 0, ∀ b, δ ≤ f b := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact ⟨1, one_pos, fun b => isEmptyElim b⟩
  · obtain ⟨b₀, hb₀⟩ := Finite.exists_min f
    exact ⟨f b₀, hf b₀, hb₀⟩

private theorem exists_le_of_finite {β : Type*} [Finite β] (f : β → ℝ) : ∃ B, ∀ b, f b ≤ B := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact ⟨0, fun b => isEmptyElim b⟩
  · obtain ⟨b₀, hb₀⟩ := Finite.exists_max f
    exact ⟨f b₀, hb₀⟩

private theorem exists_ge [Finite α] {θ : Param α} (hp : θ.Pos) : ∃ δ > 0, θ.Ge δ := by
  let ps : Fin 3 → PairState := ![.M, .X, .Y]
  have hps : ∀ s, ∃ i, ps i = s := by
    intro s; cases s
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  obtain ⟨d1, h1, k1⟩ := exists_pos_le (fun p : Fin 3 × Fin 3 => θ.trans (ps p.1) (ps p.2))
    (fun p => hp.trans _ _)
  obtain ⟨d2, h2, k2⟩ := exists_pos_le θ.f hp.f
  obtain ⟨d3, h3, k3⟩ := exists_pos_le θ.g hp.g
  obtain ⟨d4, h4, k4⟩ := exists_pos_le (fun p : α × α => θ.h p.1 p.2) (fun p => hp.h _ _)
  obtain ⟨d5, h5, k5⟩ := exists_pos_le
    (fun p : α × α × α × α => θ.hCtx p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p => hp.hCtx _ _ _ _)
  refine ⟨min (min (min d1 d2) (min d3 d4)) d5,
    lt_min (lt_min (lt_min h1 h2) (lt_min h3 h4)) h5, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s t
    obtain ⟨i, rfl⟩ := hps s
    obtain ⟨j, rfl⟩ := hps t
    exact (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (k1 (i, j))))
  · exact fun a =>
      (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (k2 a)))
  · exact fun b =>
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (k3 b)))
  · exact fun a b =>
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (k4 (a, b))))
  · exact fun a b c d => (min_le_right _ _).trans (k5 (a, b, c, d))

/-! ### The weights of the column chain -/

private theorem weight_nonneg' {θ : Param α} (hp : θ.Pos) (q : Option (Option α × Option α))
    (c : Option α × Option α) : 0 ≤ θ.toHMM.toAutomaton.weight q c := by
  have := alignWeight_nonneg hp.toHMM.nonneg [c] q
  simpa [AlignmentAutomaton.alignWeight, toAutomaton] using this

private theorem weight_pos' {θ : Param α} (hp : θ.Pos) (q : Option (Option α × Option α))
    (c : Option α × Option α) (hc : c ≠ (none, none)) : 0 < θ.toHMM.toAutomaton.weight q c := by
  have := alignWeight_pos hp.toHMM [c] (by simpa using hc) q
  simpa [AlignmentAutomaton.alignWeight, toAutomaton] using this

private theorem weight_none_none (θ : Param α) (q : Option (Option α × Option α)) :
    θ.toHMM.toAutomaton.weight q (none, none) = 0 := by
  simp [toAutomaton, emit]

private theorem treeTotal_pos' {π : PairState → PairState → ℝ} (hπ : ∀ s t, 0 < π s t) :
    0 < PairState.treeTotal π := by
  have h := fun s t u v => mul_pos (hπ s t) (hπ u v)
  simp only [PairState.treeTotal, PairState.treeWeight]
  linarith [h .X .M .Y .M, h .X .Y .Y .M, h .Y .X .X .M, h .M .X .Y .X, h .M .Y .Y .X,
    h .Y .M .M .X, h .M .Y .X .Y, h .M .X .X .Y, h .X .M .M .Y]

private theorem sum_weight [Fintype α] {θ : Param α} (hs : θ.IsStochastic) (hp : θ.Pos)
    (q : Option (Option α × Option α)) :
    ∑ c : Option α × Option α, θ.toHMM.toAutomaton.weight q c = 1 := by
  have hM : ∑ a, ∑ b, θ.toHMM.matchEmit q a b = 1 := by
    rcases q with _ | ⟨_ | c, _ | d⟩ <;> simp only [matchEmit]
    · exact hs.h_sum
    · exact hs.h_sum
    · exact hs.h_sum
    · exact hs.h_sum
    · exact hs.hCtx_sum c d
  have hS : θ.toHMM.stepWeight q .M + θ.toHMM.stepWeight q .X +
      θ.toHMM.stepWeight q .Y = 1 := by
    rcases q with _ | p
    · exact PairState.stationaryDist_sum (treeTotal_pos' hp.trans).ne'
    · exact hs.trans_sum _
  simp only [toAutomaton, Fintype.sum_prod_type, Fintype.sum_option, emit, colState,
    Finset.sum_add_distrib, ← Finset.mul_sum, hM]
  simp only [Param.toHMM, hs.f_sum, hs.g_sum] at hS ⊢
  linarith

/-! ### A stationary law of the column chain -/

private theorem exists_stat [Fintype α] {θ : Param α} (hs : θ.IsStochastic) (hp : θ.Pos) :
    ∃ π : Option α × Option α → ℝ, (∀ c, 0 ≤ π c) ∧ ∑ c, π c = 1 ∧
      ∀ c, ∑ p, π p * θ.toHMM.toAutomaton.weight (some p) c = π c := by
  classical
  obtain ⟨π, h0, h1, h2⟩ := MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary
    (S := Option α × Option α) (P := fun p c => θ.toHMM.toAutomaton.weight (some p) c)
    (Matrix.mem_rowStochastic_iff_sum.2
      ⟨fun p c => weight_nonneg' hp _ _, fun p => sum_weight hs hp _⟩)
  refine ⟨π, h0, h1, fun c => ?_⟩
  have := congrFun h2 c
  simpa [Matrix.vecMul, dotProduct] using this

private theorem stat_pos [Fintype α] {θ : Param α} (hp : θ.Pos) {π : Option α × Option α → ℝ}
    (hπ0 : ∀ c, 0 ≤ π c) (hπ1 : ∑ c, π c = 1)
    (hπK : ∀ c, ∑ p, π p * θ.toHMM.toAutomaton.weight (some p) c = π c)
    {c : Option α × Option α} (hc : c ≠ (none, none)) : 0 < π c := by
  obtain ⟨p, hp'⟩ : ∃ p, 0 < π p := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have : ∑ c, π c ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  rw [← hπK c]
  exact lt_of_lt_of_le (mul_pos hp' (weight_pos' hp _ c hc))
    (Finset.single_le_sum (f := fun p => π p * θ.toHMM.toAutomaton.weight (some p) c)
      (fun i _ => mul_nonneg (hπ0 i) (weight_nonneg' hp _ _)) (Finset.mem_univ p))

private theorem stat_none_none [Fintype α] {θ : Param α} {π : Option α × Option α → ℝ}
    (hπK : ∀ c, ∑ p, π p * θ.toHMM.toAutomaton.weight (some p) c = π c) :
    π (none, none) = 0 := by
  rw [← hπK]
  simp [weight_none_none]

private theorem stat_le_one [Fintype α] {π : Option α × Option α → ℝ}
    (hπ0 : ∀ c, 0 ≤ π c) (hπ1 : ∑ c, π c = 1) (c : Option α × Option α) : π c ≤ 1 :=
  hπ1 ▸ Finset.single_le_sum (fun i _ => hπ0 i) (Finset.mem_univ c)

private theorem exists_kappa [Fintype α] {θ : Param α} (hp : θ.Pos)
    {π : Option α × Option α → ℝ} (hπ0 : ∀ c, 0 ≤ π c) (hπ1 : ∑ c, π c = 1)
    (hπK : ∀ c, ∑ p, π p * θ.toHMM.toAutomaton.weight (some p) c = π c) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ q c, κ * π c ≤ θ.toHMM.toAutomaton.weight q c := by
  obtain ⟨κ₀, hκ₀, hk⟩ := exists_pos_le
    (fun p : {p : Option (Option α × Option α) × (Option α × Option α) //
      p.2 ≠ (none, none)} => θ.toHMM.toAutomaton.weight p.1.1 p.1.2)
    (fun p => weight_pos' hp _ _ p.2)
  refine ⟨min κ₀ 1, lt_min hκ₀ one_pos, min_le_right _ _, fun q c => ?_⟩
  by_cases hc : c = (none, none)
  · subst hc
    rw [stat_none_none hπK, mul_zero]
    exact weight_nonneg' hp _ _
  · calc min κ₀ 1 * π c ≤ κ₀ * 1 :=
          mul_le_mul (min_le_left _ _) (stat_le_one hπ0 hπ1 c) (hπ0 c) hκ₀.le
      _ ≤ _ := by rw [mul_one]; exact hk ⟨(q, c), hc⟩

/-- The stationary weight of a list of columns: the stationary law of the first column times the
weights of the following columns. -/
private noncomputable def stat (θ : Param α) (π : Option α × Option α → ℝ) :
    List (Option α × Option α) → ℝ
  | [] => 1
  | c :: L => π c * θ.toHMM.toAutomaton.alignWeight (some c) L

private theorem stat_nonneg {θ : Param α} (hp : θ.Pos) {π : Option α × Option α → ℝ}
    (hπ0 : ∀ c, 0 ≤ π c) : ∀ L, 0 ≤ stat θ π L
  | [] => zero_le_one
  | c :: L => mul_nonneg (hπ0 c) (alignWeight_nonneg hp.toHMM.nonneg L _)

private theorem stat_append_ge {θ : Param α} (hp : θ.Pos) {π : Option α × Option α → ℝ}
    (hπ0 : ∀ c, 0 ≤ π c) {κ : ℝ} (hκ1 : κ ≤ 1)
    (hκ : ∀ q c, κ * π c ≤ θ.toHMM.toAutomaton.weight q c) :
    ∀ A B, κ * stat θ π A * stat θ π B ≤ stat θ π (A ++ B)
  | [], B => by
      have := stat_nonneg hp hπ0 B
      rw [List.nil_append]
      change κ * 1 * stat θ π B ≤ stat θ π B
      nlinarith
  | a :: A, [] => by
      have := stat_nonneg hp hπ0 (a :: A)
      rw [List.append_nil]
      change κ * stat θ π (a :: A) * 1 ≤ stat θ π (a :: A)
      nlinarith
  | a :: A, b :: B => by
      simp only [stat, List.cons_append, alignWeight_append, AlignmentAutomaton.alignWeight]
      have h1 := hπ0 a
      have h2 := alignWeight_nonneg hp.toHMM.nonneg A (some a)
      have h3 := alignWeight_nonneg hp.toHMM.nonneg B (θ.toHMM.toAutomaton.next
        (A.foldl θ.toHMM.toAutomaton.next (some a)) b)
      have h4 := hκ (A.foldl θ.toHMM.toAutomaton.next (some a)) b
      have h5 : θ.toHMM.toAutomaton.next (A.foldl θ.toHMM.toAutomaton.next (some a)) b =
          some b := rfl
      rw [h5] at h3 ⊢
      calc κ * (π a * θ.toHMM.toAutomaton.alignWeight (some a) A) *
            (π b * θ.toHMM.toAutomaton.alignWeight (some b) B)
          = (π a * θ.toHMM.toAutomaton.alignWeight (some a) A *
              θ.toHMM.toAutomaton.alignWeight (some b) B) * (κ * π b) := by ring
        _ ≤ (π a * θ.toHMM.toAutomaton.alignWeight (some a) A *
              θ.toHMM.toAutomaton.alignWeight (some b) B) *
              θ.toHMM.toAutomaton.weight (A.foldl θ.toHMM.toAutomaton.next (some a)) b :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring

/-! ### Upper bound for the criterion -/

private theorem sumDP_le {θ : Param α} (hp : θ.Pos) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ q c, θ.toHMM.toAutomaton.weight q c ≤ B) :
    ∀ (n : ℕ) (q : Option (Option α × Option α)) (xs ys : List α),
      xs.length + ys.length ≤ n → θ.toHMM.toAutomaton.sumDP q xs ys ≤ (3 * B) ^ n := by
  have key : ∀ (q : Option (Option α × Option α)) (c : Option α × Option α) (S U : ℝ),
      S ≤ U → 0 ≤ U →
      θ.toHMM.toAutomaton.weight q c * S ≤ B * U := fun q c S U hSU hU =>
    (mul_le_mul_of_nonneg_left hSU (weight_nonneg' hp q c)).trans
      (mul_le_mul_of_nonneg_right (hB q c) hU)
  set M := θ.toHMM.toAutomaton with hM
  have hfin : ∀ q, M.final q = 1 := fun q => by rw [hM]; rfl
  intro n
  induction n with
  | zero =>
      intro q xs ys h
      have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx hy
      rw [AlignmentAutomaton.sumDP_nil_nil, hfin, pow_zero]
  | succ n ih =>
      intro q xs ys h
      have hpow : 0 ≤ (3 * B) ^ n := pow_nonneg (by linarith) n
      have hpow1 : 1 ≤ (3 * B) ^ n := one_le_pow₀ (by linarith)
      rw [pow_succ]
      rcases xs with _ | ⟨a, xs⟩ <;> rcases ys with _ | ⟨b, ys⟩
      · rw [AlignmentAutomaton.sumDP_nil_nil, hfin]
        nlinarith
      · rw [AlignmentAutomaton.sumDP_nil_cons]
        have := key q (none, some b) _ _ (ih (M.next q (none, some b)) [] ys
          (by simp at h ⊢; omega)) hpow
        nlinarith
      · rw [AlignmentAutomaton.sumDP_cons_nil]
        have := key q (some a, none) _ _ (ih (M.next q (some a, none)) xs []
          (by simp at h ⊢; omega)) hpow
        nlinarith
      · rw [AlignmentAutomaton.sumDP_cons_cons]
        have h1 := key q (some a, some b) _ _ (ih (M.next q (some a, some b)) xs ys
          (by simp at h ⊢; omega)) hpow
        have h2 := key q (some a, none) _ _ (ih (M.next q (some a, none)) xs (b :: ys)
          (by simp at h ⊢; omega)) hpow
        have h3 := key q (none, some b) _ _ (ih (M.next q (none, some b)) (a :: xs) ys
          (by simp at h ⊢; omega)) hpow
        nlinarith

/-! ### Columns and the path space -/

/-- The columns of an alignment, with the discrete σ-algebra. -/
private abbrev Col (α : Type*) : Type _ := Option α × Option α

private instance : MeasurableSpace (Col α) := ⊤

private instance : DiscreteMeasurableSpace (Col α) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The prefix cylinder of the paths whose first columns are the list `L`. -/
private def cyl (L : List (Col α)) : Set (ℕ → Col α) := {ω | ∀ i (h : i < L.length), ω i = L[i]}

/-- The shift of the path space. -/
private def sh (ω : ℕ → Col α) : ℕ → Col α := fun k => ω (k + 1)

private theorem sh_iterate (n : ℕ) (ω : ℕ → Col α) (k : ℕ) : sh^[n] ω k = ω (k + n) := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

private theorem measurable_sh : Measurable (sh : (ℕ → Col α) → ℕ → Col α) :=
  Measurable.of_eval fun k => measurable_pi_apply (k + 1)

private theorem cyl_nil : cyl ([] : List (Col α)) = Set.univ := by
  ext; simp [cyl]

private theorem measurableSet_cyl (L : List (Col α)) : MeasurableSet (cyl L) := by
  have : cyl L = ⋂ i : Fin L.length, (fun ω : ℕ → Col α => ω i) ⁻¹' {L[i]} := by
    ext ω; simp [cyl, Fin.forall_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

private theorem preimage_sh_cyl (L : List (Col α)) : sh ⁻¹' cyl L = ⋃ c, cyl (c :: L) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_iUnion, cyl, Set.mem_ofPred_eq, List.length_cons]
  constructor
  · intro h
    refine ⟨ω 0, fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => exact h i (by omega)
  · rintro ⟨c, h⟩ i hi
    exact h (i + 1) (by omega)

private theorem measure_preimage_sh_cyl [Fintype α] (μ : Measure (ℕ → Col α))
    (L : List (Col α)) : μ (sh ⁻¹' cyl L) = ∑ c, μ (cyl (c :: L)) := by
  rw [preimage_sh_cyl, measure_iUnion (fun c d hcd => ?_) (fun c => measurableSet_cyl _),
    tsum_fintype]
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  exact hcd ((h1 0 (by simp)).symm.trans (h2 0 (by simp)))

private theorem cyl_append (L L' : List (Col α)) :
    cyl (L ++ L') = cyl L ∩ sh^[L.length] ⁻¹' cyl L' := by
  ext ω
  simp only [cyl, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, sh_iterate,
    List.length_append]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [h i (by omega), List.getElem_append_left hi]
    · rw [h (j + L.length) (by omega), List.getElem_append_right (by omega)]
      simp
  · rintro ⟨h1, h2⟩ i hi
    by_cases hi' : i < L.length
    · rw [h1 i hi', List.getElem_append_left hi']
    · rw [List.getElem_append_right (by omega)]
      have := h2 (i - L.length) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this

private theorem pi_eq_generateFrom_cyl [Finite α] :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Col α)) =
      MeasurableSpace.generateFrom (Set.range cyl) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun k => MeasurableSpace.comap_le_iff_le_map.2 fun U _ => ?_
    change MeasurableSet[MeasurableSpace.generateFrom (Set.range cyl)]
      ((fun ω : ℕ → Col α => ω k) ⁻¹' U)
    have : (fun ω : ℕ → Col α => ω k) ⁻¹' U =
        ⋃ (a : Fin (k + 1) → Col α) (_ : a (Fin.last k) ∈ U), cyl (List.ofFn a) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, cyl, Set.mem_ofPred_eq, List.length_ofFn,
        List.getElem_ofFn, exists_prop]
      constructor
      · intro h
        exact ⟨fun j => ω j, h, fun i hi => rfl⟩
      · rintro ⟨a, ha, h⟩
        rw [h k (by omega)]
        exact ha
    rw [this]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩
  · rintro _ ⟨L, rfl⟩
    exact measurableSet_cyl L

private theorem isPiSystem_cyl : IsPiSystem (Set.range (cyl (α := α))) := by
  have key : ∀ A B : List (Col α), A.length ≤ B.length → (cyl A ∩ cyl B).Nonempty →
      cyl A ∩ cyl B = cyl B := by
    rintro A B hAB ⟨ω, hA, hB⟩
    refine Set.inter_eq_right.2 fun ω' h' i hi => ?_
    rw [h' i (by omega), ← hB i (by omega), hA i hi]
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hne
  rcases le_total A.length B.length with h | h
  · exact ⟨B, (key A B h hne).symm⟩
  · refine ⟨A, ?_⟩
    rw [Set.inter_comm] at hne ⊢
    exact (key B A h hne).symm

private theorem ext_cyl [Finite α] {μ ν : Measure (ℕ → Col α)} [IsFiniteMeasure μ]
    (h : ∀ L, μ (cyl L) = ν (cyl L)) : μ = ν :=
  ext_of_generate_finite _ pi_eq_generateFrom_cyl isPiSystem_cyl
    (by rintro _ ⟨L, rfl⟩; exact h L) (by simpa [cyl_nil] using h [])

/-! ### The observed process on the path space -/

/-- The columns read by the path `e` from the letter sequences `x` and `y`. -/
private def colProc (e : ℕ → PairState) (x y : ℕ → α) : ℕ → Col α := pathColumn e x y

private theorem colProc_mem_cyl_iff (e : ℕ → PairState) (x y : ℕ → α) (L : List (Col α)) :
    colProc e x y ∈ cyl L ↔ pathAlignment e x y L.length = L := by
  constructor
  · intro h
    refine List.ext_getElem (length_pathAlignment _ _ _ _) fun i h1 h2 => ?_
    simp only [pathAlignment, List.getElem_map, List.getElem_range]
    exact h i h2
  · intro h i hi
    have h1 : i < (pathAlignment e x y L.length).length := by
      rw [length_pathAlignment]; exact hi
    have h2 := List.getElem_of_eq h h1
    simp only [pathAlignment, List.getElem_map, List.getElem_range] at h2
    exact h2

private theorem measurable_colProc [Finite α] {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α}
    (h : ∀ L : List (Col α), MeasurableSet {ω | pathAlignment (e ω) (x ω) (y ω) L.length = L}) :
    Measurable fun ω => colProc (e ω) (x ω) (y ω) := by
  rw [measurable_iff_comap_le, pi_eq_generateFrom_cyl, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨_, ⟨L, rfl⟩, rfl⟩
  convert h L using 1
  ext ω
  exact colProc_mem_cyl_iff _ _ _ L


/-! ### The stationary path measure -/

/-- The density that reweights the first column from its law to the stationary law. -/
private noncomputable def dens (θ₀ : Param α) (π : Option α × Option α → ℝ) (ω : ℕ → Col α) :
    ENNReal :=
  ENNReal.ofReal (π (ω 0) / θ₀.toHMM.toAutomaton.weight none (ω 0))

private theorem measurable_dens [Finite α] (θ₀ : Param α) (π : Option α × Option α → ℝ) :
    Measurable (dens θ₀ π) :=
  (measurable_of_countable
    (fun c : Col α => ENNReal.ofReal (π c / θ₀.toHMM.toAutomaton.weight none c))).comp
    (measurable_pi_apply 0)

section Chain

variable [Fintype α] {θ₀ : Param α} {π : Option α × Option α → ℝ}

private theorem withDensity_cyl_cons {Q : Measure (ℕ → Col α)}
    (hp : θ₀.Pos) (hπ0 : ∀ c, 0 ≤ π c)
    (hπK : ∀ c, ∑ p, π p * θ₀.toHMM.toAutomaton.weight (some p) c = π c)
    (hQ : ∀ L : List (Col α), Q (cyl L) = ENNReal.ofReal (θ₀.toHMM.alignProb L))
    (c : Col α) (L : List (Col α)) :
    Q.withDensity (dens θ₀ π) (cyl (c :: L)) = ENNReal.ofReal (stat θ₀ π (c :: L)) := by
  rw [withDensity_apply _ (measurableSet_cyl _),
    setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (π c / θ₀.toHMM.toAutomaton.weight none c))
      (measurableSet_cyl _) (fun ω hω => by simp only [dens]; rw [hω 0 (by simp)]; rfl),
    setLIntegral_const, hQ, ← ENNReal.ofReal_mul (div_nonneg (hπ0 c) (weight_nonneg' hp _ _))]
  congr 1
  change π c / θ₀.toHMM.toAutomaton.weight none c * (θ₀.toHMM.toAutomaton.weight none c *
    θ₀.toHMM.toAutomaton.alignWeight (some c) L) = π c * θ₀.toHMM.toAutomaton.alignWeight (some c) L
  by_cases hc : c = (none, none)
  · subst hc
    rw [stat_none_none hπK]
    simp
  · have := (weight_pos' hp none c hc).ne'
    field_simp

private theorem withDensity_cyl {Q : Measure (ℕ → Col α)}
    (hp : θ₀.Pos) (hπ0 : ∀ c, 0 ≤ π c) (hπ1 : ∑ c, π c = 1)
    (hπK : ∀ c, ∑ p, π p * θ₀.toHMM.toAutomaton.weight (some p) c = π c)
    (hQ : ∀ L : List (Col α), Q (cyl L) = ENNReal.ofReal (θ₀.toHMM.alignProb L))
    (L : List (Col α)) :
    Q.withDensity (dens θ₀ π) (cyl L) = ENNReal.ofReal (stat θ₀ π L) := by
  rcases L with _ | ⟨c, L⟩
  · have huniv : cyl ([] : List (Col α)) = sh ⁻¹' cyl [] := by rw [cyl_nil, Set.preimage_univ]
    rw [huniv, measure_preimage_sh_cyl]
    simp_rw [withDensity_cyl_cons hp hπ0 hπK hQ]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => stat_nonneg hp hπ0 _)]
    congr 1
    change ∑ c : Option α × Option α, π c * 1 = 1
    simpa using hπ1
  · exact withDensity_cyl_cons hp hπ0 hπK hQ c L

private theorem isProbabilityMeasure_withDensity {Q : Measure (ℕ → Col α)}
    (hp : θ₀.Pos) (hπ0 : ∀ c, 0 ≤ π c)
    (hπ1 : ∑ c, π c = 1) (hπK : ∀ c, ∑ p, π p * θ₀.toHMM.toAutomaton.weight (some p) c = π c)
    (hQ : ∀ L : List (Col α), Q (cyl L) = ENNReal.ofReal (θ₀.toHMM.alignProb L)) :
    IsProbabilityMeasure (Q.withDensity (dens θ₀ π)) :=
  ⟨by rw [← cyl_nil, withDensity_cyl hp hπ0 hπ1 hπK hQ]; simp [stat]⟩

private theorem measurePreserving_sh {Q : Measure (ℕ → Col α)}
    (hp : θ₀.Pos) (hπ0 : ∀ c, 0 ≤ π c) (hπ1 : ∑ c, π c = 1)
    (hπK : ∀ c, ∑ p, π p * θ₀.toHMM.toAutomaton.weight (some p) c = π c)
    (hQ : ∀ L : List (Col α), Q (cyl L) = ENNReal.ofReal (θ₀.toHMM.alignProb L)) :
    MeasurePreserving sh (Q.withDensity (dens θ₀ π)) (Q.withDensity (dens θ₀ π)) := by
  have := isProbabilityMeasure_withDensity hp hπ0 hπ1 hπK hQ
  refine ⟨measurable_sh, ext_cyl fun L => ?_⟩
  rw [Measure.map_apply measurable_sh (measurableSet_cyl L), measure_preimage_sh_cyl]
  simp_rw [withDensity_cyl_cons hp hπ0 hπK hQ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => stat_nonneg hp hπ0 _),
    withDensity_cyl hp hπ0 hπ1 hπK hQ L]
  congr 1
  rcases L with _ | ⟨l, L⟩
  · change ∑ c : Option α × Option α, π c * 1 = 1
    simpa using hπ1
  · change ∑ c : Option α × Option α, π c * (θ₀.toHMM.toAutomaton.weight (some c) l *
      θ₀.toHMM.toAutomaton.alignWeight (some l) L) =
        π l * θ₀.toHMM.toAutomaton.alignWeight (some l) L
    rw [← hπK l, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring

private theorem absolutelyContinuous_withDensity {Q : Measure (ℕ → Col α)}
    (hp : θ₀.Pos) (hπ0 : ∀ c, 0 ≤ π c)
    (hπ1 : ∑ c, π c = 1) (hπK : ∀ c, ∑ p, π p * θ₀.toHMM.toAutomaton.weight (some p) c = π c)
    (hQ : ∀ L : List (Col α), Q (cyl L) = ENNReal.ofReal (θ₀.toHMM.alignProb L)) :
    Q ≪ Q.withDensity (dens θ₀ π) := by
  refine withDensity_absolutelyContinuous' (measurable_dens θ₀ π).aemeasurable ?_
  have h0 : Q (cyl [((none, none) : Option α × Option α)]) = 0 := by
    rw [hQ]
    change ENNReal.ofReal (θ₀.toHMM.toAutomaton.weight none (none, none) * 1) = 0
    rw [weight_none_none]
    simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  have hc : ω 0 ≠ ((none, none) : Option α × Option α) := fun h => hω fun i hi => by
    obtain rfl : i = 0 := by simp at hi; omega
    exact h
  exact (ENNReal.ofReal_pos.2 (div_pos (stat_pos hp hπ0 hπ1 hπK hc)
    (weight_pos' hp none _ hc))).ne'

end Chain

/-! ### Ergodicity -/

/-- The set `A` depends only on the first `N` coordinates. -/
private def DepLt (N : ℕ) (A : Set (ℕ → Col α)) : Prop :=
  ∀ ω ω' : ℕ → Col α, (∀ i < N, ω i = ω' i) → ω ∈ A → ω' ∈ A

/-- The extension of `a : Fin N → Col α` by gap columns. -/
private def extF {N : ℕ} (a : Fin N → Col α) : ℕ → Col α :=
  fun i => if h : i < N then a ⟨i, h⟩ else ((none, none) : Option α × Option α)

open Classical in
private theorem mem_iff_of_depLt [Fintype α] {N : ℕ} {A : Set (ℕ → Col α)} (hA : DepLt N A)
    (ω : ℕ → Col α) :
    ω ∈ A ↔ ∃ a ∈ Finset.univ.filter (fun a : Fin N → Col α => extF a ∈ A),
      ω ∈ cyl (List.ofFn a) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyl, Set.mem_ofPred_eq,
    List.length_ofFn, List.getElem_ofFn]
  constructor
  · intro h
    exact ⟨fun i => ω i, hA ω _ (fun i hi => by simp [extF, hi]) h, fun i hi => rfl⟩
  · rintro ⟨a, ha, h⟩
    exact hA _ ω (fun i hi => by simp [extF, hi, h i hi]) ha

private theorem disjoint_cyl_ofFn {N : ℕ} {a b : Fin N → Col α} (h : a ≠ b) :
    Disjoint (cyl (List.ofFn a)) (cyl (List.ofFn b)) := by
  rw [Set.disjoint_left]
  intro ω ha hb
  apply h
  funext i
  have h1 := ha i (by simp)
  have h2 := hb i (by simp)
  simpa [List.getElem_ofFn] using h1.symm.trans h2

open Classical in
private theorem doeblin [Finite α] (ν : Measure (ℕ → Col α)) [IsFiniteMeasure ν] {κ : ℝ}
    (hstat : ∀ A B : List (Col α), κ * ν.real (cyl A) * ν.real (cyl B) ≤ ν.real (cyl (A ++ B)))
    {N M : ℕ} {A B : Set (ℕ → Col α)} (hA : DepLt N A) (hB : DepLt M B) :
    κ * ν.real A * ν.real B ≤ ν.real (A ∩ sh^[N] ⁻¹' B) := by
  have := Fintype.ofFinite α
  obtain ⟨FA, hFA⟩ : ∃ FA : Finset (Fin N → Col α),
      FA = Finset.univ.filter (fun a : Fin N → Col α => extF a ∈ A) := ⟨_, rfl⟩
  obtain ⟨FB, hFB⟩ : ∃ FB : Finset (Fin M → Col α),
      FB = Finset.univ.filter (fun b : Fin M → Col α => extF b ∈ B) := ⟨_, rfl⟩
  have hmemA : ∀ ω, ω ∈ A ↔ ∃ a ∈ FA, ω ∈ cyl (List.ofFn a) := fun ω => by
    rw [hFA]; exact mem_iff_of_depLt hA ω
  have hmemB : ∀ ω, ω ∈ B ↔ ∃ b ∈ FB, ω ∈ cyl (List.ofFn b) := fun ω => by
    rw [hFB]; exact mem_iff_of_depLt hB ω
  have hA' : A = ⋃ a ∈ FA, cyl (List.ofFn a) := by
    ext ω; rw [hmemA ω, Set.mem_iUnion₂]; simp only [exists_prop]
  have hB' : B = ⋃ b ∈ FB, cyl (List.ofFn b) := by
    ext ω; rw [hmemB ω, Set.mem_iUnion₂]; simp only [exists_prop]
  have hAB : A ∩ sh^[N] ⁻¹' B = ⋃ p ∈ FA ×ˢ FB, cyl (List.ofFn p.1 ++ List.ofFn p.2) := by
    ext ω
    rw [Set.mem_inter_iff, Set.mem_preimage, hmemA, hmemB, Set.mem_iUnion₂]
    constructor
    · rintro ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
      refine ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, ?_⟩
      rw [cyl_append, List.length_ofFn]
      exact ⟨h1, h2⟩
    · rintro ⟨⟨a, b⟩, hab, h⟩
      rw [cyl_append, List.length_ofFn] at h
      exact ⟨⟨a, (Finset.mem_product.1 hab).1, h.1⟩, ⟨b, (Finset.mem_product.1 hab).2, h.2⟩⟩
  have hdA : Set.PairwiseDisjoint (FA : Set (Fin N → Col α)) (fun a => cyl (List.ofFn a)) :=
    fun a _ b _ h => disjoint_cyl_ofFn h
  have hdB : Set.PairwiseDisjoint (FB : Set (Fin M → Col α)) (fun b => cyl (List.ofFn b)) :=
    fun a _ b _ h => disjoint_cyl_ofFn h
  have hdAB : Set.PairwiseDisjoint ((FA ×ˢ FB : Finset _) : Set ((Fin N → Col α) × (Fin M → Col α)))
      (fun p : (Fin N → Col α) × (Fin M → Col α) => cyl (List.ofFn p.1 ++ List.ofFn p.2)) := by
    intro p _ q _ hpq
    simp only [Function.onFun, cyl_append, List.length_ofFn]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      exact ((disjoint_cyl_ofFn h2).preimage _).mono Set.inter_subset_right
        Set.inter_subset_right
    · exact (disjoint_cyl_ofFn h1).mono Set.inter_subset_left Set.inter_subset_left
  rw [hAB, measureReal_biUnion_finset hdAB (fun p _ => measurableSet_cyl _)]
  conv_lhs => rw [hA', hB', measureReal_biUnion_finset hdA (fun _ _ => measurableSet_cyl _),
    measureReal_biUnion_finset hdB (fun _ _ => measurableSet_cyl _)]
  calc κ * (∑ a ∈ FA, ν.real (cyl (List.ofFn a))) * (∑ b ∈ FB, ν.real (cyl (List.ofFn b)))
      = ∑ p ∈ FA ×ˢ FB, κ * ν.real (cyl (List.ofFn p.1)) * ν.real (cyl (List.ofFn p.2)) := by
        rw [Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by dsimp only; ring
    _ ≤ _ := Finset.sum_le_sum fun p _ => hstat _ _

private theorem depLt_cylinder {I : Finset ℕ} {T : Set (I → Col α)} {N : ℕ}
    (hN : ∀ i ∈ I, i < N) : DepLt N (cylinder I T) ∧ DepLt N (cylinder I T)ᶜ := by
  have key : ∀ ω ω' : ℕ → Col α, (∀ i < N, ω i = ω' i) → I.restrict ω = I.restrict ω' :=
    fun ω ω' h => funext fun i => h i (hN i i.2)
  refine ⟨fun ω ω' h hω => ?_, fun ω ω' h hω => ?_⟩
  · rw [mem_cylinder] at hω ⊢
    rwa [← key ω ω' h]
  · simp only [Set.mem_compl_iff, mem_cylinder] at hω ⊢
    rwa [← key ω ω' h]

open scoped symmDiff in
private theorem ergodic_sh (ν : Measure (ℕ → Col α)) [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving sh ν ν) {κ : ℝ} (hκ : 0 < κ)
    (hdoe : ∀ (N : ℕ) (A B : Set (ℕ → Col α)), DepLt N A → DepLt N B →
      κ * ν.real A * ν.real B ≤ ν.real (A ∩ sh^[N] ⁻¹' B)) :
    Ergodic sh ν := by
  refine Ergodic.of_preimage_eq hmp fun s hs hinv => ?_
  have hinvN : ∀ n : ℕ, sh^[n] ⁻¹' s = s := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
  have ha0 : 0 ≤ ν.real s := measureReal_nonneg
  have ha1 : ν.real s ≤ 1 := measureReal_le_one
  have key : ∀ ε > 0, κ * (ν.real s * (1 - ν.real s)) ≤ (2 + κ) * ε := by
    intro ε hε
    obtain ⟨t, htC, ht⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν)
      isSetRing_measurableCylinders
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
      generateFrom_measurableCylinders.symm hs (ENNReal.ofReal_pos.2 hε)
    have htm : MeasurableSet t := MeasurableSet.of_mem_measurableCylinders htC
    obtain ⟨I, T, -, rfl⟩ := (mem_measurableCylinders _).1 htC
    have hN : ∀ i ∈ I, i < I.sup id + 1 := fun i hi =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    obtain ⟨hdA, hdB⟩ := depLt_cylinder (T := T) hN
    have hd := hdoe _ _ _ hdA hdB
    have hd_lt : ν.real (cylinder I T ∆ s) < ε := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top ht
      rwa [ENNReal.toReal_ofReal hε.le] at this
    have hup : ν.real (cylinder I T ∩ sh^[I.sup id + 1] ⁻¹' (cylinder I T)ᶜ) ≤
        2 * ν.real (cylinder I T ∆ s) := by
      have hsub : cylinder I T ∩ sh^[I.sup id + 1] ⁻¹' (cylinder I T)ᶜ ⊆
          (cylinder I T ∆ s) ∪ sh^[I.sup id + 1] ⁻¹' (cylinder I T ∆ s) := by
        rintro ω ⟨h1, h2⟩
        by_cases hω : ω ∈ s
        · right
          have : sh^[I.sup id + 1] ω ∈ s := by
            rw [← Set.mem_preimage, hinvN]; exact hω
          exact Or.inr ⟨this, h2⟩
        · left
          exact Or.inl ⟨h1, hω⟩
      calc _ ≤ ν.real ((cylinder I T ∆ s) ∪ sh^[I.sup id + 1] ⁻¹' (cylinder I T ∆ s)) :=
            measureReal_mono hsub
        _ ≤ ν.real (cylinder I T ∆ s) + ν.real (sh^[I.sup id + 1] ⁻¹' (cylinder I T ∆ s)) :=
            measureReal_union_le _ _
        _ = 2 * ν.real (cylinder I T ∆ s) := by
            rw [(hmp.iterate _).measureReal_preimage (htm.symmDiff hs).nullMeasurableSet]
            ring
    have habs := abs_le.1 (abs_measureReal_sub_le_measureReal_symmDiff htm.nullMeasurableSet
      hs.nullMeasurableSet (μ := ν))
    have htc : ν.real (cylinder I T)ᶜ = 1 - ν.real (cylinder I T) := by
      rw [measureReal_compl htm, probReal_univ]
    have ht0 : 0 ≤ ν.real (cylinder I T) := measureReal_nonneg
    have ht1 : ν.real (cylinder I T) ≤ 1 := measureReal_le_one
    have hd0 : 0 ≤ ν.real (cylinder I T ∆ s) := measureReal_nonneg
    rw [htc] at hd
    have hprod : ν.real s * (1 - ν.real s) ≤
        ν.real (cylinder I T) * (1 - ν.real (cylinder I T)) + ν.real (cylinder I T ∆ s) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ ν.real (cylinder I T ∆ s) -
          (ν.real s - ν.real (cylinder I T)))
          (by linarith : 0 ≤ 1 + (1 - ν.real s - ν.real (cylinder I T))),
        mul_nonneg (by linarith : 0 ≤ ν.real (cylinder I T ∆ s) +
          (ν.real s - ν.real (cylinder I T)))
          (by linarith : 0 ≤ 1 - (1 - ν.real s - ν.real (cylinder I T)))]
    have e1 := mul_le_mul_of_nonneg_left hprod hκ.le
    have e2 := mul_le_mul_of_nonneg_left hd_lt.le hκ.le
    nlinarith
  have hprod0 : ν.real s * (1 - ν.real s) ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < ν.real s * (1 - ν.real s) := lt_of_not_ge hpos
    have := key (κ * (ν.real s * (1 - ν.real s)) / (2 * (2 + κ)))
      (div_pos (mul_pos hκ hpos') (by positivity))
    have h2 : (2 + κ) * (κ * (ν.real s * (1 - ν.real s)) / (2 * (2 + κ))) =
        κ * (ν.real s * (1 - ν.real s)) / 2 := by
      field_simp
    rw [h2] at this
    nlinarith [mul_pos hκ hpos']
  have hcases : ν.real s = 0 ∨ ν.real s = 1 := by
    have : ν.real s * (1 - ν.real s) = 0 := le_antisymm hprod0 (mul_nonneg ha0 (by linarith))
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases hcases with h0 | h1
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h0))
  · refine Or.inl ?_
    have hc : ν sᶜ = 0 := (measureReal_eq_zero_iff).1 (by
      rw [measureReal_compl hs, probReal_univ, h1, sub_self])
    exact (measure_eq_zero_iff_ae_notMem.1 hc).mono fun x hx => by simpa using hx

/-! ### The criterion on the path space -/

/-- The criterion `w_t(θ)` of the first `t` columns of a path of columns. -/
private noncomputable def W (θ : Param α) (t : ℕ) (ω : ℕ → Col α) : ℝ :=
  θ.criterion (((List.range t).map ω).filterMap Prod.fst)
    (((List.range t).map ω).filterMap Prod.snd)

private theorem W_zero (θ : Param α) (ω : ℕ → Col α) : W θ 0 ω = 0 := by
  change Real.log (θ.toHMM.toAutomaton.sumDP none [] []) = 0
  rw [AlignmentAutomaton.sumDP_nil_nil]
  exact Real.log_one

private theorem W_one (θ : Param α) (ω : ℕ → Col α) :
    W θ 1 ω = θ.criterion ([ω 0].filterMap Prod.fst) ([ω 0].filterMap Prod.snd) := rfl

private theorem W_add [Fintype α] {θ : Param α} {δ : ℝ} (hδ : 0 < δ) (hge : θ.Ge δ)
    (hs : θ.IsStochastic) (s t : ℕ) (ω : ℕ → Col α) :
    2 * Real.log δ + W θ s ω + W θ t (sh^[s] ω) ≤ W θ (s + t) ω := by
  have hsplit : (List.range (s + t)).map ω =
      (List.range s).map ω ++ (List.range t).map (sh^[s] ω) := by
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp [sh_iterate, Nat.add_comm]
  simp only [W, hsplit, List.filterMap_append]
  exact Param.criterion_append_ge hδ hge hs _ _ _ _

private theorem measurable_W [Finite α] (θ : Param α) (t : ℕ) : Measurable (W θ t) := by
  have h : W θ t = (fun a : Fin t → Col α => θ.criterion ((List.ofFn a).filterMap Prod.fst)
      ((List.ofFn a).filterMap Prod.snd)) ∘ (fun ω (i : Fin t) => ω i) := by
    funext ω
    have : (List.range t).map ω = List.ofFn (fun i : Fin t => ω i) :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    simp only [W, Function.comp, this]
  rw [h]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun i => measurable_pi_apply _)

private theorem exists_W_lower [Fintype α] {θ : Param α} {δ : ℝ} (hδ : 0 < δ) (hge : θ.Ge δ)
    (hs : θ.IsStochastic) : ∃ L0 : ℝ, ∀ (t : ℕ) (ω : ℕ → Col α), t * L0 ≤ W θ t ω := by
  obtain ⟨m, hm⟩ := exists_le_of_finite (fun c : Col α =>
    -θ.criterion ([c].filterMap Prod.fst) ([c].filterMap Prod.snd))
  refine ⟨-m + 2 * Real.log δ, fun t => ?_⟩
  induction t with
  | zero => intro ω; simp [W_zero]
  | succ t ih =>
      intro ω
      have h1 := W_add hδ hge hs t 1 ω
      have h2 : -m ≤ W θ 1 (sh^[t] ω) := by
        have := hm (sh^[t] ω 0)
        rw [W_one]
        linarith
      have h3 := ih ω
      push_cast
      linarith

private theorem exists_W_upper [Finite α] {θ : Param α} (hp : θ.Pos) :
    ∃ U : ℝ, ∀ (t : ℕ) (ω : ℕ → Col α), W θ t ω ≤ t * U := by
  obtain ⟨B₀, hB₀⟩ := exists_le_of_finite
    (fun p : Option (Option α × Option α) × (Option α × Option α) =>
      θ.toHMM.toAutomaton.weight p.1 p.2)
  have hB1 : 1 ≤ max B₀ 1 := le_max_right _ _
  have hB : ∀ q c, θ.toHMM.toAutomaton.weight q c ≤ max B₀ 1 :=
    fun q c => (hB₀ (q, c)).trans (le_max_left _ _)
  refine ⟨2 * Real.log (3 * max B₀ 1), fun t ω => ?_⟩
  have key : ∀ xs ys : List α, xs.length ≤ t → ys.length ≤ t →
      θ.criterion xs ys ≤ t * (2 * Real.log (3 * max B₀ 1)) := by
    intro xs ys hx hy
    have hle := sumDP_le hp hB1 hB (2 * t) none xs ys (by omega)
    have hpos := Param.likelihood_pos hp xs ys
    calc Real.log (θ.toHMM.likelihood xs ys) ≤ Real.log ((3 * max B₀ 1) ^ (2 * t)) :=
          Real.log_le_log hpos hle
      _ = t * (2 * Real.log (3 * max B₀ 1)) := by
          rw [Real.log_pow]
          push_cast
          ring
  have hlen : ((List.range t).map ω).length = t := by simp
  exact key _ _ ((List.length_filterMap_le _ _).trans hlen.le)
    ((List.length_filterMap_le _ _).trans hlen.le)

/-! ### Kingman's theorem on the path space -/

private theorem exists_limit [Finite α] (θ : Param α) (ν : Measure (ℕ → Col α))
    [IsProbabilityMeasure ν] (herg : Ergodic sh ν) {c₀ K : ℝ} (hc₀ : c₀ ≤ 0)
    (hK : ∀ t ω, |W θ t ω| ≤ K * t)
    (hadd : ∀ s t ω, c₀ + W θ s ω + W θ t (sh^[s] ω) ≤ W θ (s + t) ω) :
    ∃ w : ℝ, ∀ᵐ ω ∂ν, Tendsto (fun t : ℕ => W θ t ω / t) atTop (𝓝 w) := by
  set f : ℕ → (ℕ → Col α) → ℝ :=
    fun n ω => K * n - W θ n ω - (if n = 0 then 0 else c₀) with hf
  have hfm : ∀ n, Measurable (f n) := fun n =>
    (measurable_const.sub (measurable_W θ n)).sub measurable_const
  have hWi : ∀ n, Integrable (W θ n) ν := fun n =>
    Integrable.of_bound (measurable_W θ n).aestronglyMeasurable (K * n)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hK n ω)
  have hfi : ∀ n, Integrable (f n) ν := fun n =>
    ((integrable_const _).sub (hWi n)).sub (integrable_const _)
  have hfnn : ∀ n, ∀ᵐ ω ∂ν, 0 ≤ f n ω := fun n => ae_of_all _ fun ω => by
    have := (abs_le.1 (hK n ω)).2
    simp only [hf]
    split_ifs <;> linarith
  have hf0 : ∀ᵐ ω ∂ν, f 0 ω = 0 := ae_of_all _ fun ω => by simp [hf, W_zero]
  have hfsub : ∀ m n, ∀ᵐ ω ∂ν, f (m + n) ω ≤ f m ω + f n (sh^[m] ω) := fun m n =>
    ae_of_all _ fun ω => by
      have := hadd m n ω
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hf, W_zero]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hf, W_zero]
      simp only [hf, ite_eq_right (by omega : m + n ≠ 0), ite_eq_right hm.ne', ite_eq_right hn.ne']
      push_cast
      linarith
  obtain ⟨g, hgi, hginv, hglim⟩ := MathlibExt.Dynamics.Ergodic.KingmanWanted.kingman_subadditive
    herg.toMeasurePreserving f hfm hfi hfnn hf0 hfsub
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae hgi.aestronglyMeasurable
    (by filter_upwards [hginv] with ω h; exact h)
  refine ⟨K - c, ?_⟩
  filter_upwards [hglim, hc] with ω hω hcω
  simp only [Function.const_apply] at hcω
  rw [hcω] at hω
  have h1 : Tendsto (fun n : ℕ => K - c₀ / n - f n ω / n) atTop (𝓝 (K - 0 - c)) :=
    (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat c₀)).sub hω
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [hf, ite_eq_right (by omega : n ≠ 0)]
  field_simp
  ring

/-- **Convergence of the normalized criterion** (Arribas-Gil and Matias 2011, Theorem, part i). Let
`α` be finite, `P` a probability measure, `θ₀` and `θ` parameters in `Θ₀` (`InThetaZero`), and let
the random steps `e` and letter sequences `x`, `y` have the law of `θ₀` (`IsPathLaw θ₀ P e x y`).
Write `w_t(θ)` for `θ.pathCriterion (e ω) (x ω) (y ω) t` and `E` for the expectation under `P`. Then
there is `w : ℝ` such that each `w_t(θ)` is integrable, the normalized expectations `t⁻¹ E w_t(θ)`
converge to `w`, `t⁻¹ w_t(θ)` converges to `w` almost surely, and `E |t⁻¹ w_t(θ) - w|` tends to `0`.

Source: A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Theorem, part i). -/
public theorem tendsto_pathCriterion_div [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {θ₀ θ : Param α} (h₀ : InThetaZero θ₀)
    (hθ : InThetaZero θ) {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α}
    (hlaw : IsPathLaw θ₀ P e x y) :
    ∃ w : ℝ, (∀ t, Integrable (fun ω => θ.pathCriterion (e ω) (x ω) (y ω) t) P) ∧
      Tendsto (fun t : ℕ => (∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop (𝓝 w) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℕ => θ.pathCriterion (e ω) (x ω) (y ω) t / t) atTop (𝓝 w)) ∧
      Tendsto (fun t : ℕ => ∫⁻ ω, ENNReal.ofReal |θ.pathCriterion (e ω) (x ω) (y ω) t / t - w| ∂P)
        atTop (𝓝 0) := by
  obtain ⟨hs₀, -, hp₀⟩ := h₀
  obtain ⟨hs, -, hp⟩ := hθ
  set C : Ω → ℕ → Col α := fun ω => colProc (e ω) (x ω) (y ω) with hCdef
  have hpc : ∀ t ω, θ.pathCriterion (e ω) (x ω) (y ω) t = W θ t (C ω) := fun _ _ => rfl
  simp only [hpc]
  have hC : Measurable C := measurable_colProc fun L => (hlaw L.length L rfl).1
  have hQ : ∀ L : List (Col α), P.map C (cyl L) = ENNReal.ofReal (θ₀.toHMM.alignProb L) := by
    intro L
    rw [Measure.map_apply hC (measurableSet_cyl L), ← (hlaw L.length L rfl).2, ofReal_measureReal]
    congr 1
    ext ω
    exact colProc_mem_cyl_iff _ _ _ L
  obtain ⟨π, hπ0, hπ1, hπK⟩ := exists_stat hs₀ hp₀
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_kappa hp₀ hπ0 hπ1 hπK
  have := isProbabilityMeasure_withDensity hp₀ hπ0 hπ1 hπK hQ
  have hreal : ∀ L, ((P.map C).withDensity (dens θ₀ π)).real (cyl L) = stat θ₀ π L := fun L => by
    rw [measureReal_def, withDensity_cyl hp₀ hπ0 hπ1 hπK hQ,
      ENNReal.toReal_ofReal (stat_nonneg hp₀ hπ0 L)]
  have herg : Ergodic sh ((P.map C).withDensity (dens θ₀ π)) :=
    ergodic_sh _ (measurePreserving_sh hp₀ hπ0 hπ1 hπK hQ) hκ0 fun N A B hA hB =>
      doeblin _ (fun A B => by simp only [hreal]; exact stat_append_ge hp₀ hπ0 hκ1 hκ A B) hA hB
  obtain ⟨δ, hδ, hge⟩ := exists_ge hp
  have hδ1 : δ ≤ 1 := by
    have := hs.trans_sum .M
    linarith [hge.trans .M .M, hp.trans .M .X, hp.trans .M .Y]
  obtain ⟨L0, hL0⟩ := exists_W_lower hδ hge hs
  obtain ⟨U, hU⟩ := exists_W_upper hp
  have hK0 : 0 ≤ |L0| + |U| := by positivity
  have hK : ∀ t ω, |W θ t ω| ≤ (|L0| + |U|) * t := fun t ω => by
    have ht : (0 : ℝ) ≤ t := t.cast_nonneg
    have a1 : (t : ℝ) * (-|L0|) ≤ t * L0 := mul_le_mul_of_nonneg_left (neg_abs_le L0) ht
    have a2 : (t : ℝ) * U ≤ t * |U| := mul_le_mul_of_nonneg_left (le_abs_self U) ht
    have a3 : 0 ≤ (t : ℝ) * |U| := mul_nonneg ht (abs_nonneg U)
    have a4 : 0 ≤ (t : ℝ) * |L0| := mul_nonneg ht (abs_nonneg L0)
    have hKt : (|L0| + |U|) * t = t * |L0| + t * |U| := by ring
    rw [abs_le, hKt]
    constructor <;> linarith [hL0 t ω, hU t ω]
  obtain ⟨w, hw⟩ := exists_limit θ _ herg (c₀ := 2 * Real.log δ)
    (by have := Real.log_nonpos hδ.le hδ1; linarith) hK (fun s t ω => W_add hδ hge hs s t ω)
  have hP : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => W θ t (C ω) / t) atTop (𝓝 w) :=
    ae_of_ae_map hC.aemeasurable
      ((absolutelyContinuous_withDensity hp₀ hπ0 hπ1 hπK hQ).ae_le hw)
  have hWm : ∀ t, Measurable fun ω => W θ t (C ω) := fun t => (measurable_W θ t).comp hC
  have hbound : ∀ (t : ℕ) ω, |W θ t (C ω) / t| ≤ |L0| + |U| := fun t ω => by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [hK0]
    · rw [abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast ht)]
      exact hK t (C ω)
  refine ⟨w, fun t => ?_, ?_, hP, ?_⟩
  · exact Integrable.of_bound (hWm t).aestronglyMeasurable ((|L0| + |U|) * t)
      (ae_of_all _ fun ω => hK t (C ω))
  · have := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => |L0| + |U|)
      (fun t => ((hWm t).div_const (t : ℝ)).aestronglyMeasurable) (integrable_const _)
      (fun t => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbound t ω) hP
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    exact this.congr fun t => integral_div _ _
  · have := tendsto_lintegral_of_dominated_convergence (μ := P)
      (F := fun t ω => ENNReal.ofReal |W θ t (C ω) / t - w|) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (|L0| + |U| + |w|))
      (fun t => ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (((hWm t).div_const _).sub measurable_const)))
      (fun t => ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (by
        have h1 := abs_le.1 (hbound t ω)
        rw [abs_le]
        constructor <;> linarith [neg_abs_le w, le_abs_self w]))
      (by simp)
      (by
        filter_upwards [hP] with ω hω
        simpa using ENNReal.tendsto_ofReal ((hω.sub_const w).abs))
    simpa using this

end WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted
