/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TumorBirthDeathMutations
public import Domains.Biology.CancerGenomics.TumorFixedSizeHarmonic
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.BigOperators
import MathlibExt.Probability.Process.PoissonProcess

/-!
# The expected fixed-time spectrum of the whole tumour

This file proves Gunnarsson, Leder and Foo's Proposition 2(1), eq. (20), for the birth–death tumour
with neutral mutations of `Domains.Biology.CancerGenomics.TumorBirthDeathMutations`: at the fixed
time `t_N = log (q₀ N + p₀) / λ₀`, conditioned on `Z₀(t_N) > 0`, the expected number of mutations
carried by exactly `j ≥ 1` cells is `w N ∫₀^{1-1/N} (1 - y) y^{j-1} / (1 - p₀ y) dy`.

The proof follows the source's Appendix B and runs entirely on the cell tree:

* the tree splits at its founder into the founder's noise and the independent subtrees of its two
  daughters (`map_rootSplit`), so the generating function `E[z ^ Z₀(t)]` solves a renewal equation
  (`pgf_renewal`); Kendall's closed form solves the same equation (`kpgf_renewal`), and a Gronwall
  iteration shows the two agree (`pgf_toReal_eq_kpgf`). Comparing coefficients gives Kendall's law
  `P(Z₀(t) = n) = prob r₀ d₀ t n` (`noiseLaw_pop_eq`);
* the clone of a non-founder cell `(0, p)` is the population of its subtree started at its birth
  time (`encard_clone`); the subtree is independent of the noise of the ancestors, whose division
  events have probability `q^{|p|}` and whose lifetimes add up to a `Γ(|p|, r₀ + d₀)` birth time
  (`lintegral_pi_cell`). Summing over the `2^k` cells of each generation gives the many-to-one
  formula `E[S_j(t)] = (w / 2) ∫₀^t 2 r₀ e^{λ₀ s} P(Z₀(t - s) = j) ds` (`tsum_lintegral_terms`,
  `gfun_eq`);
* the substitution `y = β(t - s)`, `β` Kendall's geometric ratio, turns this integral into the
  integral of eq. (20) (`integral_prob_eq`), and at `t = t_N` one has `β(t_N) = 1 - 1/N` and
  `P(Z₀(t_N) > 0) = (q₀ N + p₀) / N`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, "Exact site frequency spectra of neutrally evolving
tumors: a transition between power laws reveals a signature of cell viability", Theoretical
Population Biology 142 (2021), 67–90; arXiv:2102.11959v2, Sections 2–4, Propositions 1(1),
2(1) and 2(2), and Appendices A and B. <https://doi.org/10.48550/arXiv.2102.11959>
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
open Domains.Biology.CancerGenomics.BirthDeathTumourTree (Survives)

namespace WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted

open scoped unitInterval NNReal
open MathlibExt.Probability
open Domains.Biology.CancerGenomics.BirthDeathTumourTree (Cell CellNoise Noise IsAlive IsBorn
  BornBy birthTime lifetime Divides IsDescendant newMutations birthTime_nonneg)

/-! ### Subtrees -/

/-- Relabel a cell `(i, s)` of a subtree rooted at depth `p` as the cell `(i, s ++ p)`. -/
private def appendRight (p : List Bool) (c : Cell) : Cell := (c.1, c.2 ++ p)

private lemma appendRight_injective (p : List Bool) : Function.Injective (appendRight p) := by
  intro c c' h
  simp only [appendRight, Prod.mk.injEq, List.append_cancel_right_eq] at h
  exact Prod.ext h.1 h.2

/-- The noise of the subtree rooted at the cells `(i, p)`. -/
private def shift (p : List Bool) (ω : Noise) : Noise := fun c ↦ ω (appendRight p c)

private lemma measurable_shift (p : List Bool) : Measurable (shift p) := by
  unfold shift
  fun_prop

private lemma lifetime_shift (b d : ℝ) (p : List Bool) (ω : Noise) (c : Cell) :
    lifetime b d (shift p ω) c = lifetime b d ω (c.1, c.2 ++ p) := rfl

private lemma isBorn_lt_one {b d : ℝ} {ω : Noise} {i : ℕ} :
    ∀ {p : List Bool}, IsBorn 1 b d ω i p → i < 1
  | [], h => h
  | _ :: _, h => isBorn_lt_one h.1

private lemma birthTime_append (b d : ℝ) (ω : Noise) (i : ℕ) (p : List Bool) :
    ∀ s : List Bool,
      birthTime b d ω i (s ++ p) = birthTime b d ω i p + birthTime b d (shift p ω) i s
  | [] => by simp [birthTime]
  | x :: s => by
      rw [List.cons_append, birthTime, birthTime, birthTime_append b d ω i p s, add_assoc,
        lifetime_shift]

private lemma isBorn_append (b d : ℝ) (ω : Noise) (i : ℕ) (p : List Bool) :
    ∀ s : List Bool,
      IsBorn 1 b d ω i (s ++ p) ↔ IsBorn 1 b d ω i p ∧ IsBorn 1 b d (shift p ω) i s
  | [] => ⟨fun h ↦ ⟨h, isBorn_lt_one h⟩, fun h ↦ h.1⟩
  | x :: s => by
      rw [List.cons_append]
      change (IsBorn 1 b d ω i (s ++ p) ∧ Divides b d ω (i, s ++ p)) ↔
        IsBorn 1 b d ω i p ∧ (IsBorn 1 b d (shift p ω) i s ∧ Divides b d ω (i, s ++ p))
      rw [isBorn_append b d ω i p s]
      exact and_assoc

private lemma isAlive_append {b d : ℝ} (ω : Noise) (t : ℝ) (i : ℕ) (p s : List Bool) :
    IsAlive 1 b d ω t (i, s ++ p) ↔
      IsBorn 1 b d ω i p ∧ IsAlive 1 b d (shift p ω) (t - birthTime b d ω i p) (i, s) := by
  simp only [IsAlive, BornBy, isBorn_append b d ω i p s, birthTime_append b d ω i p s,
    lifetime_shift]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, ⟨h2, by linarith⟩, by linarith⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨⟨⟨h1, h2⟩, by linarith⟩, by linarith⟩

private lemma isAlive_nil {b d : ℝ} (ω : Noise) (t : ℝ) (i : ℕ) :
    IsAlive 1 b d ω t (i, []) ↔ i < 1 ∧ 0 ≤ t ∧ t < lifetime b d ω (i, []) := by
  simp only [IsAlive, BornBy, IsBorn, birthTime, zero_add]
  tauto

/-- The population `Z₀(t)` of the tree with one founder, in `ℕ∞`. -/
private noncomputable def pop (b d : ℝ) (ω : Noise) (t : ℝ) : ℕ∞ :=
  {c : Cell | IsAlive 1 b d ω t c}.encard

private lemma pop_of_neg {b d : ℝ} (hbd : 0 < b + d) (ω : Noise) {t : ℝ} (ht : t < 0) :
    pop b d ω t = 0 := by
  rw [pop, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro c hc
  have h1 := birthTime_nonneg hbd ω c.1 c.2
  have h2 := hc.1.2
  linarith

open Classical in
/-- **The clone of a cell is the population of its subtree.** -/
private lemma encard_clone {b d : ℝ} (ω : Noise) (t : ℝ) (i : ℕ) (p : List Bool) :
    {c' : Cell | IsAlive 1 b d ω t c' ∧ IsDescendant (i, p) c'}.encard =
      if IsBorn 1 b d ω i p then pop b d (shift p ω) (t - birthTime b d ω i p) else 0 := by
  split_ifs with hB
  · have hi : i = 0 := Nat.lt_one_iff.1 (isBorn_lt_one hB)
    rw [pop, ← (appendRight_injective p).encard_image
      {c | IsAlive 1 b d (shift p ω) (t - birthTime b d ω i p) c}]
    congr 1
    ext ⟨i', s'⟩
    constructor
    · intro h
      obtain ⟨hA, hi', hsuf⟩ := h
      obtain ⟨s, hs⟩ := hsuf
      change i' = i at hi'
      change s ++ p = s' at hs
      subst hi' hs
      exact ⟨(i', s), ((isAlive_append ω t i' p s).1 hA).2, rfl⟩
    · intro h
      obtain ⟨⟨i'', s⟩, hA, he⟩ := h
      simp only [appendRight, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hi'' : i'' = 0 := Nat.lt_one_iff.1 (isBorn_lt_one hA.1.1)
      subst hi hi''
      exact ⟨(isAlive_append ω t 0 p s).2 ⟨hB, hA⟩, rfl, s, rfl⟩
  · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro ⟨i', s'⟩ ⟨hA, hi', hsuf⟩
    obtain ⟨s, hs⟩ := hsuf
    change i' = i at hi'
    change s ++ p = s' at hs
    subst hi' hs
    exact hB ((isAlive_append ω t i' p s).1 hA).1

/-- **The first-step decomposition of the population.** -/
private lemma pop_root {b d : ℝ} (ω : Noise) (t : ℝ) :
    pop b d ω t = (if 0 ≤ t ∧ t < lifetime b d ω (0, []) then 1 else 0) +
      (if ((ω (0, [])).2.1 : ℝ) < b / (b + d) then
        pop b d (shift [false] ω) (t - lifetime b d ω (0, [])) +
          pop b d (shift [true] ω) (t - lifetime b d ω (0, [])) else 0) := by
  classical
  set A : Set Cell := {c | IsAlive 1 b d ω t c ∧ c.2 = []}
  set B : Bool → Set Cell := fun x ↦ {c | IsAlive 1 b d ω t c ∧ IsDescendant (0, [x]) c}
  have hsplit : {c : Cell | IsAlive 1 b d ω t c} = A ∪ (B false ∪ B true) := by
    ext ⟨i, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, A, B]
    constructor
    · intro h
      have hi : i = 0 := Nat.lt_one_iff.1 (isBorn_lt_one h.1.1)
      subst hi
      rcases List.eq_nil_or_concat s with hs | ⟨L, x, hs⟩
      · exact Or.inl ⟨h, hs⟩
      · rw [List.concat_eq_append] at hs
        subst hs
        cases x
        · exact Or.inr (Or.inl ⟨h, rfl, L, rfl⟩)
        · exact Or.inr (Or.inr ⟨h, rfl, L, rfl⟩)
    · rintro (h | h | h)
      · exact h.1
      · exact h.1
      · exact h.1
  have hdA : ∀ x, Disjoint A (B x) := by
    intro x
    rw [Set.disjoint_left]
    rintro c ⟨-, hc⟩ ⟨-, -, L, hL⟩
    rw [hc] at hL
    simp at hL
  have hdB : Disjoint (B false) (B true) := by
    rw [Set.disjoint_left]
    rintro c ⟨-, -, L, hL⟩ ⟨-, -, L', hL'⟩
    have h := congrArg List.getLast? (hL.trans hL'.symm)
    simp at h
  have hA : A.encard = if 0 ≤ t ∧ t < lifetime b d ω (0, []) then 1 else 0 := by
    split_ifs with h
    · rw [Set.encard_eq_one]
      refine ⟨(0, []), ?_⟩
      ext ⟨i, s⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, A]
      constructor
      · rintro ⟨hA, rfl⟩
        exact ⟨Nat.lt_one_iff.1 (isBorn_lt_one hA.1.1), rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨(isAlive_nil ω t 0).2 ⟨zero_lt_one, h⟩, rfl⟩
    · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
      rintro ⟨i, s⟩ ⟨hA, hs⟩
      simp only at hs
      subst hs
      have := (isAlive_nil ω t i).1 hA
      have hi : i = 0 := Nat.lt_one_iff.1 this.1
      subst hi
      exact h this.2
  have hB : ∀ x, (B x).encard = if ((ω (0, [])).2.1 : ℝ) < b / (b + d) then
      pop b d (shift [x] ω) (t - lifetime b d ω (0, [])) else 0 := by
    intro x
    change {c' : Cell | IsAlive 1 b d ω t c' ∧ IsDescendant (0, [x]) c'}.encard = _
    have hI : IsBorn 1 b d ω 0 [x] ↔ ((ω (0, [])).2.1 : ℝ) < b / (b + d) :=
      ⟨fun h ↦ h.2, fun h ↦ ⟨zero_lt_one, h⟩⟩
    have hT : birthTime b d ω 0 [x] = lifetime b d ω (0, []) := zero_add _
    rw [encard_clone]
    simp only [hI, hT]
  rw [pop, hsplit, Set.encard_union_eq (Set.disjoint_union_right.2 ⟨hdA false, hdA true⟩),
    Set.encard_union_eq hdB, hA, hB, hB]
  split_ifs <;> simp

/-! ### Measurability -/

private lemma measurable_lifetime (b d : ℝ) (c : Cell) :
    Measurable fun ω : Noise ↦ lifetime b d ω c :=
  ((Real.measurable_log.comp (measurable_subtype_coe.comp
    (measurable_fst.comp (measurable_pi_apply c)))).neg).div_const _

private lemma measurable_birthTime (b d : ℝ) (i : ℕ) :
    ∀ p : List Bool, Measurable fun ω : Noise ↦ birthTime b d ω i p
  | [] => measurable_const
  | _ :: p => (measurable_birthTime b d i p).add (measurable_lifetime b d (i, p))

private lemma measurableSet_isBorn (b d : ℝ) (i : ℕ) :
    ∀ p : List Bool, MeasurableSet {ω : Noise | IsBorn 1 b d ω i p}
  | [] => MeasurableSet.const _
  | _ :: p => (measurableSet_isBorn b d i p).inter
      (measurableSet_lt (measurable_subtype_coe.comp (measurable_fst.comp
        (measurable_snd.comp (measurable_pi_apply (i, p))))) measurable_const)

private lemma measurableSet_isAlive_prod (b d : ℝ) (c : Cell) :
    MeasurableSet {q : ℝ × Noise | IsAlive 1 b d q.2 q.1 c} :=
  ((measurable_snd (measurableSet_isBorn b d c.1 c.2)).inter
    (measurableSet_le ((measurable_birthTime b d c.1 c.2).comp measurable_snd)
      measurable_fst)).inter
    (measurableSet_lt measurable_fst
      (((measurable_birthTime b d c.1 c.2).add (measurable_lifetime b d c)).comp measurable_snd))

private lemma measurable_pop (b d : ℝ) : Measurable fun q : ℝ × Noise ↦ pop b d q.2 q.1 :=
  measurable_encard.comp
    (measurable_set_iff.2 fun c ↦ measurableSet_setOfPred.1 (measurableSet_isAlive_prod b d c))

/-! ### Independence -/

/-- The law of the noise of one cell. -/
private noncomputable abbrev cellLaw (μ : Measure ℕ) : Measure CellNoise :=
  (volume : Measure I).prod ((volume : Measure I).prod μ)

private lemma noiseLaw_eq (μ : Measure ℕ) :
    noiseLaw μ = Measure.infinitePi fun _ : Cell ↦ cellLaw μ := rfl

private lemma map_shift (μ : Measure ℕ) [IsProbabilityMeasure μ] (p : List Bool) :
    (noiseLaw μ).map (shift p) = noiseLaw μ :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Cell ↦ cellLaw μ)
    (appendRight_injective p)

private lemma indepFun_of_disjoint (μ : Measure ℕ) [IsProbabilityMeasure μ] {S T : Set Cell}
    (hST : Disjoint S T) {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {f : Noise → β} {g : Noise → γ} (f' : (S → CellNoise) → β) (g' : (T → CellNoise) → γ)
    (hf' : Measurable f') (hg' : Measurable g') (hf : ∀ ω, f ω = f' fun c ↦ ω c)
    (hg : ∀ ω, g ω = g' fun c ↦ ω c) : IndepFun f g (noiseLaw μ) := by
  have h := (iIndepFun_infinitePi (P := fun _ : Cell ↦ cellLaw μ) (X := fun _ x ↦ x)
    fun _ ↦ measurable_id).indepFun_set S T hST fun c ↦ measurable_pi_apply c
  rw [show f = f' ∘ fun ω (c : S) ↦ ω c from funext hf,
    show g = g' ∘ fun ω (c : T) ↦ ω c from funext hg]
  exact h.comp hf' hg'

/-- The first-step map: the noise of the founder and of the two subtrees of its daughters. -/
private def rootSplit (ω : Noise) : CellNoise × (Noise × Noise) :=
  (ω (0, []), (shift [false] ω, shift [true] ω))

private lemma measurable_rootSplit : Measurable rootSplit :=
  (measurable_pi_apply _).prodMk ((measurable_shift _).prodMk (measurable_shift _))

private lemma map_rootSplit (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (noiseLaw μ).map rootSplit = (cellLaw μ).prod ((noiseLaw μ).prod (noiseLaw μ)) := by
  have h1 : IndepFun (fun ω : Noise ↦ shift [false] ω) (fun ω ↦ shift [true] ω) (noiseLaw μ) :=
    indepFun_of_disjoint μ (S := {c | c.2.getLast? = some false})
      (T := {c | c.2.getLast? = some true})
      (by rw [Set.disjoint_left]; intro c h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; simp_all)
      (fun r c ↦ r ⟨appendRight [false] c, by simp [appendRight]⟩)
      (fun r c ↦ r ⟨appendRight [true] c, by simp [appendRight]⟩)
      (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h2 : IndepFun (fun ω : Noise ↦ ω (0, [])) (fun ω ↦ (shift [false] ω, shift [true] ω))
      (noiseLaw μ) :=
    indepFun_of_disjoint μ (S := {c | c.2 = []}) (T := {c | c.2 ≠ []})
      (by rw [Set.disjoint_left]; intro c h1 h2; exact h2 h1)
      (fun r ↦ r ⟨(0, []), rfl⟩)
      (fun r ↦ (fun c ↦ r ⟨appendRight [false] c, by simp [appendRight]⟩,
        fun c ↦ r ⟨appendRight [true] c, by simp [appendRight]⟩))
      (measurable_pi_apply _)
      (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hm1 : Measurable fun ω : Noise ↦ (shift [false] ω, shift [true] ω) :=
    (measurable_shift _).prodMk (measurable_shift _)
  change (noiseLaw μ).map (fun ω ↦ (ω (0, []), (shift [false] ω, shift [true] ω))) = _
  rw [(indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply _).aemeasurable hm1.aemeasurable).1 h2,
    (indepFun_iff_map_prod_eq_prod_map_map (measurable_shift _).aemeasurable
      (measurable_shift _).aemeasurable).1 h1, map_shift, map_shift]
  congr 1
  exact Measure.infinitePi_map_eval _ _

/-! ### Exponential lifetimes -/

/-- The lifetime `-log U / (b + d)` of a cell with noise `x = (U, V, K)`. -/
private noncomputable def ell (b d : ℝ) (x : CellNoise) : ℝ := -Real.log (x.1 : ℝ) / (b + d)

private lemma measurable_negLog (r : ℝ) : Measurable fun x : I ↦ -Real.log (x : ℝ) / r :=
  ((Real.measurable_log.comp measurable_subtype_coe).neg).div_const _

private lemma measurable_ell (b d : ℝ) : Measurable (ell b d) :=
  (measurable_negLog (b + d)).comp measurable_fst

private lemma hasLaw_negLog {r : ℝ} (hr : 0 < r) :
    HasLaw (fun x : I ↦ -Real.log (x : ℝ) / r) (expMeasure r) volume := by
  have := isProbabilityMeasure_expMeasure hr
  refine ⟨(measurable_negLog r).aemeasurable, Measure.ext_of_Iic _ _ fun y ↦ ?_⟩
  rw [Measure.map_apply (measurable_negLog r) measurableSet_Iic, ← ofReal_cdf,
    cdf_expMeasure_eq hr]
  by_cases hy : 0 ≤ y
  · simp only [hy, ↓reduceIte]
    have he0 : 0 < Real.exp (-(r * y)) := Real.exp_pos _
    have he1 : Real.exp (-(r * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    let e' : I := ⟨Real.exp (-(r * y)), he0.le, he1⟩
    have hsub1 : Set.Ici e' ⊆ (fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Set.Iic y := by
      intro x hx
      have hx' : Real.exp (-(r * y)) ≤ (x : ℝ) := hx
      have hlog := (Real.le_log_iff_exp_le (he0.trans_le hx')).2 hx'
      change -Real.log (x : ℝ) / r ≤ y
      rw [div_le_iff₀ hr]
      linarith
    have hsub2 : (fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Set.Iic y ⊆ Set.Ici e' ∪ {0} := by
      intro x hx
      change -Real.log (x : ℝ) / r ≤ y at hx
      rcases eq_or_lt_of_le x.2.1 with h0 | hpos
      · exact Or.inr (Subtype.ext h0.symm)
      · refine Or.inl ?_
        change Real.exp (-(r * y)) ≤ (x : ℝ)
        rw [div_le_iff₀ hr] at hx
        exact (Real.le_log_iff_exp_le hpos).1 (by linarith)
    have h0 : volume ({0} : Set I) = 0 := by
      rw [← Set.Icc_self, unitInterval.volume_Icc _ _, sub_self, ENNReal.ofReal_zero]
    have hIci : volume (Set.Ici e') = ENNReal.ofReal (1 - Real.exp (-(r * y))) :=
      unitInterval.volume_Ici _
    apply le_antisymm
    · calc volume ((fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Set.Iic y)
          ≤ volume (Set.Ici e' ∪ {0}) := measure_mono hsub2
        _ ≤ volume (Set.Ici e') + volume ({0} : Set I) := measure_union_le _ _
        _ = ENNReal.ofReal (1 - Real.exp (-(r * y))) := by rw [h0, add_zero, hIci]
    · rw [← hIci]
      exact measure_mono hsub1
  · simp only [hy, ↓reduceIte, ENNReal.ofReal_zero]
    have hempty : (fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Set.Iic y = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      change -Real.log (x : ℝ) / r ≤ y at hx
      have : 0 ≤ -Real.log (x : ℝ) / r :=
        div_nonneg (neg_nonneg.2 (Real.log_nonpos x.2.1 x.2.2)) hr.le
      linarith
    rw [hempty, measure_empty]

private lemma expMeasure_Ioi {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    expMeasure r (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(r * t))) := by
  have := isProbabilityMeasure_expMeasure hr
  have he1 : Real.exp (-(r * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
    cdf_expMeasure_eq hr]
  simp only [ht, ↓reduceIte]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1
  ring

/-- Integration against the exponential law, split at time `t ≥ 0`. -/
private lemma lintegral_expMeasure_split {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (z : ℝ≥0∞)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, (if t < s then z else g s) ∂expMeasure r =
      z * ENNReal.ofReal (Real.exp (-(r * t))) +
        ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (r * Real.exp (-(r * s))) * g s := by
  have hpdf : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hsplit : (fun s ↦ gammaPDF 1 r s * (if t < s then z else g s)) =
      fun s ↦ (Set.Ioi t).indicator (fun s ↦ gammaPDF 1 r s * z) s +
        (Set.Iic t).indicator (fun s ↦ gammaPDF 1 r s * g s) s := by
    funext s
    by_cases h : t < s
    · simp [h, Set.indicator, not_le.2 h]
    · simp [h, Set.indicator, not_lt.1 h]
  rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hpdf
    ((measurable_const.ite measurableSet_Ioi hg)), Pi.mul_def, hsplit,
    lintegral_add_left ((hpdf.mul_const z).indicator measurableSet_Ioi),
    lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Iic,
    lintegral_mul_const _ hpdf, ← withDensity_apply _ measurableSet_Ioi, ← gammaMeasure,
    ← expMeasure, expMeasure_Ioi hr ht, mul_comm, ← Set.Iic_union_Ioc_eq_Iic ht,
    lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl),
    setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))).symm]
  have h0 : ∫⁻ s in Set.Iio 0, gammaPDF 1 r s * g s = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ ↦ 0)
      (fun s hs ↦ by simp [gammaPDF_of_neg hs]), lintegral_zero]
  rw [h0, zero_add]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [gammaPDF_of_nonneg hs.1.le]
  simp

/-- Integration of a function of the coordinate `V`. -/
private lemma lintegral_unit_ite {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a c : ℝ≥0∞) :
    ∫⁻ v : I, (if (v : ℝ) < q then a else c) =
      ENNReal.ofReal q * a + ENNReal.ofReal (1 - q) * c := by
  set S : Set I := {v | (v : ℝ) < q}
  have hS : MeasurableSet S := measurableSet_lt measurable_subtype_coe measurable_const
  have hvS : volume S = ENNReal.ofReal q := by
    rw [show S = Set.Iio (⟨q, hq0, hq1⟩ : I) by ext v; exact Iff.rfl, unitInterval.volume_Iio]
  have hvSc : volume Sᶜ = ENNReal.ofReal (1 - q) := by
    rw [prob_compl_eq_one_sub hS, hvS, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hq0]
  have hf : (fun v : I ↦ if (v : ℝ) < q then a else c) =
      fun v ↦ S.indicator (fun _ ↦ a) v + Sᶜ.indicator (fun _ ↦ c) v := by
    funext v
    by_cases h : (v : ℝ) < q
    · simp [S, h, Set.indicator]
    · simp [S, h, Set.indicator]
  rw [hf, lintegral_add_left (measurable_const.indicator hS), lintegral_indicator_const hS,
    lintegral_indicator_const hS.compl, hvS, hvSc, mul_comm a, mul_comm c]

/-! ### The generating function of the population -/

/-- `z ^ n` for `n : ℕ∞`, with `z ^ ⊤ = 0`. -/
private noncomputable def epow (z : ℝ≥0∞) (n : ℕ∞) : ℝ≥0∞ := if n = ⊤ then 0 else z ^ n.toNat

private lemma epow_add (z : ℝ≥0∞) (m n : ℕ∞) : epow z (m + n) = epow z m * epow z n := by
  induction m using ENat.recTopCoe with
  | top => simp [epow]
  | coe m =>
    induction n using ENat.recTopCoe with
    | top => simp [epow]
    | coe n => simp [epow, ← Nat.cast_add, pow_add]

private lemma epow_le_one {z : ℝ≥0∞} (hz : z ≤ 1) (n : ℕ∞) : epow z n ≤ 1 := by
  unfold epow
  split_ifs
  · exact zero_le_one
  · exact pow_le_one₀ (by positivity) hz

private lemma measurable_epow (z : ℝ≥0∞) : Measurable (epow z) := Measurable.of_discrete

/-- The generating function `E[z ^ Z₀(t)]` of the population. -/
private noncomputable def pgf (b d : ℝ) (μ : Measure ℕ) (z : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, epow z (pop b d ω t) ∂(noiseLaw μ)

private lemma measurable_epow_pop (b d : ℝ) (z : ℝ≥0∞) (u : ℝ) :
    Measurable fun ω : Noise ↦ epow z (pop b d ω u) :=
  (measurable_epow z).comp ((measurable_pop b d).comp (measurable_const.prodMk measurable_id))

private lemma measurable_pgf (b d : ℝ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (z : ℝ≥0∞) :
    Measurable (pgf b d μ z) := by
  unfold pgf
  exact ((measurable_epow z).comp (measurable_pop b d)).lintegral_prod_right'

private lemma pgf_le_one (b d : ℝ) (μ : Measure ℕ) [IsProbabilityMeasure μ] {z : ℝ≥0∞}
    (hz : z ≤ 1) (t : ℝ) : pgf b d μ z t ≤ 1 :=
  (lintegral_mono fun _ ↦ epow_le_one hz _).trans (by simp)

/-- The generating function of the population in terms of the founder and its daughters. -/
private noncomputable def rootFun (b d : ℝ) (z : ℝ≥0∞) (t : ℝ)
    (w : CellNoise × (Noise × Noise)) : ℝ≥0∞ :=
  if t < ell b d w.1 then z else if (w.1.2.1 : ℝ) < b / (b + d) then
    epow z (pop b d w.2.1 (t - ell b d w.1)) * epow z (pop b d w.2.2 (t - ell b d w.1)) else 1

private lemma measurable_rootFun (b d : ℝ) (z : ℝ≥0∞) (t : ℝ) :
    Measurable (rootFun b d z t) := by
  have hm : ∀ f : CellNoise × (Noise × Noise) → Noise, Measurable f →
      Measurable fun w : CellNoise × (Noise × Noise) ↦ epow z (pop b d (f w) (t - ell b d w.1)) :=
    fun f hf ↦ (measurable_epow z).comp ((measurable_pop b d).comp
      ((measurable_const.sub ((measurable_ell b d).comp measurable_fst)).prodMk hf))
  exact Measurable.ite
    (measurableSet_lt measurable_const ((measurable_ell b d).comp measurable_fst))
    measurable_const (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))) measurable_const)
      ((hm _ (measurable_fst.comp measurable_snd)).mul (hm _ (measurable_snd.comp measurable_snd)))
      measurable_const)

private lemma epow_pop_eq_rootFun {b d : ℝ} (hbd : 0 < b + d) (z : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t)
    (ω : Noise) : epow z (pop b d ω t) = rootFun b d z t (rootSplit ω) := by
  have hL : ell b d (ω (0, [])) = lifetime b d ω (0, []) := rfl
  rw [pop_root, rootFun]
  simp only [rootSplit, hL]
  by_cases h : t < lifetime b d ω (0, [])
  · have h' : t - lifetime b d ω (0, []) < 0 := by linarith
    simp only [h, ht, and_self, ↓reduceIte, pop_of_neg hbd _ h', add_zero]
    simp [epow]
  · simp only [h, and_false, ↓reduceIte, zero_add]
    split_ifs
    · exact epow_add _ _ _
    · simp [epow]

private lemma pgf_eq_lintegral_cell {b d : ℝ} (hbd : 0 < b + d) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (z : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    pgf b d μ z t = ∫⁻ x, (if t < ell b d x then z else if (x.2.1 : ℝ) < b / (b + d) then
      pgf b d μ z (t - ell b d x) ^ 2 else 1) ∂cellLaw μ := by
  rw [pgf, lintegral_congr fun ω ↦ epow_pop_eq_rootFun hbd z ht ω,
    ← lintegral_map (measurable_rootFun b d z t) measurable_rootSplit, map_rootSplit,
    lintegral_prod _ (measurable_rootFun b d z t).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  simp only [rootFun]
  split_ifs
  · simp
  · rw [lintegral_prod_mul (measurable_epow_pop b d z _).aemeasurable
      (measurable_epow_pop b d z _).aemeasurable, sq]
    rfl
  · simp

/-- **The renewal equation for the generating function** (first-step analysis). -/
private lemma pgf_renewal {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (z : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    pgf b d μ z t = z * ENNReal.ofReal (Real.exp (-((b + d) * t))) +
      ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((b + d) * Real.exp (-((b + d) * s))) *
        (ENNReal.ofReal (b / (b + d)) * pgf b d μ z (t - s) ^ 2 +
          ENNReal.ofReal (1 - b / (b + d))) := by
  have hq0 : 0 ≤ b / (b + d) := div_nonneg hb hbd.le
  have hq1 : b / (b + d) ≤ 1 := (div_le_one hbd).2 (by linarith)
  have hgm : Measurable fun s ↦ ENNReal.ofReal (b / (b + d)) * pgf b d μ z (t - s) ^ 2 +
      ENNReal.ofReal (1 - b / (b + d)) :=
    ((((measurable_pgf b d μ z).comp (measurable_const.sub measurable_id)).pow_const
      2).const_mul _).add_const _
  rw [pgf_eq_lintegral_cell hbd μ z ht, cellLaw, lintegral_prod _ ?_]
  · have hin : ∀ u : I, ∫⁻ vk : I × ℕ, (if t < ell b d (u, vk) then z else
        if (vk.1 : ℝ) < b / (b + d) then pgf b d μ z (t - ell b d (u, vk)) ^ 2 else 1)
          ∂(volume.prod μ) =
        (if t < -Real.log (u : ℝ) / (b + d) then z else
          ENNReal.ofReal (b / (b + d)) * pgf b d μ z (t - -Real.log (u : ℝ) / (b + d)) ^ 2 +
            ENNReal.ofReal (1 - b / (b + d))) := by
      intro u
      have hm : Measurable fun vk : I × ℕ ↦ ell b d (u, vk) :=
        (measurable_ell b d).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ (Measurable.aemeasurable (by
        refine Measurable.ite (measurableSet_lt measurable_const hm) measurable_const
          (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
          measurable_const) (((measurable_pgf b d μ z).comp
            (measurable_const.sub hm)).pow_const 2) measurable_const)))]
      have hell : ∀ vk : I × ℕ, ell b d (u, vk) = -Real.log (u : ℝ) / (b + d) := fun _ ↦ rfl
      simp only [hell, lintegral_const, measure_univ, mul_one]
      change ∫⁻ v : I, (if t < -Real.log (u : ℝ) / (b + d) then z else
        if (v : ℝ) < b / (b + d) then pgf b d μ z (t - -Real.log (u : ℝ) / (b + d)) ^ 2
          else 1) = _
      split_ifs
      · simp
      · rw [lintegral_unit_ite hq0 hq1, mul_one]
    rw [lintegral_congr hin]
    have hlaw := (hasLaw_negLog hbd).map_eq
    rw [← lintegral_map (f := fun s ↦ if t < s then z else
        ENNReal.ofReal (b / (b + d)) * pgf b d μ z (t - s) ^ 2 + ENNReal.ofReal (1 - b / (b + d)))
        (measurable_const.ite measurableSet_Ioi hgm) (measurable_negLog (b + d)), hlaw,
      lintegral_expMeasure_split hbd ht z hgm]
  · exact (Measurable.ite (measurableSet_lt measurable_const (measurable_ell b d))
      measurable_const (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp
        (measurable_fst.comp measurable_snd)) measurable_const)
        (((measurable_pgf b d μ z).comp (measurable_const.sub (measurable_ell b d))).pow_const 2)
        measurable_const)).aemeasurable

/-! ### Kendall's generating function -/

/-- Kendall's generating function `E[z ^ X(u)]` of the linear birth–death process with rates
`b ≠ d`, in closed form. -/
private noncomputable def kpgf (b d z u : ℝ) : ℝ :=
  1 - (b - d) * Real.exp ((b - d) * u) * (1 - z) /
    (b * (1 - z) * Real.exp ((b - d) * u) + b * z - d)

private lemma kpgf_den_pos {b d z u : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hz1 : z < 1) (hu : 0 ≤ u) :
    0 < b * (1 - z) * Real.exp ((b - d) * u) + b * z - d := by
  have hE : 1 ≤ Real.exp ((b - d) * u) := Real.one_le_exp (mul_nonneg (by linarith) hu)
  have hb1 : 0 ≤ b * (1 - z) := mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma hasSum_kpgf {b d z u : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hu : 0 ≤ u) :
    HasSum (fun n ↦ LinearBirthDeath.prob b d u n * z ^ n) (kpgf b d z u) :=
  LinearBirthDeath.hasSum_prob_mul_pow_of_ne (by linarith) hd hu hdb.ne'
    (by rw [abs_of_nonneg hz0]; linarith)

private lemma kpgf_nonneg {b d z u : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hu : 0 ≤ u) : 0 ≤ kpgf b d z u :=
  (hasSum_kpgf hd hdb hz0 hz1 hu).nonneg fun n ↦
    mul_nonneg (LinearBirthDeath.prob_nonneg (by linarith) hd hu n) (pow_nonneg hz0 n)

private lemma kpgf_le_one {b d z u : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hu : 0 ≤ u) : kpgf b d z u ≤ 1 :=
  hasSum_le (fun n ↦ mul_le_of_le_one_right (LinearBirthDeath.prob_nonneg (by linarith) hd hu n)
    (pow_le_one₀ hz0 hz1.le)) (hasSum_kpgf hd hdb hz0 hz1 hu)
    (LinearBirthDeath.hasSum_prob (by linarith) hd hu)

private lemma kpgf_zero {b d z : ℝ} (hdb : d < b) : kpgf b d z 0 = z := by
  have h : b - d ≠ 0 := by linarith
  simp only [kpgf, mul_zero, Real.exp_zero, mul_one]
  have h2 : b * (1 - z) + b * z - d = b - d := by ring
  rw [h2]
  field_simp
  ring

/-- Kendall's generating function solves the backward equation `K' = d - (b + d) K + b K²`. -/
private lemma hasDerivAt_kpgf {b d z u : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hz1 : z < 1)
    (hu : 0 ≤ u) :
    HasDerivAt (kpgf b d z)
      (d - (b + d) * kpgf b d z u + b * kpgf b d z u ^ 2) u := by
  have hD := kpgf_den_pos hd hdb hz1 hu
  have hE : HasDerivAt (fun u ↦ Real.exp ((b - d) * u)) (Real.exp ((b - d) * u) * (b - d)) u := by
    have := ((hasDerivAt_id u).const_mul (b - d)).exp
    simpa using this
  have hN : HasDerivAt (fun u ↦ (b - d) * Real.exp ((b - d) * u) * (1 - z))
      ((b - d) * (Real.exp ((b - d) * u) * (b - d)) * (1 - z)) u :=
    (hE.const_mul (b - d)).mul_const (1 - z)
  have hDd : HasDerivAt (fun u ↦ b * (1 - z) * Real.exp ((b - d) * u) + b * z - d)
      (b * (1 - z) * (Real.exp ((b - d) * u) * (b - d))) u :=
    ((hE.const_mul (b * (1 - z))).add_const (b * z)).sub_const d
  refine ((hN.div hDd hD.ne').const_sub 1).congr_deriv ?_
  simp only [kpgf]
  generalize Real.exp ((b - d) * u) = E at hD ⊢
  have hD' : b * (E * (1 - z) + z) - d ≠ 0 := by
    have h : b * (E * (1 - z) + z) - d = b * (1 - z) * E + b * z - d := by ring
    rw [h]
    exact hD.ne'
  field_simp
  ring

private lemma continuousOn_kpgf_sub {b d z t : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hz1 : z < 1) :
    ContinuousOn (fun s ↦ kpgf b d z (t - s)) (Set.Icc 0 t) := fun s hs ↦
  ((hasDerivAt_kpgf hd hdb hz1 (by linarith [hs.2] : 0 ≤ t - s)).continuousAt.comp
    (continuousAt_const.sub continuousAt_id)).continuousWithinAt

/-- **Kendall's generating function solves the renewal equation.** -/
private lemma kpgf_renewal {b d z : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hz1 : z < 1) {t : ℝ}
    (ht : 0 ≤ t) :
    kpgf b d z t = z * Real.exp (-((b + d) * t)) +
      ∫ s in Set.Ioc 0 t, (b + d) * Real.exp (-((b + d) * s)) *
        (b / (b + d) * kpgf b d z (t - s) ^ 2 + (1 - b / (b + d))) := by
  have hbd : 0 < b + d := by linarith
  set G : ℝ → ℝ := fun s ↦ -(Real.exp (-((b + d) * s)) * kpgf b d z (t - s))
  set G' : ℝ → ℝ := fun s ↦ (b + d) * Real.exp (-((b + d) * s)) *
    (b / (b + d) * kpgf b d z (t - s) ^ 2 + (1 - b / (b + d)))
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt G (G' s) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hts : 0 ≤ t - s := by linarith [hs.2]
    have h1 := (((hasDerivAt_id s).const_mul (b + d)).neg).exp
    have h2 := (hasDerivAt_kpgf hd hdb hz1 hts).comp s ((hasDerivAt_id s).const_sub t)
    refine (h1.mul h2).neg.congr_deriv ?_
    simp only [G', id, mul_one, Pi.neg_apply, Function.comp_apply]
    field_simp
    ring
  have hcont : ContinuousOn G' (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_id).neg)).mul
      ((continuousOn_const.mul ((continuousOn_kpgf_sub hd hdb hz1).pow 2)).add continuousOn_const)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_of_le ht] at hint
  rw [hint]
  simp only [G, sub_self, kpgf_zero hdb, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero]
  ring

/-! ### The generating function of the tree is Kendall's -/

private lemma integrableOn_Ioc_of_abs_le {f : ℝ → ℝ} {t : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 t))) (C : ℝ)
    (h : ∀ s ∈ Set.Ioc 0 t, |f s| ≤ C) : IntegrableOn f (Set.Ioc 0 t) :=
  IntegrableOn.of_bound measure_Ioc_lt_top hf C
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact h s hs))

private lemma pgf_toReal_renewal {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    (pgf b d μ (ENNReal.ofReal z) t).toReal = z * Real.exp (-((b + d) * t)) +
      ∫ s in Set.Ioc 0 t, (b + d) * Real.exp (-((b + d) * s)) *
        (b / (b + d) * (pgf b d μ (ENNReal.ofReal z) (t - s)).toReal ^ 2 +
          (1 - b / (b + d))) := by
  set F := pgf b d μ (ENNReal.ofReal z)
  have hz : ENNReal.ofReal z ≤ 1 := ENNReal.ofReal_le_one.2 hz1
  have hF1 : ∀ u, F u ≤ 1 := pgf_le_one b d μ hz
  have hFt : ∀ u, F u ≠ ⊤ := fun u ↦ ((hF1 u).trans_lt ENNReal.one_lt_top).ne
  have hq0 : 0 ≤ b / (b + d) := div_nonneg hb hbd.le
  have hq1 : b / (b + d) ≤ 1 := (div_le_one hbd).2 (by linarith)
  set g : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((b + d) * Real.exp (-((b + d) * s))) *
    (ENNReal.ofReal (b / (b + d)) * F (t - s) ^ 2 + ENNReal.ofReal (1 - b / (b + d)))
  have hgm : Measurable g :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_id).neg))).mul
      (((((measurable_pgf b d μ _).comp (measurable_const.sub measurable_id)).pow_const
        2).const_mul _).add_const _)
  have hglt : ∀ s, g s < ⊤ := fun s ↦ by
    have h1 : F (t - s) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (hFt _)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1.lt_top, ENNReal.ofReal_lt_top⟩)
  have hren := pgf_renewal hb hd hbd μ (ENNReal.ofReal z) ht
  have hLt : ∫⁻ s in Set.Ioc 0 t, g s ≠ ⊤ :=
    ((le_add_self.trans_eq hren.symm).trans_lt ((hF1 t).trans_lt ENNReal.one_lt_top)).ne
  change F t = _ + ∫⁻ s in Set.Ioc 0 t, g s at hren
  rw [hren, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    hLt, ← integral_toReal hgm.aemeasurable (ae_of_all _ hglt), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hz0, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp only [g]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (hFt _))) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hq0,
    ENNReal.toReal_ofReal (by linarith)]

/-- **The generating function of the population is Kendall's** (uniqueness for the renewal
equation, by Gronwall's iteration). -/
private lemma pgf_toReal_eq_kpgf {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {t : ℝ} (ht : 0 ≤ t) :
    (pgf b d μ (ENNReal.ofReal z) t).toReal = kpgf b d z t := by
  have hb : 0 ≤ b := by linarith
  have hbd : 0 < b + d := by linarith
  set lam := b + d
  set q := b / lam
  have hq0 : 0 ≤ q := div_nonneg hb hbd.le
  have hq1 : q ≤ 1 := (div_le_one hbd).2 (by linarith)
  set F : ℝ → ℝ := fun u ↦ (pgf b d μ (ENNReal.ofReal z) u).toReal
  have hz : ENNReal.ofReal z ≤ 1 := ENNReal.ofReal_le_one.2 hz1.le
  have hF0 : ∀ u, 0 ≤ F u := fun u ↦ ENNReal.toReal_nonneg
  have hF1 : ∀ u, F u ≤ 1 := fun u ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact pgf_le_one b d μ hz u)
  have hFm : Measurable F := (measurable_pgf b d μ _).ennreal_toReal
  set Δ : ℝ → ℝ := fun u ↦ F u - kpgf b d z u
  have hΔ2 : ∀ u, 0 ≤ u → |Δ u| ≤ 2 := fun u hu ↦ by
    have h1 := kpgf_nonneg hd hdb hz0 hz1 hu
    have h2 := kpgf_le_one hd hdb hz0 hz1 hu
    rw [abs_le]
    constructor <;> linarith [hF0 u, hF1 u]
  -- the integrand of the difference of the two renewal equations
  have hmeasK : ∀ u, AEStronglyMeasurable (fun s ↦ kpgf b d z (u - s))
      (volume.restrict (Set.Ioc 0 u)) := fun u ↦
    ((continuousOn_kpgf_sub hd hdb hz1).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have hmeasF : ∀ u, AEStronglyMeasurable (fun s ↦ F (u - s)) (volume.restrict (Set.Ioc 0 u)) :=
    fun u ↦ (hFm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hexp_m : AEStronglyMeasurable (fun s : ℝ ↦ lam * Real.exp (-(lam * s)))
      (volume.restrict (Set.Ioc 0 t)) :=
    (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_id).neg)).aestronglyMeasurable
  have hbound : ∀ u, 0 ≤ u → |Δ u| ≤ ∫ s in Set.Ioc 0 u, 2 * lam * |Δ (u - s)| := by
    intro u hu
    have hexp : ∀ s, 0 ≤ s → lam * Real.exp (-(lam * s)) ≤ lam := fun s hs ↦
      mul_le_of_le_one_right hbd.le (Real.exp_le_one_iff.2 (by nlinarith))
    have hEm : AEStronglyMeasurable (fun s : ℝ ↦ lam * Real.exp (-(lam * s)))
        (volume.restrict (Set.Ioc 0 u)) :=
      (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_id).neg)).aestronglyMeasurable
    have hIF : IntegrableOn (fun s ↦ lam * Real.exp (-(lam * s)) * (q * F (u - s) ^ 2 + (1 - q)))
        (Set.Ioc 0 u) := by
      refine integrableOn_Ioc_of_abs_le (hEm.mul (((hmeasF u).pow 2).const_mul q |>.add
        aestronglyMeasurable_const)) lam fun s hs ↦ ?_
      have h1 : 0 ≤ q * F (u - s) ^ 2 + (1 - q) := by
        have := hF0 (u - s); positivity
      have h2 : q * F (u - s) ^ 2 + (1 - q) ≤ 1 := by
        have := pow_le_one₀ (hF0 (u - s)) (hF1 (u - s)) (n := 2); nlinarith
      rw [abs_of_nonneg (mul_nonneg (by positivity) h1)]
      calc lam * Real.exp (-(lam * s)) * (q * F (u - s) ^ 2 + (1 - q))
          ≤ lam * Real.exp (-(lam * s)) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ lam := by rw [mul_one]; exact hexp s hs.1.le
    have hIK : IntegrableOn (fun s ↦ lam * Real.exp (-(lam * s)) *
        (q * kpgf b d z (u - s) ^ 2 + (1 - q))) (Set.Ioc 0 u) := by
      refine integrableOn_Ioc_of_abs_le (hEm.mul (((hmeasK u).pow 2).const_mul q |>.add
        aestronglyMeasurable_const)) lam fun s hs ↦ ?_
      have hus : 0 ≤ u - s := by linarith [hs.2]
      have hk0 := kpgf_nonneg hd hdb hz0 hz1 hus
      have hk1 := kpgf_le_one hd hdb hz0 hz1 hus
      have h1 : 0 ≤ q * kpgf b d z (u - s) ^ 2 + (1 - q) := by positivity
      have h2 : q * kpgf b d z (u - s) ^ 2 + (1 - q) ≤ 1 := by
        have := pow_le_one₀ hk0 hk1 (n := 2); nlinarith
      rw [abs_of_nonneg (mul_nonneg (by positivity) h1)]
      calc lam * Real.exp (-(lam * s)) * (q * kpgf b d z (u - s) ^ 2 + (1 - q))
          ≤ lam * Real.exp (-(lam * s)) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ lam := by rw [mul_one]; exact hexp s hs.1.le
    have hIΔ : IntegrableOn (fun s ↦ 2 * lam * |Δ (u - s)|) (Set.Ioc 0 u) :=
      integrableOn_Ioc_of_abs_le ((((hmeasF u).sub (hmeasK u)).norm).const_mul (2 * lam))
        (2 * lam * 2) fun s hs ↦ by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hΔ2 _ (by linarith [hs.2])) (by positivity)
    have hdiff : Δ u = ∫ s in Set.Ioc 0 u, (lam * Real.exp (-(lam * s)) *
        (q * F (u - s) ^ 2 + (1 - q)) - lam * Real.exp (-(lam * s)) *
          (q * kpgf b d z (u - s) ^ 2 + (1 - q))) := by
      rw [integral_sub hIF hIK]
      simp only [Δ, F]
      rw [pgf_toReal_renewal hb hd hbd μ hz0 hz1.le hu, kpgf_renewal hd hdb hz1 hu]
      ring
    rw [hdiff]
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on
      ((hIF.sub hIK).abs) hIΔ measurableSet_Ioc fun s hs ↦ ?_)
    have hus : 0 ≤ u - s := by linarith [hs.2]
    have hk0 := kpgf_nonneg hd hdb hz0 hz1 hus
    have hk1 := kpgf_le_one hd hdb hz0 hz1 hus
    have heq : lam * Real.exp (-(lam * s)) * (q * F (u - s) ^ 2 + (1 - q)) -
        lam * Real.exp (-(lam * s)) * (q * kpgf b d z (u - s) ^ 2 + (1 - q)) =
        (lam * Real.exp (-(lam * s)) * q * (F (u - s) + kpgf b d z (u - s))) * Δ (u - s) := by
      simp only [Δ]; ring
    rw [heq, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hsum : 0 ≤ F (u - s) + kpgf b d z (u - s) := by linarith [hF0 (u - s)]
    rw [abs_of_nonneg (by positivity)]
    calc lam * Real.exp (-(lam * s)) * q * (F (u - s) + kpgf b d z (u - s))
        ≤ lam * 1 * 1 * 2 := by
          gcongr
          · exact Real.exp_le_one_iff.2 (by nlinarith [hs.1])
          · linarith [hF1 (u - s)]
      _ = 2 * lam := by ring
  -- Gronwall iteration
  have hiter : ∀ n : ℕ, ∀ u, 0 ≤ u → |Δ u| ≤ 2 * (2 * lam * u) ^ n / n.factorial := by
    intro n
    induction n with
    | zero => intro u hu; simpa using hΔ2 u hu
    | succ n ih =>
      intro u hu
      refine (hbound u hu).trans ?_
      have hI : IntegrableOn (fun s ↦ 2 * lam * |Δ (u - s)|) (Set.Ioc 0 u) :=
        integrableOn_Ioc_of_abs_le ((((hmeasF u).sub (hmeasK u)).norm).const_mul (2 * lam))
          (2 * lam * 2) fun s hs ↦ by
            rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hΔ2 _ (by linarith [hs.2])) (by positivity)
      have hP : IntegrableOn (fun s ↦ 2 * lam * (2 * (2 * lam * (u - s)) ^ n / n.factorial))
          (Set.Ioc 0 u) :=
        (Continuous.integrableOn_Ioc (by fun_prop))
      refine (setIntegral_mono_on hI hP measurableSet_Ioc fun s hs ↦
        mul_le_mul_of_nonneg_left (ih (u - s) (by linarith [hs.2])) (by positivity)).trans
        (le_of_eq ?_)
      rw [← intervalIntegral.integral_of_le hu]
      have h1 : ∫ s in (0 : ℝ)..u, 2 * lam * (2 * (2 * lam * (u - s)) ^ n / n.factorial) =
          2 * lam * (2 * (2 * lam) ^ n / n.factorial) * ∫ s in (0 : ℝ)..u, (u - s) ^ n := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext s
        rw [mul_pow]
        ring
      rw [h1, intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ n) u, sub_self, sub_zero,
        integral_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        zero_pow (Nat.succ_ne_zero n), sub_zero]
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring_nf
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 2 * (2 * lam * t) ^ n / n.factorial) Filter.atTop
      (nhds 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * lam * t)).const_mul 2
    simpa [mul_div_assoc] using this
  have h0 : |Δ t| ≤ 0 := ge_of_tendsto' hlim fun n ↦ hiter n t ht
  have : Δ t = 0 := abs_nonpos_iff.1 h0
  simpa [Δ, F, sub_eq_zero] using this

/-! ### Kendall's law of the population -/

/-- Uniqueness of the coefficients of a bounded power series vanishing on `(0, 1)`. -/
private lemma coeff_eq_zero {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    (h : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun n ↦ c n * z ^ n) 0) (n : ℕ) : c n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hbound : ∀ z : ℝ, 0 < z → z ≤ 1 / 2 → |c n| ≤ 2 * z := by
    intro z hz0 hz1
    have hzn : z ^ n ≠ 0 := pow_ne_zero n hz0.ne'
    have h1 : HasSum (fun m ↦ c (m + n) * z ^ (m + n)) 0 := by
      have h0 := (hasSum_nat_add_iff' n).2 (h z hz0 (by linarith))
      have hs : ∑ i ∈ Finset.range n, c i * z ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.1 hi), zero_mul]
      rwa [hs, sub_zero] at h0
    have h2 : HasSum (fun m ↦ c (m + n) * z ^ m) 0 := by
      have := h1.div_const (z ^ n)
      rw [zero_div] at this
      convert this using 1
      funext m
      rw [pow_add]
      field_simp
    have h3 := (hasSum_nat_add_iff' 1).2 h2
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_zero, mul_one,
      zero_sub] at h3
    have hg : HasSum (fun m : ℕ ↦ z ^ (m + 1)) (z * (1 - z)⁻¹) := by
      have := (hasSum_geometric_of_lt_one hz0.le (by linarith)).mul_left z
      convert this using 1
      funext m
      ring
    have hle := h3.norm_le_of_bounded hg fun m ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hz0]
      exact mul_le_of_le_one_left (pow_nonneg hz0.le _) (hc _)
    rw [norm_neg, Real.norm_eq_abs] at hle
    have h4 : z * (1 - z)⁻¹ ≤ 2 * z := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  by_contra hne
  have hpos : 0 < |c n| := abs_pos.2 hne
  have := hbound (min (1 / 2) (|c n| / 4)) (lt_min (by norm_num) (by positivity)) (min_le_left _ _)
  have h5 : min (1 / 2) (|c n| / 4) ≤ |c n| / 4 := min_le_right _ _
  linarith

private lemma epow_eq_tsum (z : ℝ≥0∞) (m : ℕ∞) :
    epow z m = ∑' n : ℕ, z ^ n * (if m = (n : ℕ∞) then 1 else 0) := by
  induction m using ENat.recTopCoe with
  | top => simp [epow]
  | coe m =>
    rw [tsum_eq_single m fun n hn ↦ by simp [Ne.symm hn]]
    simp [epow]

private lemma measurable_pop_at (b d t : ℝ) : Measurable fun ω : Noise ↦ pop b d ω t :=
  (measurable_pop b d).comp (measurable_const.prodMk measurable_id)

private lemma pgf_eq_tsum (b d : ℝ) (μ : Measure ℕ) (z : ℝ≥0∞) (t : ℝ) :
    pgf b d μ z t = ∑' n : ℕ, z ^ n * noiseLaw μ {ω | pop b d ω t = n} := by
  have hm : ∀ n : ℕ, MeasurableSet {ω : Noise | pop b d ω t = n} := fun n ↦
    measurable_pop_at b d t (measurableSet_singleton _)
  rw [pgf]
  simp_rw [epow_eq_tsum]
  rw [lintegral_tsum fun n ↦ ((measurable_const.ite (hm n) measurable_const).const_mul
    _).aemeasurable]
  congr 1
  funext n
  rw [lintegral_const_mul _ (measurable_const.ite (hm n) measurable_const)]
  congr 1
  rw [← lintegral_indicator_one (hm n)]
  refine lintegral_congr fun ω ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

/-- **Kendall's law of the population of the tree**: for `t ≥ 0`,
`P(Z₀(t) = n) = prob r₀ d₀ t n`. -/
private lemma noiseLaw_pop_eq {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    noiseLaw μ {ω | pop b d ω t = n} = ENNReal.ofReal (LinearBirthDeath.prob b d t n) := by
  have hb : 0 ≤ b := by linarith
  set a : ℕ → ℝ := fun n ↦ (noiseLaw μ {ω | pop b d ω t = n}).toReal
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ ENNReal.toReal_nonneg
  have ha1 : ∀ n, a n ≤ 1 := fun n ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hp0 : ∀ n, 0 ≤ LinearBirthDeath.prob b d t n := LinearBirthDeath.prob_nonneg hb hd ht
  have hp1 : ∀ n, LinearBirthDeath.prob b d t n ≤ 1 := fun n ↦
    le_hasSum (LinearBirthDeath.hasSum_prob hb hd ht) n fun m _ ↦ hp0 m
  have hsum : ∀ z : ℝ, 0 ≤ z → z < 1 → HasSum (fun n ↦ a n * z ^ n) (kpgf b d z t) := by
    intro z hz0 hz1
    have h1 := pgf_toReal_eq_kpgf hd hdb μ hz0 hz1 ht
    have hne : ∑' n : ℕ, ENNReal.ofReal z ^ n * noiseLaw μ {ω | pop b d ω t = n} ≠ ⊤ := by
      rw [← pgf_eq_tsum]
      exact ((pgf_le_one b d μ (ENNReal.ofReal_le_one.2 hz1.le) t).trans_lt
        ENNReal.one_lt_top).ne
    rw [pgf_eq_tsum, ENNReal.tsum_toReal_eq fun n ↦ ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)] at h1
    rw [← h1]
    convert (ENNReal.summable_toReal hne).hasSum using 1
    funext n
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hz0, mul_comm]
  have hc := coeff_eq_zero (c := fun n ↦ a n - LinearBirthDeath.prob b d t n)
    (fun n ↦ by rw [abs_le]; constructor <;> linarith [ha0 n, ha1 n, hp0 n, hp1 n])
    (fun z hz0 hz1 ↦ by
      have := (hsum z hz0.le hz1).sub (hasSum_kpgf hd hdb hz0.le hz1 ht)
      rw [sub_self] at this
      convert this using 1
      funext n
      ring) n
  have han : a n = LinearBirthDeath.prob b d t n := sub_eq_zero.1 hc
  rw [← han, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma noiseLaw_pop_eq_of_neg {b d : ℝ} (hbd : 0 < b + d) (μ : Measure ℕ) {t : ℝ}
    (ht : t < 0) {n : ℕ} (hn : n ≠ 0) : noiseLaw μ {ω | pop b d ω t = n} = 0 := by
  have : {ω | pop b d ω t = n} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, pop_of_neg hbd ω ht]
    exact_mod_cast hn.symm
  rw [this, measure_empty]

/-! ### Ancestors of a cell -/

/-- The ancestor of `p` at depth `j`: the last `j` daughter choices of `p`. -/
private def anc (p : List Bool) (j : ℕ) : List Bool := p.drop (p.length - j)

private lemma length_anc {p : List Bool} {j : ℕ} (hj : j ≤ p.length) :
    (anc p j).length = j := by
  simp only [anc, List.length_drop]
  omega

private lemma anc_cons {x : Bool} {p : List Bool} {j : ℕ} (hj : j ≤ p.length) :
    anc (x :: p) j = anc p j := by
  simp only [anc, List.length_cons]
  rw [show p.length + 1 - j = (p.length - j) + 1 by omega, List.drop_succ_cons]

private lemma anc_self (p : List Bool) : anc p p.length = p := by
  simp [anc]

private lemma birthTime_eq_sum (b d : ℝ) (ω : Noise) (i : ℕ) :
    ∀ p : List Bool,
      birthTime b d ω i p = ∑ j ∈ Finset.range p.length, lifetime b d ω (i, anc p j)
  | [] => by simp [birthTime]
  | x :: p => by
      rw [birthTime, birthTime_eq_sum b d ω i p, List.length_cons, Finset.sum_range_succ,
        anc_cons le_rfl, anc_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [anc_cons (Finset.mem_range.1 hj).le]

private lemma isBorn_iff (b d : ℝ) (ω : Noise) (i : ℕ) :
    ∀ p : List Bool,
      IsBorn 1 b d ω i p ↔ i < 1 ∧ ∀ j < p.length, Divides b d ω (i, anc p j)
  | [] => by simp [IsBorn]
  | x :: p => by
      rw [IsBorn, isBorn_iff b d ω i p, List.length_cons]
      constructor
      · rintro ⟨⟨hi, h⟩, hd⟩
        refine ⟨hi, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [anc_cons hj.le]
          exact h j hj
        · rw [anc_cons le_rfl, anc_self]
          exact hd
      · rintro ⟨hi, h⟩
        refine ⟨⟨hi, fun j hj ↦ ?_⟩, ?_⟩
        · have := h j (by omega)
          rwa [anc_cons hj.le] at this
        · have := h p.length (by omega)
          rwa [anc_cons le_rfl, anc_self] at this

/-- The noise of the strict ancestors of the cell `(0, p)`. -/
private def ancVec (p : List Bool) (ω : Noise) : Fin p.length → CellNoise :=
  fun j ↦ ω (0, anc p j)

private lemma isBorn_iff_ancVec {b d : ℝ} (ω : Noise) (p : List Bool) :
    IsBorn 1 b d ω 0 p ↔ ∀ j : Fin p.length, ((ancVec p ω j).2.1 : ℝ) < b / (b + d) := by
  rw [isBorn_iff]
  simp only [zero_lt_one, true_and]
  exact ⟨fun h j ↦ h j j.2, fun h j hj ↦ h ⟨j, hj⟩⟩

private lemma birthTime_eq_ancVec (b d : ℝ) (ω : Noise) (p : List Bool) :
    birthTime b d ω 0 p = ∑ j : Fin p.length, ell b d (ancVec p ω j) := by
  rw [birthTime_eq_sum, ← Fin.sum_univ_eq_sum_range]
  rfl

private lemma measurable_ancVec (p : List Bool) : Measurable (ancVec p) := by
  unfold ancVec
  fun_prop

private lemma map_ancVec (μ : Measure ℕ) [IsProbabilityMeasure μ] (p : List Bool) :
    (noiseLaw μ).map (ancVec p) = Measure.pi fun _ : Fin p.length ↦ cellLaw μ := by
  rw [← Measure.infinitePi_eq_pi]
  refine Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Cell ↦ cellLaw μ)
    (f := fun j : Fin p.length ↦ ((0 : ℕ), anc p j)) ?_
  intro j j' h
  have h' := congrArg (fun c : Cell ↦ c.2.length) h
  simp only at h'
  rw [length_anc j.2.le, length_anc j'.2.le] at h'
  exact Fin.ext h'

private lemma map_ancVec_shift (μ : Measure ℕ) [IsProbabilityMeasure μ] (p : List Bool) :
    (noiseLaw μ).map (fun ω ↦ (ancVec p ω, shift p ω)) =
      (Measure.pi fun _ : Fin p.length ↦ cellLaw μ).prod (noiseLaw μ) := by
  have h : IndepFun (ancVec p) (shift p) (noiseLaw μ) :=
    indepFun_of_disjoint μ (S := {c | c.2.length < p.length})
      (T := {c | p.length ≤ c.2.length})
      (by rw [Set.disjoint_left]; intro c h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; omega)
      (fun r j ↦ r ⟨(0, anc p j), by
        simp only [Set.mem_ofPred_eq]; rw [length_anc j.2.le]; exact j.2⟩)
      (fun r c ↦ r ⟨appendRight p c, by simp [appendRight]⟩)
      (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_ancVec p).aemeasurable
    (measurable_shift p).aemeasurable).1 h, map_ancVec, map_shift]

/-! ### Birth times have Gamma laws -/

private lemma map_sum_negLog {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure I)).map
        (fun a ↦ ∑ j, -Real.log (a j : ℝ) / r) = gammaMeasure (n + 1) r := by
  set P := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  set T : ℕ → (ℕ → I) → ℝ := fun i x ↦ -Real.log (x i : ℝ) / r
  have hr' : (0 : ℝ≥0) < ⟨r, hr.le⟩ := hr
  have hT : ∀ i, HasLaw (T i) (expMeasure ((⟨r, hr.le⟩ : ℝ≥0) : ℝ)) P := fun i ↦
    (hasLaw_negLog hr).comp
      ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hind : iIndepFun T P :=
    iIndepFun_infinitePi (X := fun _ (x : I) ↦ -Real.log (x : ℝ) / r) fun _ ↦ measurable_negLog r
  have hS : P.map (PoissonProcess.arrivalTime T (n + 1)) = gammaMeasure (n + 1) r :=
    (PoissonProcess.hasLaw_arrivalTime hr' hT hind n).map_eq
  have hres : P.map (fun (x : ℕ → I) (j : Fin (n + 1)) ↦ x j) =
      Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure I) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ (volume : Measure I))
      (f := fun j : Fin (n + 1) ↦ (j : ℕ)) Fin.val_injective
  have hm : Measurable fun a : Fin (n + 1) → I ↦ ∑ j, -Real.log (a j : ℝ) / r :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_negLog r).comp (measurable_pi_apply j)
  rw [← hres, Measure.map_map hm (by fun_prop)]
  convert hS using 2
  funext x
  simp only [Function.comp_apply, PoissonProcess.arrivalTime, T]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ -Real.log (x i : ℝ) / r) (n + 1)

/-- Integration over the noise of `k ≥ 1` ancestors: the event that all of them divide has
probability `q^k`, and the sum of their lifetimes has the law `Γ(k, b + d)`. -/
private lemma lintegral_pi_cell {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, (if ∀ j, ((x j).2.1 : ℝ) < b / (b + d) then H (∑ j, ell b d (x j)) else 0)
        ∂(Measure.pi fun _ : Fin k ↦ cellLaw μ) =
      ENNReal.ofReal (b / (b + d)) ^ k * ∫⁻ s, H s ∂(gammaMeasure k (b + d)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hq0 : 0 ≤ b / (b + d) := div_nonneg hb hbd.le
  have hq1 : b / (b + d) ≤ 1 := (div_le_one hbd).2 (by linarith)
  set e := MeasurableEquiv.arrowProdEquivProdArrow I (I × ℕ) (Fin (n + 1))
  have hpi := measurePreserving_arrowProdEquivProdArrow I (I × ℕ) (Fin (n + 1))
    (fun _ ↦ (volume : Measure I)) (fun _ ↦ (volume : Measure I).prod μ)
  set D : Set (Fin (n + 1) → I × ℕ) := Set.pi Set.univ fun _ ↦ {w | (w.1 : ℝ) < b / (b + d)}
  have hD : MeasurableSet D := MeasurableSet.univ_pi fun _ ↦
    measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const
  have hsm : Measurable fun a : Fin (n + 1) → I ↦ ∑ j, -Real.log (a j : ℝ) / (b + d) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_negLog _).comp (measurable_pi_apply j)
  set F : (Fin (n + 1) → I) × (Fin (n + 1) → I × ℕ) → ℝ≥0∞ := fun y ↦
    H (∑ j, -Real.log (y.1 j : ℝ) / (b + d)) * D.indicator 1 y.2
  have hF : Measurable F :=
    (hH.comp (hsm.comp measurable_fst)).mul ((measurable_one.indicator hD).comp measurable_snd)
  have hfun : ∀ x : Fin (n + 1) → CellNoise,
      (if ∀ j, ((x j).2.1 : ℝ) < b / (b + d) then H (∑ j, ell b d (x j)) else 0) = F (e x) := by
    intro x
    change _ = H (∑ j, -Real.log ((x j).1 : ℝ) / (b + d)) * D.indicator 1 (fun j ↦ (x j).2)
    by_cases h : ∀ j, ((x j).2.1 : ℝ) < b / (b + d)
    · have hx : (fun j ↦ (x j).2) ∈ D := fun j _ ↦ h j
      simp only [h, implies_true, ↓reduceIte, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      rfl
    · have hx : (fun j ↦ (x j).2) ∉ D := fun hx ↦ h fun j ↦ hx j (Set.mem_univ _)
      simp only [h, ↓reduceIte, Set.indicator_of_notMem hx, mul_zero]
  have hw : ((volume : Measure I).prod μ) {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} =
      ENNReal.ofReal (b / (b + d)) := by
    rw [show {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} =
        Set.Iio (⟨b / (b + d), hq0, hq1⟩ : I) ×ˢ Set.univ by
        ext w; simp only [Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]; exact Iff.rfl,
      Measure.prod_prod, measure_univ, mul_one, unitInterval.volume_Iio]
  have h2 : ∫⁻ y, F y ∂((Measure.pi fun _ ↦ (volume : Measure I)).prod
      (Measure.pi fun _ ↦ (volume : Measure I).prod μ)) =
      (∫⁻ a : Fin (n + 1) → I, H (∑ j, -Real.log (a j : ℝ) / (b + d))
        ∂(Measure.pi fun _ ↦ volume)) *
        ∫⁻ w, D.indicator 1 w ∂(Measure.pi fun _ ↦ (volume : Measure I).prod μ) :=
    lintegral_prod_mul (hH.comp hsm).aemeasurable (measurable_one.indicator hD).aemeasurable
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  rw [lintegral_congr hfun, hpi.lintegral_comp hF, h2, lintegral_indicator_one hD, Measure.pi_pi,
    ← lintegral_map hH hsm, map_sum_negLog hbd n]
  simp only [hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-! ### The many-to-one formula -/

/-- The number of new mutations of the founder `(0, [])`. -/
private def kRoot (y : Noise) : ℝ≥0∞ := ((y (0, [])).2.2 : ℝ≥0∞)

private lemma measurable_kRoot : Measurable kRoot :=
  (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp
    (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _)))

/-- `E[K 1{Z₀(u) = j}]`, `K` the new mutations of the founder. -/
private noncomputable def gfun (b d : ℝ) (μ : Measure ℕ) (j : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, (if pop b d y u = j then kRoot y else 0) ∂(noiseLaw μ)

private lemma measurableSet_pop_eq (b d : ℝ) (j : ℕ) :
    MeasurableSet {q : ℝ × Noise | pop b d q.2 q.1 = j} :=
  measurable_pop b d (measurableSet_singleton _)

private lemma measurable_gfun (b d : ℝ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (j : ℕ) :
    Measurable (gfun b d μ j) := by
  unfold gfun
  exact (Measurable.ite (measurableSet_pop_eq b d j) (measurable_kRoot.comp measurable_snd)
    measurable_const).lintegral_prod_right'

/-- Integrating the mutation count of a cell against a function of its other coordinates. -/
private lemma lintegral_cell_mulK (μ : Measure ℕ) [IsProbabilityMeasure μ] {w : ℝ}
    (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2)) {Ψ : CellNoise → ℝ≥0∞}
    (hΨm : Measurable Ψ) (hΨ : ∀ a v k, Ψ (a, v, k) = Ψ (a, v, 0)) :
    ∫⁻ x, ((x.2.2 : ℕ) : ℝ≥0∞) * Ψ x ∂cellLaw μ =
      ENNReal.ofReal (w / 2) * ∫⁻ x, Ψ x ∂cellLaw μ := by
  have hK : Measurable fun x : CellNoise ↦ ((x.2.2 : ℕ) : ℝ≥0∞) :=
    (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp (measurable_snd.comp measurable_snd)
  rw [cellLaw, lintegral_prod (fun x : CellNoise ↦ ((x.2.2 : ℕ) : ℝ≥0∞) * Ψ x)
      (hK.mul hΨm).aemeasurable, lintegral_prod _ hΨm.aemeasurable,
    ← lintegral_const_mul _ (hΨm.lintegral_prod_right')]
  refine lintegral_congr fun a ↦ ?_
  have h1 : Measurable fun vk : I × ℕ ↦ Ψ (a, vk) :=
    hΨm.comp (measurable_const.prodMk measurable_id)
  have h2 : Measurable fun vk : I × ℕ ↦ ((vk.2 : ℕ) : ℝ≥0∞) :=
    (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp measurable_snd
  rw [lintegral_prod (fun vk : I × ℕ ↦ ((vk.2 : ℕ) : ℝ≥0∞) * Ψ (a, vk))
      (h2.mul h1).aemeasurable, lintegral_prod _ h1.aemeasurable,
    ← lintegral_const_mul _ (h1.lintegral_prod_right')]
  refine lintegral_congr fun v ↦ ?_
  simp only [hΨ a v]
  rw [lintegral_mul_const _ (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ≥0∞))), hμ,
    lintegral_const, measure_univ, mul_one]

/-- **The founder's mutations are independent of its clone size**:
`E[K 1{Z₀(u) = j}] = (w / 2) P(Z₀(u) = j)`. -/
private lemma gfun_eq {b d : ℝ} (μ : Measure ℕ) [IsProbabilityMeasure μ] {w : ℝ}
    (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2)) (j : ℕ) (u : ℝ) :
    gfun b d μ j u = ENNReal.ofReal (w / 2) * noiseLaw μ {ω | pop b d ω u = j} := by
  set popR : CellNoise × (Noise × Noise) → ℕ∞ := fun p ↦
    (if 0 ≤ u ∧ u < ell b d p.1 then 1 else 0) + (if (p.1.2.1 : ℝ) < b / (b + d) then
      pop b d p.2.1 (u - ell b d p.1) + pop b d p.2.2 (u - ell b d p.1) else 0)
  have hpop : ∀ y, pop b d y u = popR (rootSplit y) := fun y ↦ pop_root y u
  have hpm : Measurable popR := by
    have hl : Measurable fun p : CellNoise × (Noise × Noise) ↦ ell b d p.1 :=
      (measurable_ell b d).comp measurable_fst
    have hm : ∀ f : CellNoise × (Noise × Noise) → Noise, Measurable f →
        Measurable fun p : CellNoise × (Noise × Noise) ↦ pop b d (f p) (u - ell b d p.1) :=
      fun f hf ↦ (measurable_pop b d).comp ((measurable_const.sub hl).prodMk hf)
    have h1 : Measurable fun p : CellNoise × (Noise × Noise) ↦
        (if 0 ≤ u ∧ u < ell b d p.1 then (1 : ℕ∞) else 0) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (MeasurableSet.const (0 ≤ u)).inter (measurableSet_lt measurable_const hl)
    have h2 : Measurable fun p : CellNoise × (Noise × Noise) ↦
        (if (p.1.2.1 : ℝ) < b / (b + d) then
          pop b d p.2.1 (u - ell b d p.1) + pop b d p.2.2 (u - ell b d p.1) else 0) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_lt (measurable_subtype_coe.comp (measurable_fst.comp
          (measurable_snd.comp measurable_fst))) measurable_const
      · exact (hm (fun p ↦ p.2.1) (measurable_fst.comp measurable_snd)).add
          (hm (fun p ↦ p.2.2) (measurable_snd.comp measurable_snd))
    exact h1.add h2
  have hS : MeasurableSet {p : CellNoise × (Noise × Noise) | popR p = j} :=
    hpm (measurableSet_singleton _)
  set Ψ : CellNoise → ℝ≥0∞ := fun x ↦
    ∫⁻ v, (if popR (x, v) = j then 1 else 0) ∂((noiseLaw μ).prod (noiseLaw μ))
  have hΨm : Measurable Ψ :=
    (Measurable.ite hS measurable_const measurable_const).lintegral_prod_right'
  have hΨ : ∀ a v k, Ψ (a, v, k) = Ψ (a, v, 0) := fun _ _ _ ↦ rfl
  have hK : Measurable fun p : CellNoise × (Noise × Noise) ↦ ((p.1.2.2 : ℕ) : ℝ≥0∞) :=
    (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hA : gfun b d μ j u = ∫⁻ x, ((x.2.2 : ℕ) : ℝ≥0∞) * Ψ x ∂cellLaw μ := by
    set F : CellNoise × (Noise × Noise) → ℝ≥0∞ := fun p ↦
      if popR p = j then ((p.1.2.2 : ℕ) : ℝ≥0∞) else 0
    have hf : Measurable F := Measurable.ite hS hK measurable_const
    have h1 : gfun b d μ j u = ∫⁻ y, F (rootSplit y) ∂noiseLaw μ := by
      unfold gfun
      refine lintegral_congr fun y ↦ ?_
      change (if pop b d y u = j then kRoot y else 0) =
        (if popR (rootSplit y) = j then (((rootSplit y).1.2.2 : ℕ) : ℝ≥0∞) else 0)
      rw [hpop y]
      rfl
    rw [h1, ← lintegral_map hf measurable_rootSplit, map_rootSplit,
      lintegral_prod _ hf.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    simp only [F, Ψ]
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    refine lintegral_congr fun v ↦ ?_
    split_ifs <;> simp
  have hB : noiseLaw μ {ω | pop b d ω u = j} = ∫⁻ x, Ψ x ∂cellLaw μ := by
    have hf : Measurable fun p : CellNoise × (Noise × Noise) ↦
        (if popR p = j then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite hS measurable_const measurable_const
    have hm : MeasurableSet {ω : Noise | pop b d ω u = j} :=
      measurable_pop_at b d u (measurableSet_singleton _)
    rw [← lintegral_indicator_one hm, lintegral_congr fun y ↦ (show
        {ω : Noise | pop b d ω u = j}.indicator 1 y = (if popR (rootSplit y) = j then 1 else 0) by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hpop y]),
      ← lintegral_map hf measurable_rootSplit, map_rootSplit, lintegral_prod _ hf.aemeasurable]
  rw [hA, hB, lintegral_cell_mulK μ hμ hΨm hΨ]

/-- The expected new mutations of the cell `(0, p)`, `p ≠ []`, carried by exactly `j ≥ 1` cells
at time `t`. -/
private lemma lintegral_term {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (t : ℝ) {j : ℕ} (hj : j ≠ 0) {p : List Bool}
    (hp : p ≠ []) :
    ∫⁻ ω, (if p ≠ [] ∧ {c' : Cell | IsAlive 1 b d ω t c' ∧ IsDescendant (0, p) c'}.encard = j
        then (newMutations ω (0, p) : ℝ≥0∞) else 0) ∂noiseLaw μ =
      ENNReal.ofReal (b / (b + d)) ^ p.length *
        ∫⁻ s, gfun b d μ j (t - s) ∂gammaMeasure p.length (b + d) := by
  set Θ : (Fin p.length → CellNoise) × Noise → ℝ≥0∞ := fun z ↦
    if ∀ i, ((z.1 i).2.1 : ℝ) < b / (b + d) then
      (if pop b d z.2 (t - ∑ i, ell b d (z.1 i)) = j then kRoot z.2 else 0) else 0
  have hpt : ∀ ω, (if p ≠ [] ∧
      {c' : Cell | IsAlive 1 b d ω t c' ∧ IsDescendant (0, p) c'}.encard = j
        then (newMutations ω (0, p) : ℝ≥0∞) else 0) = Θ (ancVec p ω, shift p ω) := by
    intro ω
    rw [encard_clone]
    by_cases hB : IsBorn 1 b d ω 0 p
    · have hB' := (isBorn_iff_ancVec ω p).1 hB
      simp only [Θ, hB, hB', hp, ↓reduceIte, ne_eq, not_false_eq_true, true_and,
        birthTime_eq_ancVec, implies_true]
      rfl
    · have hB' : ¬ ∀ i, ((ancVec p ω i).2.1 : ℝ) < b / (b + d) := fun h ↦
        hB ((isBorn_iff_ancVec ω p).2 h)
      have hj' : ¬ ((0 : ℕ∞) = j) := by exact_mod_cast hj.symm
      simp only [Θ, hB, hB', ↓reduceIte, hj', and_false]
  have hsum : Measurable fun z : (Fin p.length → CellNoise) × Noise ↦ ∑ i, ell b d (z.1 i) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_ell b d).comp
      ((measurable_pi_apply i).comp measurable_fst)
  have hΘm : Measurable Θ := by
    refine Measurable.ite ?_ (Measurable.ite ?_ (measurable_kRoot.comp measurable_snd)
      measurable_const) measurable_const
    · have : {z : (Fin p.length → CellNoise) × Noise | ∀ i, ((z.1 i).2.1 : ℝ) < b / (b + d)} =
          ⋂ i, {z | ((z.1 i).2.1 : ℝ) < b / (b + d)} := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_subtype_coe.comp
        (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))))
        measurable_const
    · exact (measurable_pop b d).comp ((measurable_const.sub hsum).prodMk measurable_snd)
        (measurableSet_singleton _)
  have hlen : 0 < p.length := List.length_pos_iff.2 hp
  rw [lintegral_congr hpt, ← lintegral_map hΘm ((measurable_ancVec p).prodMk (measurable_shift p)),
    map_ancVec_shift, lintegral_prod _ hΘm.aemeasurable,
    ← lintegral_pi_cell (H := fun s ↦ gfun b d μ j (t - s)) hb hd hbd μ hlen
      ((measurable_gfun b d μ j).comp (measurable_const.sub measurable_id))]
  refine lintegral_congr fun x ↦ ?_
  simp only [Θ]
  split_ifs
  · rfl
  · simp

/-- Counting the daughter-choice lists by length. -/
private lemma tsum_length (v : ℕ → ℝ≥0∞) :
    ∑' p : List Bool, v p.length = ∑' k, 2 ^ k * v k := by
  rw [← (Equiv.sigmaFiberEquiv List.length).tsum_eq, tsum_sigma']
  congr 1
  funext k
  have h : ∀ q : {p : List Bool // p.length = k},
      v ((Equiv.sigmaFiberEquiv List.length) ⟨k, q⟩).length = v k := fun q ↦ by
    simp [Equiv.sigmaFiberEquiv, q.2]
  simp_rw [h]
  change ∑' _q : List.Vector Bool k, v k = 2 ^ k * v k
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_vector, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  rfl

/-- The density of the birth times of all non-founder cells: `∑_k (2 q)^k Γ(k, b + d)` has
density `2 b e^{(b - d) s}` on `s ≥ 0`. -/
private lemma tsum_gammaPDF {b d : ℝ} (hb : 0 ≤ b) (hbd : 0 < b + d) (s : ℝ) :
    ∑' n : ℕ, 2 ^ (n + 1) * ENNReal.ofReal (b / (b + d)) ^ (n + 1) *
        gammaPDF ((n + 1 : ℕ) : ℝ) (b + d) s =
      (Set.Ici 0).indicator (fun s ↦ ENNReal.ofReal (2 * b * Real.exp ((b - d) * s))) s := by
  by_cases hs : 0 ≤ s
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hs)]
    have hterm : ∀ n : ℕ, 2 ^ (n + 1) * ENNReal.ofReal (b / (b + d)) ^ (n + 1) *
        gammaPDF ((n + 1 : ℕ) : ℝ) (b + d) s = ENNReal.ofReal (2 * b * Real.exp ((b - d) * s) *
          (Real.exp (-(2 * b * s)) * (2 * b * s) ^ n / n.factorial)) := by
      intro n
      rw [gammaPDF_of_nonneg hs, ← ENNReal.ofReal_pow (div_nonneg hb hbd.le),
        show (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal (2 ^ (n + 1)) by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hG : Real.Gamma ((n + 1 : ℕ) : ℝ) = n.factorial := by
        rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
      have hpow : s ^ (((n + 1 : ℕ) : ℝ) - 1) = s ^ n := by
        rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
      have hpow2 : (b + d) ^ ((n + 1 : ℕ) : ℝ) = (b + d) ^ (n + 1) := Real.rpow_natCast _ _
      rw [hG, hpow, hpow2]
      have hexp : Real.exp ((b - d) * s) * Real.exp (-(2 * b * s)) = Real.exp (-((b + d) * s)) := by
        rw [← Real.exp_add]; ring_nf
      have hbd' : b + d ≠ 0 := hbd.ne'
      have hq : (b / (b + d)) ^ (n + 1) * (b + d) ^ (n + 1) = b ^ (n + 1) := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hbd')]
      rw [← hexp]
      linear_combination (2 ^ (n + 1) * s ^ n * Real.exp ((b - d) * s) *
        Real.exp (-(2 * b * s)) / n.factorial) * hq
    have h0 : 0 ≤ 2 * b * s := mul_nonneg (mul_nonneg zero_le_two hb) hs
    have hP0 : HasSum (fun n : ℕ ↦ Real.exp (-(2 * b * s)) * (2 * b * s) ^ n / n.factorial) 1 :=
      hasSum_one_poissonMeasure ⟨2 * b * s, h0⟩
    have hP := hP0.mul_left (2 * b * Real.exp ((b - d) * s))
    rw [mul_one] at hP
    have hnn : ∀ n : ℕ, 0 ≤ 2 * b * Real.exp ((b - d) * s) *
        (Real.exp (-(2 * b * s)) * (2 * b * s) ^ n / n.factorial) := fun n ↦
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hb) (Real.exp_pos _).le)
        (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg h0 n)) (Nat.cast_nonneg _))
    rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg hnn hP.summable, hP.tsum_eq]
  · rw [Set.indicator_of_notMem (fun h ↦ hs (Set.mem_Ici.1 h))]
    simp [gammaPDF_of_neg (not_le.1 hs)]

/-- **The many-to-one formula** for the site frequency spectrum. -/
private lemma tsum_lintegral_terms {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (t : ℝ) {j : ℕ} (hj : j ≠ 0) :
    ∑' c : Cell, ∫⁻ ω, (if c.2 ≠ [] ∧
        {c' : Cell | IsAlive 1 b d ω t c' ∧ IsDescendant c c'}.encard = j
          then (newMutations ω c : ℝ≥0∞) else 0) ∂noiseLaw μ =
      ∫⁻ s, (Set.Ici 0).indicator (fun s ↦ ENNReal.ofReal (2 * b * Real.exp ((b - d) * s))) s *
        gfun b d μ j (t - s) := by
  have hj' : ¬ ((0 : ℕ∞) = j) := by exact_mod_cast hj.symm
  have hzero : ∀ i : ℕ, i ≠ 0 → ∀ p : List Bool, ∫⁻ ω, (if (i, p).2 ≠ [] ∧
      {c' : Cell | IsAlive 1 b d ω t c' ∧ IsDescendant (i, p) c'}.encard = j
        then (newMutations ω (i, p) : ℝ≥0∞) else 0) ∂noiseLaw μ = 0 := by
    intro i hi p
    refine (lintegral_congr fun ω ↦ ?_).trans lintegral_zero
    have hB : ¬ IsBorn 1 b d ω i p := fun h ↦ hi (Nat.lt_one_iff.1 (isBorn_lt_one h))
    rw [encard_clone]
    simp only [hB, ↓reduceIte, hj', and_false]
  set v : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then 0 else
    ENNReal.ofReal (b / (b + d)) ^ k * ∫⁻ s, gfun b d μ j (t - s) ∂gammaMeasure k (b + d)
  have hterm : ∀ p : List Bool, ∫⁻ ω, (if (0, p).2 ≠ [] ∧
      {c' : Cell | IsAlive 1 b d ω t c' ∧ IsDescendant (0, p) c'}.encard = j
        then (newMutations ω (0, p) : ℝ≥0∞) else 0) ∂noiseLaw μ = v p.length := by
    intro p
    by_cases hp : p = []
    · subst hp
      simp [v]
    · rw [lintegral_term hb hd hbd μ t hj hp]
      simp only [v, List.length_eq_zero_iff, hp, ↓reduceIte]
  have hgm : Measurable fun s ↦ gfun b d μ j (t - s) :=
    (measurable_gfun b d μ j).comp (measurable_const.sub measurable_id)
  have hpdf : ∀ k : ℕ, Measurable (gammaPDF (k : ℝ) (b + d)) := fun k ↦
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hL : ∀ n : ℕ, ∫⁻ s, gfun b d μ j (t - s) ∂gammaMeasure ((n + 1 : ℕ) : ℝ) (b + d) =
      ∫⁻ s, gammaPDF ((n + 1 : ℕ) : ℝ) (b + d) s * gfun b d μ j (t - s) := fun n ↦ by
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (hpdf _) hgm]
    rfl
  rw [tsum_prod', tsum_eq_single 0 (fun i hi ↦ by
      rw [tsum_congr (hzero i hi)]; exact tsum_zero),
    tsum_congr hterm, tsum_length, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [v, ↓reduceIte, mul_zero, zero_add, Nat.add_one_ne_zero]
  calc ∑' n : ℕ, 2 ^ (n + 1) * (ENNReal.ofReal (b / (b + d)) ^ (n + 1) *
        ∫⁻ s, gfun b d μ j (t - s) ∂gammaMeasure ((n + 1 : ℕ) : ℝ) (b + d))
      = ∑' n : ℕ, ∫⁻ s, 2 ^ (n + 1) * ENNReal.ofReal (b / (b + d)) ^ (n + 1) *
          gammaPDF ((n + 1 : ℕ) : ℝ) (b + d) s * gfun b d μ j (t - s) := by
        congr 1
        funext n
        rw [hL, ← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
        congr 1
        funext s
        ring
    _ = ∫⁻ s, ∑' n : ℕ, 2 ^ (n + 1) * ENNReal.ofReal (b / (b + d)) ^ (n + 1) *
          gammaPDF ((n + 1 : ℕ) : ℝ) (b + d) s * gfun b d μ j (t - s) :=
        (lintegral_tsum fun n ↦ ((measurable_const.mul (hpdf _)).mul hgm).aemeasurable).symm
    _ = _ := by
        congr 1
        funext s
        rw [ENNReal.tsum_mul_right, tsum_gammaPDF hb hbd]

/-! ### The change of variables `y = β(u)` -/

/-- Kendall's ratio `β(u) = b (e^{(b-d)u} - 1) / (b e^{(b-d)u} - d)` for `b ≠ d`. -/
private noncomputable def betaF (b d u : ℝ) : ℝ :=
  b * (Real.exp ((b - d) * u) - 1) / (b * Real.exp ((b - d) * u) - d)

private lemma den_pos {b d u : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hu : 0 ≤ u) :
    0 < b * Real.exp ((b - d) * u) - d := by
  have hE : 1 ≤ Real.exp ((b - d) * u) := Real.one_le_exp (mul_nonneg (by linarith) hu)
  nlinarith

private lemma betaF_mem {b d u : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hu : 0 ≤ u) :
    0 ≤ betaF b d u ∧ betaF b d u < 1 := by
  have hD := den_pos hd hdb hu
  have hE : 1 ≤ Real.exp ((b - d) * u) := Real.one_le_exp (mul_nonneg (by linarith) hu)
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) hD.le, ?_⟩
  rw [betaF, div_lt_one hD]
  linarith

private lemma hasDerivAt_betaF {b d u : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hu : 0 ≤ u) :
    HasDerivAt (betaF b d)
      (b * (b - d) ^ 2 * Real.exp ((b - d) * u) / (b * Real.exp ((b - d) * u) - d) ^ 2) u := by
  have hD := den_pos hd hdb hu
  have hE : HasDerivAt (fun u ↦ Real.exp ((b - d) * u)) (Real.exp ((b - d) * u) * (b - d)) u := by
    have := ((hasDerivAt_id u).const_mul (b - d)).exp
    simpa using this
  refine (((hE.sub_const 1).const_mul b).div ((hE.const_mul b).sub_const d) hD.ne').congr_deriv ?_
  generalize Real.exp ((b - d) * u) = E at hD ⊢
  have hD' : b * E - d ≠ 0 := hD.ne'
  field_simp
  ring

private lemma prob_succ_eq {b d u : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hu : 0 ≤ u) (n : ℕ) :
    LinearBirthDeath.prob b d u (n + 1) =
      (b - d) * Real.exp ((b - d) * u) / (b * Real.exp ((b - d) * u) - d) *
        ((b - d) / (b * Real.exp ((b - d) * u) - d)) * betaF b d u ^ n := by
  have hne : b ≠ d := hdb.ne'
  have hβ : LinearBirthDeath.geomRatio b d u = betaF b d u := by
    simp [LinearBirthDeath.geomRatio, hne, betaF]
  simp only [LinearBirthDeath.prob]
  rw [LinearBirthDeath.one_sub_extinctionProb_of_ne (by linarith) hu hne,
    LinearBirthDeath.one_sub_geomRatio_of_ne (by linarith) hu hne, hβ]

private lemma continuousOn_prob_succ {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) (n : ℕ) :
    ContinuousOn (fun u ↦ LinearBirthDeath.prob b d u (n + 1)) (Set.Ici 0) := by
  have hc : ContinuousOn (fun u ↦ (b - d) * Real.exp ((b - d) * u) /
      (b * Real.exp ((b - d) * u) - d) * ((b - d) / (b * Real.exp ((b - d) * u) - d)) *
        betaF b d u ^ n) (Set.Ici 0) := by
    have hden : ∀ u ∈ Set.Ici (0 : ℝ), b * Real.exp ((b - d) * u) - d ≠ 0 := fun u hu ↦
      (den_pos hd hdb hu).ne'
    unfold betaF
    refine ((ContinuousOn.div (by fun_prop) (by fun_prop) hden).mul
      (ContinuousOn.div (by fun_prop) (by fun_prop) hden)).mul
      ((ContinuousOn.div (by fun_prop) (by fun_prop) hden).pow n)
  exact hc.congr fun u hu ↦ prob_succ_eq hd hdb hu n

/-- **The change of variables `y = β(t - s)`.** -/
private lemma integral_prob_eq {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) :
    ∫ s in (0 : ℝ)..t, 2 * b * Real.exp ((b - d) * s) * LinearBirthDeath.prob b d (t - s) (n + 1) =
      2 * Real.exp ((b - d) * t) *
        ∫ y in (0 : ℝ)..betaF b d t, (1 - y) * y ^ n / (1 - d / b * y) := by
  have hb : 0 < b := by linarith
  set F := Real.exp ((b - d) * t)
  set f : ℝ → ℝ := fun u ↦
    LinearBirthDeath.prob b d u (n + 1) * (2 * b * Real.exp ((b - d) * (t - u)))
  set g : ℝ → ℝ := fun y ↦ 2 * F * ((1 - y) * y ^ n / (1 - d / b * y))
  set β' : ℝ → ℝ := fun u ↦
    b * (b - d) ^ 2 * Real.exp ((b - d) * u) / (b * Real.exp ((b - d) * u) - d) ^ 2
  have h1 : ∫ s in (0 : ℝ)..t, 2 * b * Real.exp ((b - d) * s) *
      LinearBirthDeath.prob b d (t - s) (n + 1) = ∫ u in (0 : ℝ)..t, f u := by
    have := intervalIntegral.integral_comp_sub_left f t (a := 0) (b := t)
    rw [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [f, sub_sub_cancel]
    ring
  have hmem : ∀ u ∈ Set.uIcc 0 t, 0 ≤ u := fun u hu ↦ by
    rw [Set.uIcc_of_le ht] at hu; exact hu.1
  have h2 : ∀ u ∈ Set.uIcc 0 t, f u = (g ∘ betaF b d) u * β' u := by
    intro u hu
    have hu0 := hmem u hu
    have hD := (den_pos hd hdb hu0).ne'
    have hbd : b - d ≠ 0 := by linarith
    have h1b : 1 - betaF b d u = (b - d) / (b * Real.exp ((b - d) * u) - d) := by
      rw [betaF, one_sub_div hD]; congr 1; ring
    have hpb : 1 - d / b * betaF b d u =
        (b - d) * Real.exp ((b - d) * u) / (b * Real.exp ((b - d) * u) - d) := by
      have hb0 : b ≠ 0 := hb.ne'
      have h3 : d / b * betaF b d u = d * (Real.exp ((b - d) * u) - 1) /
          (b * Real.exp ((b - d) * u) - d) := by
        rw [betaF, div_mul_div_comm, mul_left_comm d b, mul_div_mul_left _ _ hb0]
      rw [h3, one_sub_div hD]
      congr 1
      ring
    have hexp : Real.exp ((b - d) * (t - u)) = F / Real.exp ((b - d) * u) := by
      rw [← Real.exp_sub]; ring_nf
    simp only [f, g, β', Function.comp_apply]
    rw [prob_succ_eq hd hdb hu0, h1b, hpb, hexp]
    have hE : Real.exp ((b - d) * u) ≠ 0 := (Real.exp_pos _).ne'
    generalize betaF b d u ^ n = Y
    generalize Real.exp ((b - d) * u) = E at hD hE ⊢
    generalize b * E - d = D at hD ⊢
    field_simp
  have hderiv : ∀ u ∈ Set.uIcc 0 t, HasDerivAt (betaF b d) (β' u) u := fun u hu ↦
    hasDerivAt_betaF hd hdb (hmem u hu)
  have hcont : ContinuousOn β' (Set.uIcc 0 t) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦
      pow_ne_zero 2 (den_pos hd hdb (hmem u hu)).ne'
  have hgcont : ContinuousOn g (betaF b d '' Set.uIcc 0 t) := by
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    rintro _ ⟨u, hu, rfl⟩
    have hm := betaF_mem hd hdb (hmem u hu)
    have hp1 : d / b < 1 := (div_lt_one hb).2 hdb
    have hp0 : 0 ≤ d / b := div_nonneg hd hb.le
    have : d / b * betaF b d u < 1 := by
      calc d / b * betaF b d u ≤ d / b * 1 := mul_le_mul_of_nonneg_left hm.2.le hp0
        _ < 1 := by linarith
    linarith
  have hβ0 : betaF b d 0 = 0 := by simp [betaF]
  rw [h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_comp_mul_deriv' hderiv hcont hgcont, hβ0,
    intervalIntegral.integral_const_mul]

private lemma fixedTime_nonneg (P : BirthDeathParams) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ P.fixedTime N := by
  have hq := P.survivalProb_mem_Ioc
  have hp := P.extinctionProb_mem_Ico
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : 1 ≤ P.survivalProb * N + P.extinctionProb := by
    have : P.survivalProb ≤ P.survivalProb * N := le_mul_of_one_le_right hq.1.le hN'
    unfold BirthDeathParams.survivalProb at *
    linarith
  exact div_nonneg (Real.log_nonneg this) P.netGrowthRate_pos.le

/-- At the fixed time `t_N`, `e^{λ₀ t_N} = q₀ N + p₀`. -/
private lemma exp_fixedTime (P : BirthDeathParams) {N : ℕ} (hN : 1 ≤ N) :
    Real.exp ((P.divisionRate - P.deathRate) * P.fixedTime N) =
      P.survivalProb * N + P.extinctionProb := by
  have h := P.fixedTime_spec hN
  rw [div_eq_iff P.survivalProb_mem_Ioc.1.ne'] at h
  have hng : P.netGrowthRate = P.divisionRate - P.deathRate := rfl
  rw [hng] at h
  linarith

/-- At the fixed time `t_N`, `b e^{λ₀ t_N} - d = λ₀ N`. -/
private lemma den_fixedTime (P : BirthDeathParams) {N : ℕ} (hN : 1 ≤ N) :
    P.divisionRate * Real.exp ((P.divisionRate - P.deathRate) * P.fixedTime N) - P.deathRate =
      (P.divisionRate - P.deathRate) * N := by
  have hb := P.divisionRate_pos
  rw [exp_fixedTime P hN]
  unfold BirthDeathParams.survivalProb BirthDeathParams.extinctionProb
  field_simp
  ring

/-- At the fixed time `t_N`, `β(t_N) = 1 - 1/N`. -/
private lemma betaF_fixedTime (P : BirthDeathParams) {N : ℕ} (hN : 1 ≤ N) :
    betaF P.divisionRate P.deathRate (P.fixedTime N) = 1 - 1 / (N : ℝ) := by
  have hb := P.divisionRate_pos
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hbd : P.divisionRate - P.deathRate ≠ 0 := by linarith [P.deathRate_lt_divisionRate]
  have hnum : P.divisionRate * (Real.exp ((P.divisionRate - P.deathRate) * P.fixedTime N) - 1) =
      (P.divisionRate - P.deathRate) * (N - 1) := by
    rw [exp_fixedTime P hN]
    unfold BirthDeathParams.survivalProb BirthDeathParams.extinctionProb
    field_simp
    ring
  rw [betaF, den_fixedTime P hN, hnum]
  field_simp

/-- At the fixed time `t_N`, `1 - p₀(t_N) = (q₀ N + p₀) / N`. -/
private lemma one_sub_prob_zero_fixedTime (P : BirthDeathParams) {N : ℕ} (hN : 1 ≤ N) :
    1 - LinearBirthDeath.prob P.divisionRate P.deathRate (P.fixedTime N) 0 =
      (P.survivalProb * N + P.extinctionProb) / N := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hbd : P.divisionRate - P.deathRate ≠ 0 := by linarith [P.deathRate_lt_divisionRate]
  change 1 - LinearBirthDeath.extinctionProb _ _ _ = _
  rw [LinearBirthDeath.one_sub_extinctionProb_of_ne P.divisionRate_pos.le (fixedTime_nonneg P hN)
    P.deathRate_lt_divisionRate.ne', den_fixedTime P hN, exp_fixedTime P hN]
  field_simp

/-- **The expected fixed-time spectrum of the whole tumour** (Gunnarsson–Leder–Foo,
Proposition 2(1), eq. (20)). Let `P` be birth–death parameters (`0 ≤ d₀ < r₀`, `p₀ = d₀ / r₀`,
`q₀ = 1 - p₀`), let `μ` be a probability law on `ℕ` for the number of new mutations of each daughter
cell, with mean `∫ n dμ = w / 2`, and let `t_N = log (q₀ N + p₀) / λ₀`. For all `N, j ≥ 1`, the
expected number of mutations carried by exactly `j` cells at time `t_N`, conditioned on
`Z₀(t_N) > 0` (the event `Survives 1 r₀ d₀ t_N`, `zero_lt_population_iff`), is
`E[S_j(t_N) | Z₀(t_N) > 0] = w N ∫₀^{1-1/N} (1 - y) y^{j-1} / (1 - p₀ y) dy`. As `N → ∞` the right
side is asymptotic to `w N ∑_{k ≥ 0} p₀^k / ((j+k) (j+k+1))` (`isEquivalent_totalSpectrum`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(1), eqs. (20)
and (21), and Appendix B. -/
public theorem lintegral_siteFrequencySpectrum_fixedTime
    (P : BirthDeathParams) (μ : Measure ℕ) [IsProbabilityMeasure μ] (w : ℝ)
    (hμ : ∫⁻ n, (n : ℝ≥0∞) ∂μ = ENNReal.ofReal (w / 2)) {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) :
    ∫⁻ ω, P.siteFrequencySpectrum ω (P.fixedTime N) j
        ∂(noiseLaw μ)[|Survives 1 P.divisionRate P.deathRate (P.fixedTime N)] =
      ENNReal.ofReal (w * N * totalSpectrumIntegral P.extinctionProb N j) := by
  have hd := P.deathRate_nonneg
  have hdb := P.deathRate_lt_divisionRate
  have hb : 0 ≤ P.divisionRate := P.divisionRate_pos.le
  have hbd : 0 < P.divisionRate + P.deathRate := by linarith
  have ht := fixedTime_nonneg P hN
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hj0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  set b := P.divisionRate with hbdef
  set d := P.deathRate with hddef
  set t := P.fixedTime N with htdef
  -- the survival event
  have hm0 : MeasurableSet {ω : Noise | pop b d ω t = 0} :=
    measurable_pop_at b d t (measurableSet_singleton 0)
  have hSeq : Survives 1 b d t = {ω | pop b d ω t = 0}ᶜ := by
    ext ω
    exact (P.zero_lt_population_iff ω t).symm.trans pos_iff_ne_zero
  have hνS : noiseLaw μ (Survives 1 b d t) =
      ENNReal.ofReal ((P.survivalProb * N + P.extinctionProb) / N) := by
    have h0 := noiseLaw_pop_eq hd hdb μ ht 0
    rw [Nat.cast_zero] at h0
    rw [hSeq, prob_compl_eq_one_sub hm0, h0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (LinearBirthDeath.prob_nonneg hb hd ht 0),
      one_sub_prob_zero_fixedTime P hN]
  -- the spectrum vanishes off the survival event
  have hne : ¬ ((0 : ℕ∞) = ((n + 1 : ℕ) : ℕ∞)) := by exact_mod_cast hj0.symm
  have hsupp : Function.support (fun ω ↦ P.siteFrequencySpectrum ω t (n + 1)) ⊆
      Survives 1 b d t := by
    intro ω hω
    by_contra hS
    apply hω
    refine tsum_eq_zero_iff.2 fun c ↦ ?_
    have h0 : P.cloneSize ω t c = 0 := by
      rw [BirthDeathParams.cloneSize, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
      exact fun c' hc' ↦ hS ⟨c', hc'.1⟩
    simp only [h0, hne, and_false, ↓reduceIte]
  have hterm : ∀ c : Cell, Measurable fun ω ↦ (if c.2 ≠ [] ∧
      {c' : Cell | IsAlive 1 b d ω t c' ∧ IsDescendant c c'}.encard = ((n + 1 : ℕ) : ℕ∞)
        then (newMutations ω c : ℝ≥0∞) else 0) := by
    intro c
    have hcm : Measurable fun ω : Noise ↦
        {c' : Cell | IsAlive 1 b d ω t c' ∧ IsDescendant c c'}.encard :=
      measurable_encard.comp (measurable_set_iff.2 fun c' ↦ measurableSet_setOfPred.1
        (((measurableSet_isAlive_prod b d c').preimage
          (measurable_const.prodMk measurable_id)).inter (MeasurableSet.const _)))
    exact Measurable.ite ((MeasurableSet.const _).inter (hcm (measurableSet_singleton _)))
      ((measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply c)))) measurable_const
  rw [ProbabilityTheory.cond, lintegral_smul_measure, setLIntegral_eq_of_support_subset hsupp,
    smul_eq_mul]
  have hsfs : ∀ ω, P.siteFrequencySpectrum ω t (n + 1) = ∑' c : Cell, (if c.2 ≠ [] ∧
      {c' : Cell | IsAlive 1 b d ω t c' ∧ IsDescendant c c'}.encard = ((n + 1 : ℕ) : ℕ∞)
        then (newMutations ω c : ℝ≥0∞) else 0) := fun _ ↦ rfl
  rw [lintegral_congr hsfs, lintegral_tsum fun c ↦ (hterm c).aemeasurable,
    tsum_lintegral_terms hb hd hbd μ t hj0]
  -- the integral over the birth times
  have hpos : ∀ s, 0 ≤ 2 * b * Real.exp ((b - d) * s) := fun s ↦
    mul_nonneg (mul_nonneg zero_le_two hb) (Real.exp_pos _).le
  have hD : ∀ s, (Set.Ici 0).indicator (fun s ↦ ENNReal.ofReal (2 * b * Real.exp ((b - d) * s)))
      s * gfun b d μ (n + 1) (t - s) = ENNReal.ofReal (w / 2) * (Set.Icc 0 t).indicator
        (fun s ↦ ENNReal.ofReal (2 * b * Real.exp ((b - d) * s) *
          LinearBirthDeath.prob b d (t - s) (n + 1))) s := by
    intro s
    rw [gfun_eq μ hμ (n + 1) (t - s)]
    by_cases hs0 : 0 ≤ s
    · by_cases hst : s ≤ t
      · rw [Set.indicator_of_mem (Set.mem_Ici.2 hs0),
          Set.indicator_of_mem (Set.mem_Icc.2 ⟨hs0, hst⟩),
          noiseLaw_pop_eq hd hdb μ (by linarith) (n + 1), ENNReal.ofReal_mul (hpos s)]
        ring
      · rw [noiseLaw_pop_eq_of_neg hbd μ (by linarith) hj0,
          Set.indicator_of_notMem (fun h : s ∈ Set.Icc 0 t ↦ hst h.2)]
        simp
    · rw [Set.indicator_of_notMem (fun h : s ∈ Set.Ici 0 ↦ hs0 h),
        Set.indicator_of_notMem (fun h : s ∈ Set.Icc 0 t ↦ hs0 h.1)]
      simp
  have hcont : ContinuousOn (fun s ↦ 2 * b * Real.exp ((b - d) * s) *
      LinearBirthDeath.prob b d (t - s) (n + 1)) (Set.Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul ((continuousOn_prob_succ hd hdb n).comp
      (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
        simp only [Set.mem_Ici, sub_nonneg]; exact hs.2)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 t)] fun s ↦ 2 * b * Real.exp ((b - d) * s) *
      LinearBirthDeath.prob b d (t - s) (n + 1) :=
    (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun s hs ↦
      mul_nonneg (hpos s) (LinearBirthDeath.prob_nonneg hb hd (by linarith [hs.2]) _))
  rw [lintegral_congr hD, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hnn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    integral_prob_eq hd hdb ht n, hνS, betaF_fixedTime P hN, exp_fixedTime P hN]
  -- the final arithmetic
  have hTSI : totalSpectrumIntegral P.extinctionProb N (n + 1) =
      ∫ y in (0 : ℝ)..(1 - 1 / (N : ℝ)), (1 - y) * y ^ n / (1 - d / b * y) := by
    simp only [totalSpectrumIntegral, Nat.add_sub_cancel]
    rfl
  rw [hTSI]
  set Iy := ∫ y in (0 : ℝ)..(1 - 1 / (N : ℝ)), (1 - y) * y ^ n / (1 - d / b * y)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hI : 0 ≤ Iy := by
    refine intervalIntegral.integral_nonneg (by
      have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hN1
      linarith) fun y hy ↦ ?_
    have hy1 : y < 1 := by
      have : 0 < 1 / (N : ℝ) := by positivity
      linarith [hy.2]
    have hp1 : d / b < 1 := (div_lt_one P.divisionRate_pos).2 hdb
    have hp0 : 0 ≤ d / b := div_nonneg hd hb
    have : d / b * y < 1 := by
      calc d / b * y ≤ d / b * 1 := mul_le_mul_of_nonneg_left hy1.le hp0
        _ < 1 := by linarith
    exact div_nonneg (mul_nonneg (by linarith) (pow_nonneg hy.1 n)) (by linarith)
  have hN0 : (0 : ℝ) < N := by linarith
  have hC : 0 < P.survivalProb * N + P.extinctionProb := by
    have hq := P.survivalProb_mem_Ioc.1
    have hp := P.extinctionProb_mem_Ico.1
    have := mul_pos hq hN0
    linarith
  have hA : 0 < (P.survivalProb * N + P.extinctionProb) / N := div_pos hC hN0
  rw [← ENNReal.ofReal_inv_of_pos hA, mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 hA.le),
    ← ENNReal.ofReal_mul' (mul_nonneg (inv_nonneg.2 hA.le) (by positivity))]
  congr 1
  field_simp

end WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted
