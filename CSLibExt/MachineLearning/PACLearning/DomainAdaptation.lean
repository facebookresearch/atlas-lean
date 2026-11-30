/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.Occam

/-!
# Domain adaptation: the deterministic population bound

This file states the deterministic population part of the Ben-David domain
adaptation bound for a binary hypothesis class: for every class member,
for arbitrary binary classifiers, the target error is at most the source
error plus one half of the `HΔH`-divergence of the input marginals plus
the ideal joint error (`target_error_bound`). At equal joint measures the
divergence term is zero and the joint optimal error is twice `optimalError`,
so the right side of `target_error_bound` reduces to the error itself plus
twice `optimalError`, and to the error itself when that optimum is zero, by
`hDeltaHDivergence_self`, `jointOptimalError_self` and `target_error_bound`
together.

Source and target domains are joint measures on inputs paired with `Bool`
labels, with CSLib `error` as the headline 0-1 error. The Ben-David et al.
(2010) case is probability laws: a joint law covers the paper's fractional
labelling through its conditional label probability, and a deterministic
labelling is the graph pushforward case, bridged by `trueError_eq_error_map`.
The `ℝ≥0∞` statements below are stated for arbitrary measures. Disagreement
of two classifiers on an input measure is Atlas `trueError` with the second
classifier as the target.

The empirical divergence, sampling term, and VC term of Theorem 2 of
Ben-David et al. (2010) are out of scope; only the population chain is
stated here.

Boundary behavior: the empty class gives divergence `0` and joint optimal
error `⊤`, and the main bound is vacuous over class members; equal input
measures give divergence `0` for every class; labels are binary only; the
factor `2` in the divergence and the `1 / 2` in the bound must not cancel by
a different convention; arbitrary binary classifiers are allowed in the
total definitions, in the lemma form, in the reverse triangle step, and in
the main bound, with no measurability hypothesis; arbitrary measures are
allowed in the `ℝ≥0∞` statements, with probability hypotheses only where
a real value or the numeric bound `2` is stated.

## References

* Shai Ben-David, John Blitzer, Koby Crammer, Alex Kulesza, Fernando Pereira
  and Jennifer Wortman Vaughan, *A theory of learning from different domains*,
  Machine Learning 79 (2010), 151-175.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PACLearning.DomainAdaptation

open MeasureTheory Set
open scoped ENNReal

/-! ### Divergence and joint error -/

/-- The *H-divergence* of two input measures (Ben-David et al. (2010)):
twice the supremum over class members of the absolute difference of the two
input measures of the positive set `{x | h x = true}`. The absolute
difference in `ℝ≥0∞` is the supremum of the two truncated differences, so
two top masses give gap `0` by that convention. The factor `2` is kept; it
pairs with the `1 / 2` in the bound. The empty class gives `0`, and equal
measures give `0` for every class. -/
noncomputable def hDivergence {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (μ₁ μ₂ : Measure X) : ℝ≥0∞ :=
  2 * ⨆ h ∈ H, ((μ₁ {x | h x = true} - μ₂ {x | h x = true}) ⊔
    (μ₂ {x | h x = true} - μ₁ {x | h x = true}))

/-- The *symmetric difference class* (Ben-David et al. (2010), Definition 3):
the pairwise pointwise exclusive-or of two class members. Total over all
classifiers; nonmeasurable members are allowed. -/
def symmDiffClass {X : Type*} (H : ConceptClass X Bool) : ConceptClass X Bool :=
  {g | ∃ h₁ ∈ H, ∃ h₂ ∈ H, g = fun x => xor (h₁ x) (h₂ x)}

/-- The *HΔH-divergence*: `hDivergence` of `symmDiffClass`. This is the
divergence appearing in the Ben-David et al. (2010) lemma and in the main
bound. -/
noncomputable def hDeltaHDivergence {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (μ₁ μ₂ : Measure X) : ℝ≥0∞ :=
  hDivergence (symmDiffClass H) μ₁ μ₂

/-- The *ideal joint error* (Ben-David et al. (2010)): the infimum over the
class of source `error` plus target `error`. The attained minimizer form is
a corollary (`jointOptimalError_eq_at_minimizer`), not the definition. The
empty class gives `⊤`. -/
noncomputable def jointOptimalError {X : Type*} [MeasurableSpace X]
    (S T : Measure (X × Bool)) (H : ConceptClass X Bool) : ℝ≥0∞ :=
  ⨅ h ∈ H, (error S h + error T h)

/-! ### Basic properties of the divergence -/

/-- Unfolding of `hDeltaHDivergence` as twice the pairwise supremum of marginal
`trueError` gaps (first line of the paper's lemma proof): the positive set
of `xor h₁ h₂` is the disagreement set of `h₁` and `h₂`. -/
theorem hDeltaHDivergence_eq_pairwise {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (μ₁ μ₂ : Measure X) :
    hDeltaHDivergence H μ₁ μ₂ = 2 * ⨆ h₁ ∈ H, ⨆ h₂ ∈ H,
      ((trueError μ₁ h₂ h₁ - trueError μ₂ h₂ h₁) ⊔
        (trueError μ₂ h₂ h₁ - trueError μ₁ h₂ h₁)) := by
  have hxor : ∀ a b : Bool, (xor a b = true) ↔ (a ≠ b) := by decide
  have hset : ∀ h₁ h₂ : X → Bool,
      {x | xor (h₁ x) (h₂ x) = true} = {x | h₁ x ≠ h₂ x} := by
    intro h₁ h₂
    ext x
    exact hxor _ _
  have hF : ∀ h₁ h₂ : X → Bool,
      ((μ₁ {x | xor (h₁ x) (h₂ x) = true} -
          μ₂ {x | xor (h₁ x) (h₂ x) = true}) ⊔
        (μ₂ {x | xor (h₁ x) (h₂ x) = true} -
          μ₁ {x | xor (h₁ x) (h₂ x) = true}))
        = ((trueError μ₁ h₂ h₁ - trueError μ₂ h₂ h₁) ⊔
          (trueError μ₂ h₂ h₁ - trueError μ₁ h₂ h₁)) := by
    intro h₁ h₂
    simp only [trueError, hset]
  unfold hDeltaHDivergence hDivergence symmDiffClass
  congr 1
  apply le_antisymm
  · refine iSup_le fun g => iSup_le fun hg => ?_
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := hg
    simp only [hF]
    exact le_iSup_of_le h₁ (le_iSup_of_le hh₁
      (le_iSup_of_le h₂ (le_iSup_of_le hh₂ le_rfl)))
  · refine iSup_le fun h₁ => iSup_le fun hh₁ => ?_
    refine iSup_le fun h₂ => iSup_le fun hh₂ => ?_
    simp only [← hF]
    exact le_iSup_of_le _ (le_iSup_of_le ⟨h₁, hh₁, h₂, hh₂, rfl⟩ le_rfl)

/-- `hDivergence` is symmetric in the two input measures. -/
theorem hDivergence_symm {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (μ₁ μ₂ : Measure X) :
    hDivergence H μ₁ μ₂ = hDivergence H μ₂ μ₁ := by
  unfold hDivergence
  congr 1
  exact iSup_congr fun h => iSup_congr fun _ => sup_comm _ _

/-- `hDeltaHDivergence` is symmetric in the two input measures. -/
theorem hDeltaHDivergence_symm {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (μ₁ μ₂ : Measure X) :
    hDeltaHDivergence H μ₁ μ₂ = hDeltaHDivergence H μ₂ μ₁ := by
  unfold hDeltaHDivergence
  exact hDivergence_symm _ _ _

/-- `hDivergence` of a measure with itself is `0`, for every class. -/
theorem hDivergence_self {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (μ : Measure X) :
    hDivergence H μ μ = 0 := by
  unfold hDivergence
  have h0 : ∀ h : X → Bool,
      ((μ {x | h x = true} - μ {x | h x = true}) ⊔
        (μ {x | h x = true} - μ {x | h x = true})) = 0 := by
    intro h
    rw [tsub_eq_zero_of_le le_rfl, sup_idem]
  simp only [h0]
  have hsup : (⨆ h ∈ H, (0 : ℝ≥0∞)) = 0 :=
    le_antisymm (iSup_le fun h => iSup_le fun _ => le_rfl) zero_le
  rw [hsup, mul_zero]

/-- `hDivergence` is at most `2` when both input measures are probability
measures. -/
theorem hDivergence_le_two {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (μ₁ μ₂ : Measure X)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    hDivergence H μ₁ μ₂ ≤ 2 := by
  unfold hDivergence
  have h1 : (⨆ h ∈ H, ((μ₁ {x | h x = true} - μ₂ {x | h x = true}) ⊔
      (μ₂ {x | h x = true} - μ₁ {x | h x = true}))) ≤ 1 := by
    refine iSup_le fun h => iSup_le fun _ => ?_
    refine sup_le ?_ ?_ <;> exact tsub_le_self.trans prob_le_one
  calc (2 : ℝ≥0∞) * _ ≤ 2 * 1 := by gcongr
    _ = 2 := mul_one 2

/-- `hDeltaHDivergence` is at most `2` when both input measures are probability
measures. -/
theorem hDeltaHDivergence_le_two {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (μ₁ μ₂ : Measure X)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    hDeltaHDivergence H μ₁ μ₂ ≤ 2 := by
  unfold hDeltaHDivergence
  exact hDivergence_le_two _ _ _

/-- `hDeltaHDivergence` of a measure with itself is `0`. Together with
`jointOptimalError_self` and `target_error_bound` this gives the
identical-domain reduction noted in the module introduction; this declaration
proves only the displayed equality. -/
theorem hDeltaHDivergence_self {X : Type*} [MeasurableSpace X]
    (H : ConceptClass X Bool) (μ : Measure X) :
    hDeltaHDivergence H μ μ = 0 := by
  unfold hDeltaHDivergence
  exact hDivergence_self _ _

/-! ### The disagreement lemma -/

/-- One-sided `ℝ≥0∞` form of the disagreement lemma of Ben-David et al.
(2010): for class members, marginal disagreement under the first measure is
at most disagreement under the second measure plus one half of
`hDeltaHDivergence`. No measurability or probability hypotheses; arbitrary
measures are allowed. -/
theorem trueError_le_trueError_add_half_hDeltaHDivergence {X : Type*}
    [MeasurableSpace X] (H : ConceptClass X Bool) (μ₁ μ₂ : Measure X)
    {h₁ h₂ : X → Bool} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    trueError μ₁ h₂ h₁ ≤ trueError μ₂ h₂ h₁ +
      (hDeltaHDivergence H μ₁ μ₂ / 2) := by
  have h1 : trueError μ₁ h₂ h₁ - trueError μ₂ h₂ h₁ ≤
      ⨆ h₁ ∈ H, ⨆ h₂ ∈ H, ((trueError μ₁ h₂ h₁ - trueError μ₂ h₂ h₁) ⊔
        (trueError μ₂ h₂ h₁ - trueError μ₁ h₂ h₁)) :=
    le_sup_left.trans (le_iSup_of_le h₁ (le_iSup_of_le hh₁
      (le_iSup_of_le h₂ (le_iSup_of_le hh₂ le_rfl))))
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hcancel : ∀ S : ℝ≥0∞, (2 : ℝ≥0∞) * S / 2 = S := by
    intro S
    rw [div_eq_mul_inv, mul_comm (2 * S),
      ENNReal.inv_mul_cancel_left h2ne0 h2netop]
  rw [hDeltaHDivergence_eq_pairwise, hcancel]
  have hab : trueError μ₁ h₂ h₁ ≤
      trueError μ₂ h₂ h₁ + (trueError μ₁ h₂ h₁ - trueError μ₂ h₂ h₁) := by
    have hle := le_tsub_add (a := trueError μ₂ h₂ h₁) (b := trueError μ₁ h₂ h₁)
    rwa [add_comm] at hle
  exact hab.trans (by gcongr)

/-- For class members and probability measures on the inputs, the real
disagreements differ by at most half the real `hDeltaHDivergence`
(Ben-David et al. (2010), Lemma 3, after `toReal`). -/
theorem abs_trueError_sub_le_half_hDeltaHDivergence_toReal {X : Type*}
    [MeasurableSpace X] (H : ConceptClass X Bool) (μ₁ μ₂ : Measure X)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {h₁ h₂ : X → Bool} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    |(trueError μ₁ h₂ h₁).toReal - (trueError μ₂ h₂ h₁).toReal| ≤
      (hDeltaHDivergence H μ₁ μ₂).toReal / 2 := by
  have hD : hDeltaHDivergence H μ₁ μ₂ ≤ 2 := hDeltaHDivergence_le_two _ _ _
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have h22 : (2 : ℝ≥0∞) / 2 = 1 := by
    rw [div_eq_mul_inv, ENNReal.mul_inv_cancel h2ne0 h2netop]
  have hD2 : hDeltaHDivergence H μ₁ μ₂ / 2 ≤ 1 := by
    have hle : hDeltaHDivergence H μ₁ μ₂ / 2 ≤ 2 / 2 := by gcongr
    rwa [h22] at hle
  have hD2ne : hDeltaHDivergence H μ₁ μ₂ / 2 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hD2
  have ha : trueError μ₁ h₂ h₁ ≠ ⊤ := measure_ne_top _ _
  have hb : trueError μ₂ h₂ h₁ ≠ ⊤ := measure_ne_top _ _
  have e1 : trueError μ₁ h₂ h₁ ≤
      trueError μ₂ h₂ h₁ + (hDeltaHDivergence H μ₁ μ₂ / 2) :=
    trueError_le_trueError_add_half_hDeltaHDivergence H μ₁ μ₂ hh₁ hh₂
  have e2 : trueError μ₂ h₂ h₁ ≤
      trueError μ₁ h₂ h₁ + (hDeltaHDivergence H μ₁ μ₂ / 2) := by
    have hle := trueError_le_trueError_add_half_hDeltaHDivergence H μ₂ μ₁ hh₁ hh₂
    rwa [hDeltaHDivergence_symm] at hle
  have t1 : (trueError μ₁ h₂ h₁).toReal ≤ (trueError μ₂ h₂ h₁).toReal +
      (hDeltaHDivergence H μ₁ μ₂ / 2).toReal := by
    have hle := (ENNReal.toReal_le_toReal ha
      (ENNReal.add_ne_top.mpr ⟨hb, hD2ne⟩)).mpr e1
    rwa [ENNReal.toReal_add hb hD2ne] at hle
  have t2 : (trueError μ₂ h₂ h₁).toReal ≤ (trueError μ₁ h₂ h₁).toReal +
      (hDeltaHDivergence H μ₁ μ₂ / 2).toReal := by
    have hle := (ENNReal.toReal_le_toReal hb
      (ENNReal.add_ne_top.mpr ⟨ha, hD2ne⟩)).mpr e2
    rwa [ENNReal.toReal_add ha hD2ne] at hle
  have hdiv : (hDeltaHDivergence H μ₁ μ₂ / 2).toReal
      = (hDeltaHDivergence H μ₁ μ₂).toReal / 2 := by
    simp [ENNReal.toReal_div]
  rw [hdiv] at t1 t2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ### 0-1 triangle inequalities -/

/-- 0-1 triangle step: joint `error` is at most marginal disagreement plus the
other joint `error`. Needs no measurability hypothesis. -/
theorem error_le_trueError_add_error {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) (h g : X → Bool) :
    error D h ≤ trueError (D.map Prod.fst) g h + error D g := by
  unfold error trueError
  have hsub : {p : X × Bool | h p.1 ≠ p.2} ⊆
      Prod.fst ⁻¹' {x | h x ≠ g x} ∪ {p : X × Bool | g p.1 ≠ p.2} := by
    intro p hp
    by_cases hpg : h p.1 = g p.1
    · refine Or.inr ?_
      change g p.1 ≠ p.2
      rwa [← hpg]
    · exact Or.inl hpg
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add_left (Measure.le_map_apply measurable_fst.aemeasurable _) _

private theorem map_fst_apply_eq_preimage {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) (E : Set X) :
    D.map Prod.fst E = D (Prod.fst ⁻¹' E) := by
  have hmap : D.map Prod.fst E =
      ⨅ (t : Set X) (_ : E ⊆ t) (_ : MeasurableSet t),
        D (Prod.fst ⁻¹' t) := by
    rw [measure_eq_iInf E]
    refine iInf_congr fun t => iInf_congr fun _ => iInf_congr fun ht => ?_
    exact Measure.map_apply measurable_fst ht
  rw [hmap, measure_eq_iInf (Prod.fst ⁻¹' E)]
  apply le_antisymm
  · refine le_iInf fun u => le_iInf fun hu_sub => le_iInf fun hu_meas => ?_
    set t : Set X := {x | (x, false) ∈ u} ∩ {x | (x, true) ∈ u} with ht
    have hsec : ∀ b : Bool, MeasurableSet {x : X | (x, b) ∈ u} := by
      intro b
      have hmb : Measurable fun x : X => (x, b) :=
        measurable_id.prodMk measurable_const
      exact hu_meas.preimage hmb
    have ht_meas : MeasurableSet t := by
      rw [ht]
      exact (hsec false).inter (hsec true)
    have hEt : E ⊆ t := by
      rw [ht]
      intro x hx
      exact ⟨hu_sub hx, hu_sub hx⟩
    have htu : Prod.fst ⁻¹' t ⊆ u := by
      rw [ht]
      rintro ⟨x, y⟩ hxy
      cases y
      · exact hxy.1
      · exact hxy.2
    refine iInf_le_of_le t (iInf_le_of_le hEt (iInf_le_of_le ht_meas ?_))
    exact measure_mono htu
  · refine le_iInf fun t => le_iInf fun ht_sub => le_iInf fun ht_meas => ?_
    refine iInf_le_of_le _ (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl))
    · exact Set.preimage_mono ht_sub
    · exact ht_meas.preimage measurable_fst

/-- Reverse 0-1 triangle step: marginal disagreement is at most the two joint
errors, for arbitrary binary classifiers with no measurability hypothesis. -/
theorem trueError_le_error_add_error {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) (h g : X → Bool) :
    trueError (D.map Prod.fst) g h ≤ error D h + error D g := by
  have heq : D.map Prod.fst {x | h x ≠ g x} =
      D (Prod.fst ⁻¹' {x | h x ≠ g x}) :=
    map_fst_apply_eq_preimage D {x | h x ≠ g x}
  unfold trueError error
  rw [heq]
  have hsub : Prod.fst ⁻¹' {x | h x ≠ g x} ⊆
      {p : X × Bool | h p.1 ≠ p.2} ∪ {p : X × Bool | g p.1 ≠ p.2} := by
    intro p hp
    by_cases h1 : h p.1 = p.2
    · refine Or.inr ?_
      intro hg2
      apply hp
      exact h1.trans hg2.symm
    · exact Or.inl h1
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-! ### The main bound and its corollaries -/

/-- The deterministic population domain adaptation bound (the population
chain of Ben-David et al. (2010), Theorem 2): for every class member, for
arbitrary binary classifiers with no measurability hypothesis, target joint
`error` is at most source joint `error` plus one half of `hDeltaHDivergence`
of the two first-coordinate marginals plus `jointOptimalError`. No
probability hypotheses: an `ℝ≥0∞` statement over arbitrary joint measures. -/
theorem target_error_bound {X : Type*} [MeasurableSpace X]
    (S T : Measure (X × Bool)) (H : ConceptClass X Bool)
    {h : X → Bool} (hh : h ∈ H) :
    error T h ≤ error S h +
      (hDeltaHDivergence H (S.map Prod.fst) (T.map Prod.fst) / 2) +
      jointOptimalError S T H := by
  set C := error S h + (hDeltaHDivergence H (S.map Prod.fst) (T.map Prod.fst) / 2)
    with hCdef
  have hChain : ∀ g ∈ H, error T h ≤ C + (error S g + error T g) := by
    intro g hg
    have e1 := error_le_trueError_add_error T h g
    have e2 := trueError_le_trueError_add_half_hDeltaHDivergence H (T.map Prod.fst)
      (S.map Prod.fst) hh hg
    rw [hDeltaHDivergence_symm] at e2
    have e3 := trueError_le_error_add_error S h g
    calc error T h ≤ trueError (T.map Prod.fst) g h + error T g := e1
      _ ≤ (trueError (S.map Prod.fst) g h +
            (hDeltaHDivergence H (S.map Prod.fst) (T.map Prod.fst) / 2)) +
          error T g := by gcongr
      _ ≤ ((error S h + error S g) +
            (hDeltaHDivergence H (S.map Prod.fst) (T.map Prod.fst) / 2)) +
          error T g := by gcongr
      _ = C + (error S g + error T g) := by rw [hCdef]; ring
  by_cases hC : C = ⊤
  · rw [hC, top_add]
    exact le_top
  · unfold jointOptimalError
    rw [add_comm C, ← tsub_le_iff_right]
    refine le_iInf fun g => le_iInf fun hg => ?_
    calc error T h - C ≤ (C + (error S g + error T g)) - C :=
          tsub_le_tsub_right (hChain g hg) C
      _ = error S g + error T g := ENNReal.add_sub_cancel_left hC

/-- Attained minimizer corollary: at a class member minimizing source plus
target error, `jointOptimalError` equals that sum. -/
theorem jointOptimalError_eq_at_minimizer {X : Type*} [MeasurableSpace X]
    (S T : Measure (X × Bool)) (H : ConceptClass X Bool)
    {hstar : X → Bool} (hhstar : hstar ∈ H)
    (hmin : IsMinOn (fun h => error S h + error T h) H hstar) :
    jointOptimalError S T H = error S hstar + error T hstar := by
  unfold jointOptimalError
  apply le_antisymm
  · exact iInf_le_of_le hstar (iInf_le_of_le hhstar le_rfl)
  · refine le_iInf fun h => le_iInf fun hh => ?_
    exact Filter.eventually_principal.mp hmin h hh

/-- Identical domains: `jointOptimalError` at one joint measure twice equals
two times CSLib `optimalError` for that measure. Together with
`hDeltaHDivergence_self` and `target_error_bound` this gives the
identical-domain reduction noted in the module introduction; this declaration
proves only the displayed equality. -/
theorem jointOptimalError_self {X : Type*} [MeasurableSpace X]
    (S : Measure (X × Bool)) (H : ConceptClass X Bool) :
    jointOptimalError S S H = 2 * optimalError S H := by
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  unfold jointOptimalError optimalError
  simp only [← two_mul, ENNReal.mul_iInf_of_ne h2ne0 h2netop]

end Cslib.MachineLearning.PACLearning.DomainAdaptation
