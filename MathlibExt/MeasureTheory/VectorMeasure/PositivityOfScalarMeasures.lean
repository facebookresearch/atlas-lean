/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation
public import Mathlib.Analysis.Complex.Order

/-!
# Detecting positivity and cancellation of scalar measures

Additivity across a measurable set and its complement turns equality in a total-mass bound
into a constraint on every measurable set separately.
-/

public section

open Set MeasureTheory
open scoped ENNReal ComplexOrder

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Two sets of nonnegative signed mass can have a union of negative mass.** On a three-point
space there exist a real signed measure $\nu$ and measurable sets $A,B$ with
$\nu(A)=\nu(B)=0$ but $\nu(A\cup B)<0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9A, Exercise 1,
p. 265, https://measure.axler.net/; the exercise asks about two nonnegative values, and the
three-point counterexample with both values zero is derived here. -/
theorem exists_zero_signed_masses_negative_union : ∃ ν : SignedMeasure (Fin 3),
    ∃ A B : Set (Fin 3), MeasurableSet A ∧ MeasurableSet B ∧ ν A = 0 ∧ ν B = 0 ∧ ν (A ∪ B) < 0 := by
  let A : Set (Fin 3) := {0, 1}
  let B : Set (Fin 3) := {1, 2}
  let ν : SignedMeasure (Fin 3) := VectorMeasure.dirac 1 1 + VectorMeasure.dirac 0 (-1) +
    VectorMeasure.dirac 2 (-1)
  refine ⟨ν, A, B, .of_discrete, .of_discrete, ?_, ?_, ?_⟩ <;>
    norm_num [ν, A, B, add_apply, VectorMeasure.dirac_apply_of_mem, MeasurableSet.of_discrete,
      show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 2 by decide]

private lemma exists_measure_of_nonneg (ν : SignedMeasure X)
    (hp : ∀ E, MeasurableSet E → 0 ≤ ν E) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ E, MeasurableSet E → μ.real E = ν E := by
  have hr : 0 ≤[univ] ν := by
    apply (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).mpr
    intro E hm _
    simpa using hp E hm
  refine ⟨ν.toMeasureOfZeroLE univ MeasurableSet.univ hr, inferInstance, fun E hm ↦ ?_⟩
  simpa using ν.toMeasureOfZeroLE_real_apply hr MeasurableSet.univ hm

/-- **When the absolute value of a signed measure is a measure.** Let $\nu$ be a real signed
measure. Some positive measure assigns every measurable $E$ the value $|\nu(E)|$ exactly when
all the values of $\nu$ on measurable sets are nonnegative or all are nonpositive.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9A, Exercise 2,
p. 265, https://measure.axler.net/. -/
theorem exists_measure_abs_apply_iff (ν : SignedMeasure X) :
    (∃ μ : Measure X, ∀ E, MeasurableSet E → μ E = ‖ν E‖ₑ) ↔
      (∀ E, MeasurableSet E → 0 ≤ ν E) ∨ (∀ E, MeasurableSet E → ν E ≤ 0) := by
  constructor
  · rintro ⟨μ, hμ⟩
    have hsplit (E : Set X) (hm : MeasurableSet E) :
        |ν E| + |ν Eᶜ| = |ν univ| ∧ ν E + ν Eᶜ = ν univ := by
      have h := measure_union (μ := μ) disjoint_compl_right hm.compl
      rw [union_compl_self, hμ univ .univ, hμ E hm, hμ Eᶜ hm.compl] at h
      have h' := congrArg ENNReal.toReal h
      simp only [ENNReal.toReal_add (show ‖ν E‖ₑ ≠ ∞ from eNorm_ne_top)
        (show ‖ν Eᶜ‖ₑ ≠ ∞ from eNorm_ne_top), toReal_eNorm, Real.norm_eq_abs] at h'
      exact ⟨h'.symm, by simpa using (ν.of_union disjoint_compl_right hm hm.compl).symm⟩
    by_cases hu : 0 ≤ ν univ
    · left; intro E hE
      obtain ⟨ha, hb⟩ := hsplit E hE
      rw [abs_of_nonneg hu] at ha
      linarith [le_abs_self (ν Eᶜ), neg_le_abs (ν E)]
    · right; intro E hE
      obtain ⟨ha, hb⟩ := hsplit E hE
      rw [abs_of_neg (lt_of_not_ge hu)] at ha
      linarith [neg_le_abs (ν Eᶜ), le_abs_self (ν E)]
  · have hpos (s : SignedMeasure X) (h : ∀ E, MeasurableSet E → 0 ≤ s E) :
        ∃ μ : Measure X, ∀ E, MeasurableSet E → μ E = ‖s E‖ₑ := by
      obtain ⟨μ, hfinite, hm⟩ := exists_measure_of_nonneg s h
      let _ := hfinite
      refine ⟨μ, fun E hE ↦ ?_⟩
      rw [Real.eNorm_of_nonneg (h E hE), ← hm E hE, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ E)]
    rintro (h | h)
    · exact hpos ν h
    · simpa using hpos (-ν) (fun E hE ↦ by simpa using h E hE)

/-- **Positivity from total complex mass.** For a complex measure $v$ on $X$, its value
$v(X)$ equals the total variation $|v|(X)$, regarded as a real number embedded in the complex
plane, if and only if every measurable $E$ has $v(E)$ on the nonnegative real axis.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9A, Exercise 3,
p. 265, https://measure.axler.net/. -/
theorem complex_mass_eq_variation_iff_nonneg (v : ComplexMeasure X) :
    v univ = (v.variation.real univ : ℂ) ↔ ∀ E, MeasurableSet E → 0 ≤ v E := by
  let _ := v.isFiniteMeasure_variation
  constructor
  · intro he E hm
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.re (v.of_union disjoint_compl_right hm hm.compl)
    simp only [union_compl_self, Complex.add_re] at h2
    simp only [Complex.ofReal_re] at h1
    have h3 := measureReal_add_measureReal_compl (μ := v.variation) hm
    apply Complex.re_eq_norm.mp
    apply (Complex.re_le_norm _).antisymm
    linarith [v.norm_measure_le_variation (E := E), v.norm_measure_le_variation (E := Eᶜ),
      Complex.re_le_norm (v Eᶜ)]
  · intro h
    obtain ⟨μ, hf, hm⟩ := exists_measure_of_nonneg v.re
      (fun E hE ↦ (Complex.nonneg_iff.mp (h E hE)).1)
    let _ := hf
    have hnorm (E : Set X) (hE : MeasurableSet E) : ‖v E‖ₑ = μ E := by
      rw [← ofReal_norm, ← Complex.re_eq_norm.mpr (h E hE)]
      change ENNReal.ofReal (v.re E) = μ E
      rw [← hm E hE, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ E)]
    have hvar : v.variation = μ := le_antisymm
      (VectorMeasure.variation_le_of_forall_eNorm_le (fun E hE ↦ (hnorm E hE).le))
      (Measure.le_iff.mpr fun E hE ↦ (hnorm E hE).symm.trans_le (v.eNorm_measure_le_variation E))
    rw [hvar, hm univ .univ]
    exact Complex.eq_re_of_ofReal_le (r := 0) (by simpa using h univ .univ)

end MeasureTheory
