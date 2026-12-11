/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A nonzero checkerboard with vanishing marginal integrals

Initial rectangles that fill either coordinate have signed integral zero. Cutting both
coordinates exposes the difference between the two colors of the checkerboard.
-/

public section

open Set MeasureTheory Filter
open scoped unitInterval

namespace MeasureTheory

private noncomputable def halfPoint : I := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def halfSign (u : I) : ℝ := if u ≤ halfPoint then 1 else -1

/-- **The signed checkerboard on the unit square.**
On $[0,1]^2$, the function is one if both coordinates belong to $[0,1/2]$ or both belong to
$(1/2,1]$. It is minus one otherwise.

Source: the example is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §11.4, Exercise 11.12, p. 99, https://bass.math.uconn.edu/.
The hint on p. 434 specifies these four squares, their signs, and the endpoint convention. -/
@[expose] noncomputable def unitSquareCheckerboard (p : I × I) : ℝ :=
  (if (p.1 : ℝ) ≤ 1 / 2 then 1 else -1) * (if (p.2 : ℝ) ≤ 1 / 2 then 1 else -1)

private lemma halfSign_integrable : Integrable halfSign :=
  Integrable.piecewise (s := Iic halfPoint) measurableSet_Iic.nullMeasurableSet
    (integrable_const (1 : ℝ)).integrableOn (integrable_const (-1 : ℝ)).integrableOn

private lemma halfSign_integral (a : I) :
    (∫ x in Iic a, halfSign x) = min (a : ℝ) (1 - a) := by
  let s := Iic halfPoint
  have he (x : I) : halfSign x = 2 * s.indicator (fun _ ↦ (1 : ℝ)) x - 1 := by
    by_cases hx : x ∈ s <;>
      norm_num [halfSign, show (x ≤ halfPoint) ↔ x ∈ s from Iff.rfl, hx]
  simp_rw [he]
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic |>.const_mul 2)
    (integrable_const _), integral_const_mul, setIntegral_indicator measurableSet_Iic,
    Iic_inter_Iic, setIntegral_const, setIntegral_const]
  simp only [Measure.real, unitInterval.volume_Iic, ENNReal.toReal_ofReal (a.property.1),
    ENNReal.toReal_ofReal ((a ⊓ halfPoint).property.1), smul_eq_mul, mul_one]
  change 2 * min (a : ℝ) (1 / 2) - a = min (a : ℝ) (1 - a)
  simp only [min_def]
  split_ifs <;> linarith

/-- **The signed integral of the checkerboard over any initial rectangle.**
For $a,b\in[0,1]$, integrating the checkerboard over $[0,a]\times[0,b]$, first in the second
coordinate, yields $\min(a,1-a)\min(b,1-b)$. In particular the lower-left quarter has integral
$1/4$ although rectangles that fill either side of the unit square have integral zero.

Source: derived here for the example posed as an exercise in Richard F. Bass, *Real Analysis
for Graduate Students*, version 5.0, §11.4, Exercise 11.12, p. 99, https://bass.math.uconn.edu/.
The hint on p. 434 gives the signed checkerboard; the formula for every initial rectangle is
not stated there. -/
theorem integral_unitSquareCheckerboard_rectangle (a b : I) :
    (∫ x in Iic a, ∫ y in Iic b, unitSquareCheckerboard (x, y)) =
      min (a : ℝ) (1 - a) * min (b : ℝ) (1 - b) := by
  change (∫ x in Iic a, ∫ y in Iic b, halfSign x * halfSign y) = _
  simp_rw [integral_const_mul, integral_mul_const, halfSign_integral]

/-- **Zero marginal integrals need not determine an integrable function on the square.**
There exists a real integrable function on the Lebesgue unit square that is not almost
everywhere zero. For all $a,b\in[0,1]$, its iterated integrals over $[0,a]\times[0,1]$ and
$[0,1]\times[0,b]$, integrating in the second coordinate first, are both zero.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §11.4, Exercise 11.12, p. 99, https://bass.math.uconn.edu/. The hint on p. 434
supplies the signed checkerboard used here. -/
theorem exists_integrable_nonzero_zero_marginal_rectangles :
    ∃ f : I × I → ℝ, Integrable f (volume.prod volume) ∧ ¬(f =ᵐ[volume.prod volume] 0) ∧
      (∀ a : I, (∫ x in Iic a, ∫ y : I, f (x, y)) = 0) ∧
      ∀ b : I, (∫ x : I, ∫ y in Iic b, f (x, y)) = 0 := by
  have hone : Iic (1 : I) = univ := eq_univ_of_forall fun x ↦ x.property.2
  refine ⟨unitSquareCheckerboard, halfSign_integrable.mul_prod halfSign_integrable, ?_, ?_, ?_⟩
  · intro hz
    obtain ⟨p, hp⟩ := hz.exists
    change (if (p.1 : ℝ) ≤ 1 / 2 then (1 : ℝ) else -1) *
      (if (p.2 : ℝ) ≤ 1 / 2 then (1 : ℝ) else -1) = 0 at hp
    split_ifs at hp <;> norm_num at hp
  · intro a
    simpa [hone] using integral_unitSquareCheckerboard_rectangle a 1
  · intro b
    simpa [hone] using integral_unitSquareCheckerboard_rectangle 1 b

end MeasureTheory
