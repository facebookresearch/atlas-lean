/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Integrals on initial rectangles determine an integrable function

Initial rectangles generate the Borel σ-algebra of the unit square and are closed under
intersection. Integrals of an integrable function extend from these rectangles to all
measurable sets by the π-system induction principle.
-/

public section

open Set MeasureTheory Filter
open scoped unitInterval

namespace MeasureTheory

variable {X E : Type*} [m : MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- **A generating π-system determines integrable functions up to null sets.**
Let $C$ be a generating π-system containing the whole space, and let $f,g$ be integrable
functions with values in a real Banach space for a measure $\mu$. Then $f=g$ almost everywhere
if and only if their integrals agree on each set in $C$.

Source: derived here. A real-valued uniqueness question on the Lebesgue unit square is posed
as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §11.4,
Exercise 11.8, p. 98, https://bass.math.uconn.edu/. -/
theorem ae_eq_iff_setIntegral_eq_on_generating_piSystem {μ : Measure X} {C : Set (Set X)}
    (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C) (hu : univ ∈ C)
    {f g : X → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    f =ᵐ[μ] g ↔ ∀ s ∈ C, (∫ x in s, f x ∂μ) = ∫ x in s, g x ∂μ := by
  constructor
  · intro he s _
    exact integral_congr_ae (ae_restrict_of_ae he)
  · intro h
    have he (s : Set X) (hs : s ∈ C) : (μ.withDensityᵥ f) s = (μ.withDensityᵥ g) s := by
      have hm : MeasurableSet s := hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
      simpa only [withDensityᵥ_apply hf hm, withDensityᵥ_apply hg hm] using h s hs
    exact hf.ae_eq_of_withDensityᵥ_eq hg (VectorMeasure.ext_of_generateFrom C he hgen hpi
      (he univ hu))

/-- **Agreement on all initial rectangles characterizes almost-everywhere equality on the square.**
For a Borel measure $\mu$ on $[0,1]^2$ and two real Banach-space-valued integrable functions,
equality almost everywhere is equivalent to agreement of their integrals on every rectangle
$[0,a]\times[0,b]$ with $a,b\in[0,1]$. The measure need not be a product measure.

Source: derived here. The real-valued zero test for Lebesgue measure is posed as an exercise
in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §11.4, Exercise 11.8,
p. 98, https://bass.math.uconn.edu/. -/
theorem ae_eq_iff_setIntegral_eq_initial_rectangles {μ : Measure (I × I)} {f g : I × I → E}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    f =ᵐ[μ] g ↔ ∀ a b : I, (∫ z in Iic a ×ˢ Iic b, f z ∂μ) = ∫ z in Iic a ×ˢ Iic b, g z ∂μ := by
  let C : Set (Set I) := range Iic
  have hgen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace I) :=
    (borel_eq_generateFrom_Iic I).symm.trans (BorelSpace.measurable_eq (α := I)).symm
  have hu : (univ : Set I) ∈ C := ⟨⊤, Iic_top⟩
  have hspan : IsCountablySpanning C := ⟨fun _ : ℕ ↦ univ, fun _ ↦ hu, iUnion_const _⟩
  have hwhole : (univ : Set (I × I)) ∈ image2 (· ×ˢ ·) C C :=
    ⟨univ, hu, univ, hu, univ_prod_univ⟩
  rw [ae_eq_iff_setIntegral_eq_on_generating_piSystem
    (generateFrom_eq_prod hgen hgen hspan hspan).symm (isPiSystem_Iic.prod isPiSystem_Iic)
    hwhole hf hg]
  constructor
  · intro h a b
    exact h _ (mem_image2_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩)
  · rintro h _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact h a b

/-- **An integrable real function with zero integrals on all initial rectangles vanishes a.e.**
Let $f$ be Lebesgue integrable on $[0,1]^2$. If its iterated integral over every rectangle
$[0,a]\times[0,b]$ is zero, integrating first in the second coordinate, then $f$ is zero
almost everywhere for planar Lebesgue measure.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §11.4, Exercise 11.8, p. 98, https://bass.math.uconn.edu/. -/
theorem ae_eq_zero_of_integral_initial_rectangles {f : I × I → ℝ}
    (hf : Integrable f (volume.prod volume))
    (h : ∀ a b : I, (∫ x in Iic a, ∫ y in Iic b, f (x, y)) = 0) :
    f =ᵐ[volume.prod volume] 0 := by
  apply (ae_eq_iff_setIntegral_eq_initial_rectangles hf (integrable_zero _ _ _)).mpr
  intro a b
  simpa only [Pi.zero_apply, integral_zero, setIntegral_prod f hf.integrableOn] using h a b

end MeasureTheory
