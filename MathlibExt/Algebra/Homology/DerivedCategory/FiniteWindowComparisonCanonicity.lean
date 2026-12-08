/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteWindowIntervalCoherence

/-!
# Canonicity under different structural amplitude witnesses

The actual upper inclusion is invertible for every valid interval. Its
cospan equation therefore characterizes the comparison. Different
structural amplitude bounds and proofs on the same actual functor give
the same map whenever they justify that same interval. This permits
transport between a sharp bound and a weaker uniform-CD estimate.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (T : DerivedCategory C ⥤ DerivedCategory D) [T.CommShift ℤ] [T.IsTriangulated]
  (e d n a b : ℤ) [StructuralAmplitude T e d]
  (ha : a + d ≤ n) (hb : n ≤ b + e) (K : DerivedCategory C)

/-- The actual cospan determines a map uniquely, after invertibility has been earned. -/
theorem comparisonIso_eq_of_cospan
    (f : (homologyFunctor D n).obj (T.obj K) ⟶
      (homologyFunctor D n).obj (T.obj ((window a b).obj K)))
    (hf : f ≫ upperMap T n a b K = lowerMap T n a K) :
    f = (comparisonIso T e d n a b ha hb K).hom := by
  letI := upperMap_isIso T e d n a b K hb
  apply (cancel_mono (upperMap T n a b K)).mp
  rw [hf, comparisonIso_cospan]

variable (e' d' : ℤ) [StructuralAmplitude T e' d']
  (ha' : a + d' ≤ n) (hb' : n ≤ b + e')

/-- Structural bounds justify the map but do not become part of its mathematical value. -/
theorem comparisonIso_hom_eq_of_amplitudes :
    (comparisonIso T e d n a b ha hb K).hom =
      (comparisonIso T e' d' n a b ha' hb' K).hom :=
  comparisonIso_eq_of_cospan T e' d' n a b ha' hb' K _
    (comparisonIso_cospan T e d n a b ha hb K)

/-- The whole earned isomorphism is independent of the amplitude witness for a fixed interval. -/
theorem comparisonIso_eq_of_amplitudes : comparisonIso T e d n a b ha hb K =
    comparisonIso T e' d' n a b ha' hb' K := by
  apply Iso.ext
  exact comparisonIso_hom_eq_of_amplitudes T e d n a b ha hb K e' d' ha' hb'

end DerivedCategory.FiniteWindow
