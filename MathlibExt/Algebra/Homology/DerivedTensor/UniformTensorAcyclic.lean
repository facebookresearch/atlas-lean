/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UniformBoundedProjectiveKFlat

/-!
# Tensoring arbitrary unbounded acyclic coefficient complexes

The earned uniform tensor-QI theorem applies to the actual zero map into an acyclic
coefficient complex. Its source tensor is a zero object, so actual homology of the target
tensor vanishes. This states the arbitrary-unbounded acyclic-column consequence directly,
for bounded-above projective and degreewise-flat fixed complexes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

private theorem zeroToAcyclic_quasiIso (L : Complex R) (hL : L.Acyclic) :
    QuasiIso (0 : (0 : Complex R) ⟶ L) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i
  exact IsZero.isIso (H.map_isZero (isZero_zero (Complex R)))
    ((hL i).isZero_homology) (H.map (0 : (0 : Complex R) ⟶ L))

/-- A uniformly K-flat complex tensors every actual unbounded acyclic coefficient complex
to an acyclic complex. The argument uses the actual zero-map QI and its actual homology. -/
theorem isKFlat_tensorLeft_acyclic (K : Complex R) [IsKFlat K]
    (L : Complex R) (hL : L.Acyclic) : (K ⊗ L).Acyclic := by
  letI : QuasiIso (0 : (0 : Complex R) ⟶ L) := zeroToAcyclic_quasiIso L hL
  letI : QuasiIso (K ◁ (0 : (0 : Complex R) ⟶ L)) := inferInstance
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i
  have hzero : IsZero (K ⊗ (0 : Complex R)) :=
    ((curriedTensor (Complex R)).obj K).map_isZero (isZero_zero (Complex R))
  exact IsZero.of_iso (H.map_isZero hzero)
    (asIso (H.map (K ◁ (0 : (0 : Complex R) ⟶ L)))).symm

/-- The actual signed tensor braiding gives the same unbounded acyclicity in the other order. -/
theorem isKFlat_tensorRight_acyclic (K : Complex R) [IsKFlat K]
    (L : Complex R) (hL : L.Acyclic) : (L ⊗ K).Acyclic := by
  have h := isKFlat_tensorLeft_acyclic K L hL
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact IsZero.of_iso ((h i).isZero_homology)
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
      (HomologicalComplex.koszulTensorBraidingIso K L)).symm

/-- Bounded-above degreewise-flat complexes tensor arbitrary unbounded acyclic coefficients
to acyclic complexes in both orders. This is a consequence of the proved convergence theorem. -/
theorem boundedFlat_tensor_acyclic (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i : ℤ, Module.Flat R (K.X i)]
    (L : Complex R) (hL : L.Acyclic) : (K ⊗ L).Acyclic ∧ (L ⊗ K).Acyclic := by
  letI := boundedFlat_uniform_isKFlat K d
  exact ⟨isKFlat_tensorLeft_acyclic K L hL, isKFlat_tensorRight_acyclic K L hL⟩

/-- The requested projective form includes all arbitrary unbounded acyclic coefficients. -/
theorem boundedProjective_tensor_acyclic (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i : ℤ, Projective (K.X i)]
    (L : Complex R) (hL : L.Acyclic) : (K ⊗ L).Acyclic ∧ (L ⊗ K).Acyclic := by
  letI := boundedProjective_uniform_isKFlat K d
  exact ⟨isKFlat_tensorLeft_acyclic K L hL, isKFlat_tensorRight_acyclic K L hL⟩

end ModuleCat.DerivedTensor
