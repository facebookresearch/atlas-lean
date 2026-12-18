/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointCoefficientMaps

/-!
# Structural cancellation for three independent joint-equation coefficients

The original three squares assemble to the actual product/coproduct
square. The earned joint maps are exactly the native kernel/cokernel maps
of these squares. The native cancellation criteria therefore need only an
invertible common-source coefficient and monic two-target coefficients,
or dually epic image coefficients and an invertible common-target map.
No invertible joint map or global exactness is part of the hypotheses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z X' Y' Z' : C}

/-- The two original heterogeneous coefficient squares assemble to their native product square. -/
theorem jointCoefficientProduct_square
    (b : X ⟶ Y) (c : X ⟶ Z) (b' : X' ⟶ Y') (c' : X' ⟶ Z')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') :
    prod.lift b c ≫ prod.map v w = u ≫ prod.lift b' c' := by
  apply prod.hom_ext
  · simpa only [Category.assoc, prod.map_fst, prod.lift_fst_assoc,
      prod.lift_fst] using hb
  · simpa only [Category.assoc, prod.map_snd, prod.lift_snd_assoc,
      prod.lift_snd] using hc

/-- The two original image squares assemble to their native coproduct square. -/
theorem jointCoefficientCoproduct_square
    (b : Y ⟶ X) (c : Z ⟶ X) (b' : Y' ⟶ X') (c' : Z' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') :
    coprod.desc b c ≫ u = coprod.map v w ≫ coprod.desc b' c' := by
  apply coprod.hom_ext
  · rw [← Category.assoc, coprod.inl_desc, ← Category.assoc, coprod.inl_map,
      Category.assoc, coprod.inl_desc]
    exact hb
  · rw [← Category.assoc, coprod.inr_desc, ← Category.assoc, coprod.inr_map,
      Category.assoc, coprod.inr_desc]
    exact hc

/-- The earned three-coefficient joint-kernel map is the actual native map of product kernels. -/
theorem jointKernelMap_eq_native
    (b : X ⟶ Y) (c : X ⟶ Z) (b' : X' ⟶ Y') (c' : X' ⟶ Z')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') :
    jointKernelMap b c b' c' u v w hb hc =
      kernel.map (prod.lift b c) (prod.lift b' c') u (prod.map v w)
        (jointCoefficientProduct_square b c b' c' u v w hb hc) := rfl

/-- The earned three-coefficient joint-cokernel map is the native map of coproduct cokernels. -/
theorem jointCokernelMap_eq_native
    (b : Y ⟶ X) (c : Z ⟶ X) (b' : Y' ⟶ X') (c' : Z' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') :
    jointCokernelMap b c b' c' u v w hb hc =
      cokernel.map (coprod.desc b c) (coprod.desc b' c') (coprod.map v w) u
        (jointCoefficientCoproduct_square b c b' c' u v w hb hc) := rfl

/-- An invertible common source and two original monic targets earn the actual joint-kernel Iso. -/
theorem jointKernelMap_isIso
    (b : X ⟶ Y) (c : X ⟶ Z) (b' : X' ⟶ Y') (c' : X' ⟶ Z')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c')
    [IsIso u] [Mono v] [Mono w] :
    IsIso (jointKernelMap b c b' c' u v w hb hc) := by
  rw [jointKernelMap_eq_native]
  infer_instance

/-- Two epic original image coefficients and an invertible common target earn the dual Iso. -/
theorem jointCokernelMap_isIso
    (b : Y ⟶ X) (c : Z ⟶ X) (b' : Y' ⟶ X') (c' : Z' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c')
    [IsIso u] [Epi v] [Epi w] :
    IsIso (jointCokernelMap b c b' c' u v w hb hc) := by
  rw [jointCokernelMap_eq_native]
  infer_instance

/-- The proved structural kernel coefficient isomorphism keeps all three original maps. -/
def jointKernelMapIso
    (b : X ⟶ Y) (c : X ⟶ Z) (b' : X' ⟶ Y') (c' : X' ⟶ Z')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') [IsIso u] [Mono v] [Mono w] :
    jointKernel b c ≅ jointKernel b' c' := by
  letI := jointKernelMap_isIso b c b' c' u v w hb hc
  exact asIso (jointKernelMap b c b' c' u v w hb hc)

/-- The dual structural coefficient Iso keeps the original common target and two image maps. -/
def jointCokernelMapIso
    (b : Y ⟶ X) (c : Z ⟶ X) (b' : Y' ⟶ X') (c' : Z' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') [IsIso u] [Epi v] [Epi w] :
    jointCokernel b c ≅ jointCokernel b' c' := by
  letI := jointCokernelMap_isIso b c b' c' u v w hb hc
  exact asIso (jointCokernelMap b c b' c' u v w hb hc)

end CategoryTheory.Limits.JointEquations
