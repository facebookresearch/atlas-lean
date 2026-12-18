/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdJointCoefficientMaps
public import MathlibExt.Algebra.Homology.JointKernelPullbackModel
public import MathlibExt.Algebra.Homology.HeterogeneousJointCoefficientCancellation

/-!
# Original three equations retain their native product and pullback groupings

The actual third iterated kernel and the native kernel of the original
three-target product have inverse original universal maps. Native product
associativity retains the original three maps, and the published joint
pullback model gives the actual pullback of the first-pair inclusion and
third kernel inclusion. Four original coefficients commute with grouping.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z T X' Y' Z' T' : C}

/-- The original three equations earn a map to their actual native product kernel. -/
def iteratedThirdKernelToProduct (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernel b c e ⟶ jointKernel (prod.lift b c) e :=
  jointKernelLift (prod.lift b c) e (iteratedThirdKernelι b c e) (by
    apply prod.hom_ext
    · simpa only [Category.assoc, prod.lift_fst, zero_comp] using
        iteratedThirdKernelι_first b c e
    · simpa only [Category.assoc, prod.lift_snd, zero_comp] using
        iteratedThirdKernelι_second b c e) (iteratedThirdKernelι_third b c e)

/-- The product grouping retains the literal original third-kernel total inclusion. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelToProduct_ι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelToProduct b c e ≫ jointKernelι (prod.lift b c) e =
      iteratedThirdKernelι b c e := jointKernelLift_ι _ _ _ _ _

/-- The native three-target product kernel earns its reverse original third-kernel lift. -/
def productToIteratedThirdKernel (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    jointKernel (prod.lift b c) e ⟶ iteratedThirdKernel b c e :=
  iteratedThirdKernelLift b c e (jointKernelι (prod.lift b c) e)
    (by
      have h := congrArg (fun f : jointKernel (prod.lift b c) e ⟶ Y ⨯ Z => f ≫ prod.fst)
        (jointKernelι_first (prod.lift b c) e)
      simpa only [Category.assoc, prod.lift_fst, zero_comp] using h)
    (by
      have h := congrArg (fun f : jointKernel (prod.lift b c) e ⟶ Y ⨯ Z => f ≫ prod.snd)
        (jointKernelι_first (prod.lift b c) e)
      simpa only [Category.assoc, prod.lift_snd, zero_comp] using h)
    (jointKernelι_second (prod.lift b c) e)

/-- The reverse native grouping has the same original common-source characteristic. -/
@[reassoc (attr := simp)]
theorem productToIteratedThirdKernel_ι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    productToIteratedThirdKernel b c e ≫ iteratedThirdKernelι b c e =
      jointKernelι (prod.lift b c) e := iteratedThirdKernelLift_ι _ _ _ _ _ _ _

/-- Original universal properties earn the actual iterated/product three-kernel Iso. -/
def iteratedThirdKernelProductIso (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernel b c e ≅ jointKernel (prod.lift b c) e where
  hom := iteratedThirdKernelToProduct b c e
  inv := productToIteratedThirdKernel b c e
  hom_inv_id := by
    apply iteratedThirdKernel_hom_ext b c e
    simp only [Category.assoc, productToIteratedThirdKernel_ι,
      iteratedThirdKernelToProduct_ι, Category.id_comp]
  inv_hom_id := by
    apply jointKernel_hom_ext (prod.lift b c) e
    simp only [Category.assoc, iteratedThirdKernelToProduct_ι,
      productToIteratedThirdKernel_ι, Category.id_comp]

/-- Native product associativity retains the three original heterogeneous maps. -/
theorem threeProduct_grouping (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    prod.lift (prod.lift b c) e ≫ (prod.associator Y Z T).hom =
      prod.lift b (prod.lift c e) := by
  apply prod.hom_ext
  · simp [prod.associator]
  · apply prod.hom_ext <;> simp [prod.associator]

/-- The original three-target product kernels are grouped by the canonical native associator. -/
def threeProductKernelAssociator (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    jointKernel (prod.lift b c) e ≅ jointKernel b (prod.lift c e) :=
  kernel.mapIso (prod.lift (prod.lift b c) e) (prod.lift b (prod.lift c e))
    (Iso.refl X) (prod.associator Y Z T)
    (by simpa only [Category.id_comp] using threeProduct_grouping b c e)

/-- The actual three-kernel pullback model uses the first-pair and third native inclusions. -/
def iteratedThirdKernelPullbackIso (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    [HasPullback (jointKernelι b c) (kernel.ι e)] :
    iteratedThirdKernel b c e ≅ pullback (jointKernelι b c) (kernel.ι e) :=
  iteratedThirdKernelProductIso b c e ≪≫ jointKernelPullbackIso (prod.lift b c) e

/-- The actual native pullback grouping retains the literal original common source. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelPullbackIso_ι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    [HasPullback (jointKernelι b c) (kernel.ι e)] :
    (iteratedThirdKernelPullbackIso b c e).hom ≫
        kernelPullbackι (prod.lift b c) e = iteratedThirdKernelι b c e := by
  rw [iteratedThirdKernelPullbackIso, Iso.trans_hom, Category.assoc,
    jointKernelToPullback_ι, iteratedThirdKernelToProduct_ι]

/-- Four original coefficients retain the actual iterated/product grouping square. -/
theorem iteratedThirdKernelProductIso_naturality
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e') :
    iteratedThirdKernelMap b c e b' c' e' u v w t hb hc he ≫
        (iteratedThirdKernelProductIso b' c' e').hom =
      (iteratedThirdKernelProductIso b c e).hom ≫
        jointKernelMap (prod.lift b c) e (prod.lift b' c') e' u (prod.map v w) t
          (jointCoefficientProduct_square b c b' c' u v w hb hc) he := by
  apply jointKernel_hom_ext (prod.lift b' c') e'
  simp only [iteratedThirdKernelProductIso, Category.assoc,
    iteratedThirdKernelToProduct_ι, iteratedThirdKernelMap_ι, jointKernelMap_ι,
    iteratedThirdKernelToProduct_ι_assoc]

end CategoryTheory.Limits.JointEquations
