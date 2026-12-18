/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFunctorNatIso
public import MathlibExtTest.Algebra.Homology.WeightedKernelTensorSixMatrixTests

/-!
# A genuine negative coefficient isomorphism on the nonexact matrix tensor image

For the fixed tensor-six functor on integer modules, negation is an actual natural
isomorphism of coefficient functors. On the tensor image of $M_2(\mathbb Z)$ it is
nonidentity, detected by the original mapped $E_{11}$ input whose corner readout is one
in $\mathbb Z/6$. Its native kernel maps are the actual negative identities and intertwine
the weighted decomposition. The source functor remains nonexact.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits WeightedKernelTensorSixMatrixTests

namespace WeightedKernelNegativeCoefficientTests

/-- **Negation gives an actual isomorphism of the fixed nonexact coefficient functor.**
For $F(M)=(\mathbb Z/6)\otimes_{\mathbb Z}M$ with its underlying abelian group,
the components $-1_{F(M)}$ are their own inverse and are natural under every original
integer-linear morphism. Both inverse laws are proved from native additive composition.

Source: derived here.
-/
def negativeCoefficient : F ≅ F :=
  NatIso.ofComponents (fun X =>
    { hom := -𝟙 (F.obj X)
      inv := -𝟙 (F.obj X)
      hom_inv_id := by
        simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.comp_id, neg_neg]
      inv_hom_id := by
        simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.comp_id, neg_neg] })
    (by intro X Y f
        simp only [Preadditive.neg_comp, Preadditive.comp_neg,
          Category.comp_id, Category.id_comp])

/-- **The original component of the negative coefficient isomorphism is literal negation.**
At every integer module $X$, the fixed tensor-six coefficient isomorphism has component
$-1_{F(X)}$, retaining the actual mapped object and its original group structure.

Source: derived here.
-/
theorem negativeCoefficient_app (X : C) :
    negativeCoefficient.hom.app X = -𝟙 (F.obj X) := rfl

/-- **This coefficient isomorphism is genuinely nonidentity on the matrix tensor image.**
On $F(M_2(\mathbb Z))$, the mapped original $E_{11}$ input has corner readout one in
$\mathbb Z/6$. Negation changes that readout to minus one, which is different from one.
Thus the actual coefficient natural transformation is not the identity.

Source: derived here.
-/
theorem negativeCoefficient_ne_identity : negativeCoefficient.hom ≠ 𝟙 F := by
  intro h
  have hv := congrArg (fun τ : F ⟶ F => τ.app M mappedMatrixUnit) h
  change -mappedMatrixUnit = mappedMatrixUnit at hv
  have hr := congrArg
    (fun z => MathlibExtTest.TensorSixCoefficientExtObject.sourceIso.hom
      ((F.map entry00) z)) hv
  have h10 : (-1 : ZMod 6) = 1 := by
    simpa only [map_neg, mappedMatrixUnit_entry] using hr
  norm_num at h10

/-- **The actual negative coefficient isomorphism squares to the identity.**
For the fixed tensor-six functor, composing the actual negative natural isomorphism with
itself gives the identity isomorphism of coefficient functors, component by component.

Source: derived here.
-/
theorem negativeCoefficient_twice :
    negativeCoefficient ≪≫ negativeCoefficient = Iso.refl F := by
  apply Iso.ext
  apply NatTrans.ext
  intro X
  change (-𝟙 (F.obj X)) ≫ (-𝟙 (F.obj X)) = 𝟙 (F.obj X)
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.comp_id, neg_neg]

/-- **Native kernel maps of the negative coefficient are actual negative identities.**
For any original endomorphism $p$ of the integer matrix module, the native kernel map of
$-1_{F(M)}$ on $\ker Fp$ is $-1_{\ker Fp}$. This raw kernel-map equality uses the
original inclusion and does not assert preservation of the kernel of an arbitrary $p$.

Source: derived here.
-/
@[reassoc] theorem negativeCoefficient_kernelMap (p : M ⟶ M) :
    kernel.map (F.map p) (F.map p) (negativeCoefficient.hom.app M)
        (negativeCoefficient.hom.app M) (negativeCoefficient.hom.naturality p) =
      -𝟙 (kernel (F.map p)) := by
  apply (cancel_mono (kernel.ι (F.map p))).mp
  simp only [negativeCoefficient_app, kernel.map, kernel.lift_ι,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.comp_id, Category.id_comp]

local instance factorKernelPreservedNegative (i : Fin 2) :
    PreservesLimit (parallelPair (factors i).asHom 0) F :=
  WeightedKernel.preservesKernel_idempotent F (factors i).asHom
    (by simpa only [End.mul_asHom] using congrArg End.asHom (factors_idempotent i))

/-- **The actual finite tensor-kernel decomposition intertwines the nonidentity coefficient.**
For the preserved zero-product and actual diagonal-projector kernels on the integer matrix
module, negative identity on the product kernel intertwines the weighted tensor decomposition
with the biproduct of negative identities on its actual factor kernels.

Source: derived here.
-/
@[reassoc] theorem tensorKernelIso_negative :
    (-𝟙 (kernel (F.map (0 : M ⟶ M)))) ≫ tensorKernelIso.hom =
      tensorKernelIso.hom ≫
        biproduct.map (fun i => -𝟙 (kernel (F.map (factors i).asHom))) := by
  simpa only [tensorKernelIso, negativeCoefficient_kernelMap] using
    WeightedKernel.mapFamilyIso_natTrans F F negativeCoefficient.hom
      (0 : End M) factors tails weights factor_data.1 factor_data.2.1
      factor_data.2.2.1 factor_data.2.2.2.1 factor_data.2.2.2.2

end WeightedKernelNegativeCoefficientTests
