/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.LinearAlgebra.TensorProduct.NonflatProductRelationKernelControls
public import MathlibExt.LinearAlgebra.TensorProduct.TensorizedProductRelationPairs
public import MathlibExt.Algebra.Category.ModuleCat.TensorCoefficientHomologyObstruction

/-!
# Actual finite product relations retain finite presentation and nonflat homology failure

The original integral product relation A×A is injective and presents an
actual finitely presented coefficient module. The original nonflat Z/2
probe makes its tensor relation map zero. The original product monicity
complex therefore has zero native homology, while its actual tensor image
has nonzero native homology.

The actual tensor middle value is detected by the original native product
chart and the published component detector. No false tensor exactness or
expected finite-presentation/homology comparison is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor
open MathlibExt.FiniteRelationCoefficient MathlibExt.ProductRelationCoefficient

namespace MathlibExtTest.NonflatProductFiniteRelationHomologyControls

open IntegralTwoRelationEndPairs NonflatTwoRelationTensorControls
open ProductIntegralRelationKernelControls NonflatProductRelationKernelControls

/-- **The original product coefficient module is genuinely finitely presented.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, M=ZMod 2 and
C_2=(V×V)/range(A.prodMap A). Set S=originalComplex:ShortComplex(ModuleCat.{0} ℤ), with S.X_1=0,
S.X_2=S.X_3=ModuleCat.of ℤ (V×V), S.f=0 and S.g=ModuleCat.ofHom(A.prodMap A). Set
F=tensorLeft(ModuleCat.of ℤ M), J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J and
w=[1⊗(g_1,0)]. The symbol H denotes native ShortComplex.homology.

The module \(C_2=(V\times V)/\operatorname{range}(A\times A)\) is finitely presented over \(\mathbb
Z\).

**Context.** Both original matrices are finite diag(8,4) relation matrices; native finite product
presentation retains all their original relations.

Source: derived here.
-/
instance original_product_coefficient_finitePresentation : Module.FinitePresentation ℤ C₂ :=
  productMatrixRelation_quotient_finitePresentation relationMatrix relationMatrix

/-- **The original finite product relation is injective.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, M=ZMod 2 and
C_2=(V×V)/range(A.prodMap A). Set S=originalComplex:ShortComplex(ModuleCat.{0} ℤ), with S.X_1=0,
S.X_2=S.X_3=ModuleCat.of ℤ (V×V), S.f=0 and S.g=ModuleCat.ofHom(A.prodMap A). Set
F=tensorLeft(ModuleCat.of ℤ M), J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J and
w=[1⊗(g_1,0)]. The symbol H denotes native ShortComplex.homology.

One has injectivity of \(A\times A:V\times V\to V\times V\).

**Context.** The two original integral relation maps are injective, and the actual native product
map retains both component values.

Source: derived here.
-/
theorem original_product_relation_injective : Function.Injective (A.prodMap A) := by
  intro p q h
  apply Prod.ext
  · exact original_A_injective (congrArg Prod.fst h)
  · exact original_A_injective (congrArg Prod.snd h)

/-- **The actual original product relation tensors to zero.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, M=ZMod 2 and
C_2=(V×V)/range(A.prodMap A). Set S=originalComplex:ShortComplex(ModuleCat.{0} ℤ), with S.X_1=0,
S.X_2=S.X_3=ModuleCat.of ℤ (V×V), S.f=0 and S.g=ModuleCat.ofHom(A.prodMap A). Set
F=tensorLeft(ModuleCat.of ℤ M), J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J and
w=[1⊗(g_1,0)]. The symbol H denotes native ShortComplex.homology.

One has \(1_M\otimes(A\times A)=0\).

**Context.** Native tensor product relation distribution identifies the two actual component tensor
maps, both already proved zero under the original Z/2 probe.

Source: derived here.
-/
theorem tensor_product_relation_zero : (A.prodMap A).lTensor M = 0 := by
  apply LinearMap.ext
  intro t
  apply (TensorProduct.prodRight ℤ ℤ M V V).injective
  have h := LinearMap.congr_fun (tensorProductRelation_square (M := M) A A) t
  change TensorProduct.prodRight ℤ ℤ M V V ((A.prodMap A).lTensor M t) =
    ((A.lTensor M).prodMap (A.lTensor M)) (TensorProduct.prodRight ℤ ℤ M V V t) at h
  simp only [tensor_A_zero, LinearMap.prodMap_apply, LinearMap.zero_apply] at h
  simpa only [map_zero] using h

/-- **The original finite product monicity complex is explicit.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, M=ZMod 2 and
C_2=(V×V)/range(A.prodMap A). Set S=originalComplex:ShortComplex(ModuleCat.{0} ℤ), with S.X_1=0,
S.X_2=S.X_3=ModuleCat.of ℤ (V×V), S.f=0 and S.g=ModuleCat.ofHom(A.prodMap A). Set
F=tensorLeft(ModuleCat.of ℤ M), J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J and
w=[1⊗(g_1,0)]. The symbol H denotes native ShortComplex.homology.

The actual complex is \(0\to V\times V\xrightarrow{A\times A}V\times V\).

**Context.** This is the original finite relation coefficient complex, with its actual product
relation map and native zero first map.

Source: derived here.
-/
def originalComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (0 : (0 : ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (V × V))
    (ModuleCat.ofHom (A.prodMap A)) zero_comp

/-- **The original product relation map is monic in the native module category.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, M=ZMod 2 and
C_2=(V×V)/range(A.prodMap A). Set S=originalComplex:ShortComplex(ModuleCat.{0} ℤ), with S.X_1=0,
S.X_2=S.X_3=ModuleCat.of ℤ (V×V), S.f=0 and S.g=ModuleCat.ofHom(A.prodMap A). Set
F=tensorLeft(ModuleCat.of ℤ M), J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J and
w=[1⊗(g_1,0)]. The symbol H denotes native ShortComplex.homology.

The second map of the actual original complex \(0\to V\times V\xrightarrow{A\times A}V\times V\) is
monic.

**Context.** Native monicity is earned from the proved original componentwise relation injectivity,
before any tensor comparison is made.

Source: derived here.
-/
instance originalComplex_mono_g : Mono originalComplex.g :=
  (ModuleCat.mono_iff_injective _).mpr original_product_relation_injective

/-- **The actual original tensor middle object is nonzero.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, M=ZMod 2 and
C_2=(V×V)/range(A.prodMap A). Set S=originalComplex:ShortComplex(ModuleCat.{0} ℤ), with S.X_1=0,
S.X_2=S.X_3=ModuleCat.of ℤ (V×V), S.f=0 and S.g=ModuleCat.ofHom(A.prodMap A). Set
F=tensorLeft(ModuleCat.of ℤ M), J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J and
w=[1⊗(g_1,0)]. The symbol H denotes native ShortComplex.homology.

One has \(M\otimes(V\times V)\ne0\) as a native integer module object.

**Context.** The original tensor class \(1\otimes(g_1,0)\) has a proved nonzero actual quotient
value \(w\); zero of the middle object would kill that value.

Source: derived here.
-/
theorem tensor_middle_not_isZero :
    ¬ IsZero ((tensorLeft (ModuleCat.of ℤ M)).obj originalComplex.X₂) := by
  intro hz
  have h := congrArg (fun f => f ((1 : M) ⊗ₜ[ℤ] (gen1,0))) (hz.eq_of_src (𝟙 _) 0)
  change ((1 : M) ⊗ₜ[ℤ] (gen1,0) : M ⊗[ℤ] (V × V)) = 0 at h
  apply w_nonzero
  exact congrArg (fun t : M ⊗[ℤ] (V × V) => (Submodule.Quotient.mk t : Q₂)) h

/-- **Actual nonflat tensoring destroys original finite product homology vanishing.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, M=ZMod 2 and
C_2=(V×V)/range(A.prodMap A). Set S=originalComplex:ShortComplex(ModuleCat.{0} ℤ), with S.X_1=0,
S.X_2=S.X_3=ModuleCat.of ℤ (V×V), S.f=0 and S.g=ModuleCat.ofHom(A.prodMap A). Set
F=tensorLeft(ModuleCat.of ℤ M), J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J and
w=[1⊗(g_1,0)]. The symbol H denotes native ShortComplex.homology.

One has \(H(0\to V\times V\xrightarrow{A\times A}V\times V)=0\), while its native tensor image under
\(M=\mathbb Z/2\) has nonzero homology.

**Context.** Original product monicity earns the original vanishing; the actual tensor relation zero
and proved nonzero middle object earn its failure under the published native criterion.

Source: derived here.
-/
theorem actual_product_homology_vanishing_lost :
    IsZero originalComplex.homology ∧
      ¬ IsZero (originalComplex.map (tensorLeft (ModuleCat.of ℤ M))).homology := by
  apply MathlibExt.TensorCoefficientQuotient.original_vanishing_tensor_homology_obstruction
    (ModuleCat.of ℤ M) originalComplex rfl
  · exact congrArg ModuleCat.ofHom tensor_product_relation_zero
  · exact tensor_middle_not_isZero

end MathlibExtTest.NonflatProductFiniteRelationHomologyControls
