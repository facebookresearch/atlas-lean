/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.OneSidedCoefficientHomology
public import MathlibExtTest.CategoryTheory.Abelian.NonsplitIntegralHomTensorBoundary
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Actual upper and lower homology under nonflat modular tensor

The original integer map is multiplication by four. The actual upper native short
complex `ℤ →₄ ℤ → 0` has homology `cokernel(4)`, and modular tensor preserves its
cokernel endpoint. The lower native short complex `0 → ℤ →₄ ℤ` is exact before
tensoring and has nonzero homology afterward. These are the actual zero-map
endpoint configurations underlying the smart endpoint transport theorems; the
same nonflat coefficient functor satisfies the upper condition and fails the
lower conclusion. No projectivity or flatness of `(ZMod 4)²` is assumed.

Source: native short-complex homology data, the reviewed actual integral map and
its zero modular tensor image, native tensor colimit preservation, and native
kernel/cokernel endpoint preservation.
-/

@[expose] public section

namespace CategoryTheory.NonsplitOneSidedTensorHomology

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open NonsplitIntegralHomTensorBoundary
open scoped ZeroObject

/-- **Actual upper endpoint presentation.**
In `ModuleCat.{0} ℤ`, with native `U=ℤ` and original `i(x)=4x`, the upper native
short complex is
\[
  S^+=(\mathbb Z\xrightarrow4\mathbb Z\to0).
\]
Its ordinary homology is the actual cokernel of the original integral map.

Source: native `ShortComplex.mk` and the original reviewed integer morphism. -/
noncomputable def upperPresentation : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk fourEmbedding (0 : U ⟶ 0) Limits.comp_zero

/-- **Actual lower endpoint presentation.**
In the same integer module category, with the same original `i(x)=4x`, the lower
native short complex is
\[
  S^-=(0\to\mathbb Z\xrightarrow4\mathbb Z).
\]
The original integral monomorphism makes this lower complex exact.

Source: native zero first map and the original reviewed integer embedding. -/
noncomputable def lowerPresentation : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (0 : 0 ⟶ U) fourEmbedding Limits.zero_comp

/-- **Ordinary homology of the actual upper integer endpoint.**
For the original `S⁺=(ℤ →₄ ℤ → 0)` in `ModuleCat ℤ`,
\[
  H(S^+)\cong\operatorname{coker}(4).
\]
This is the native cokernel of the original map, not a supplied modular model.

Source: native `HomologyData.ofHasCokernel` for the actual zero outgoing map. -/
noncomputable def upperPresentationCokernelIso :
    upperPresentation.homology ≅ cokernel fourEmbedding :=
  (ShortComplex.HomologyData.ofHasCokernel upperPresentation (by rfl)).left.homologyIso

/-- **Actual lower integer endpoint is exact.**
For the original `S⁻=(0 → ℤ →₄ ℤ)`,
\[
  \operatorname{Exact}(S^-).
\]
The proof uses only the actual nonzero integer multiplication monomorphism.

Source: native `ShortComplex.exact_iff_mono` and the reviewed integral monicity. -/
lemma lowerPresentation_exact : lowerPresentation.Exact := by
  apply (ShortComplex.exact_iff_mono lowerPresentation (by rfl)).2
  change Mono fourEmbedding
  infer_instance

/-- **Actual lower integer homology is zero.**
For the original `S⁻=(0 → ℤ →₄ ℤ)`,
\[
  H(S^-)=0.
\]

Source: native exactness/homology-zero equivalence and the earned exact lower endpoint. -/
lemma lowerPresentation_homology_isZero : IsZero lowerPresentation.homology :=
  (ShortComplex.exact_iff_isZero_homology lowerPresentation).1 lowerPresentation_exact

/-- **The actual modular upper endpoint has native coefficient value.**
For the original `S⁺`, native tensor functor `F = tensorRight T`, and actual
`T=(ZMod 4)²`,
\[
  H(FS^+)\cong\mathbb Z\otimes T\cong T.
\]
The first tensor differential is zero because the original integer four kills `T`.

Source: native zero-differential homology data and the native tensor-unit chart. -/
noncomputable def upperTensorValueIso :
    (upperPresentation.map (tensorRight T)).homology ≅ T :=
  (ShortComplex.HomologyData.ofZeros (upperPresentation.map (tensorRight T))
    tensor_fourEmbedding_zero (by simp)).left.homologyIso ≪≫ λ_ T

/-- **The actual modular lower endpoint has the same nonzero coefficient value.**
For the original `S⁻`, native `F = tensorRight T`, and `T=(ZMod 4)²`,
\[
  H(FS^-)\cong\mathbb Z\otimes T\cong T.
\]
Both actual tensor short-complex maps are zero, although the original lower complex was exact.

Source: native homology data for the actual two zero maps and native unit isomorphism. -/
noncomputable def lowerTensorValueIso :
    (lowerPresentation.map (tensorRight T)).homology ≅ T :=
  (ShortComplex.HomologyData.ofZeros (lowerPresentation.map (tensorRight T))
    (by simp) tensor_fourEmbedding_zero).left.homologyIso ≪≫ λ_ T

/-- **The right-exact tensor functor preserves the actual upper homology endpoint.**
For original `S⁺=(ℤ →₄ ℤ → 0)`, actual `T=(ZMod 4)²`, and native
`F = tensorRight T`, the canonical comparison is
\[
  H(FS^+)\cong F(H(S^+)).
\]
No flatness of `T` or preservation of the kernel of four is an input.

Source: native tensor colimit preservation and the zero-outgoing-map homology constructor. -/
noncomputable def upperTensorCanonicalHomologyIso :
    (upperPresentation.map (tensorRight T)).homology ≅
      (tensorRight T).obj upperPresentation.homology := by
  letI := (tensorRight T).preservesLeftHomology_of_zero_g upperPresentation (by rfl)
  exact upperPresentation.mapHomologyIso (tensorRight T)

/-- **Actual tensor/cokernel model computation through upper homology.**
For the original integral four map and actual nonflat modular coefficient
`T=(ZMod 4)²`, the earned model comparison is
\[
  \operatorname{coker}(4)\otimes T\cong T.
\]
It is built from native upper homology and cokernel preservation, not supplied as a premise.

Source: the actual upper homology/cokernel chart, canonical tensor endpoint comparison,
and native tensor-unit value chart. -/
noncomputable def tensorIntegralCokernelIso : (tensorRight T).obj (cokernel fourEmbedding) ≅ T :=
  (tensorRight T).mapIso upperPresentationCokernelIso.symm ≪≫
    upperTensorCanonicalHomologyIso.symm ≪≫ upperTensorValueIso

/-- **The actual mapped lower homology has a nonzero element.**
For the original exact integer `S⁻`, actual tensor coefficient `T=(ZMod 4)²`,
\[
  \exists z\in H(FS^-),\qquad z\ne0.
\]
The element is the native inverse model image of the original coefficient vector `(1,0)`.

Source: the actual lower tensor value isomorphism and native inverse cancellation. -/
lemma lowerTensorHomology_nonzero :
    ∃ z : (lowerPresentation.map (tensorRight T)).homology, z ≠ 0 := by
  let e := lowerTensorValueIso
  refine ⟨e.inv ((1, 0) : ZMod 4 × ZMod 4), ?_⟩
  intro hz
  have hc : e.hom (e.inv ((1, 0) : ZMod 4 × ZMod 4)) = ((1, 0) : ZMod 4 × ZMod 4) :=
    congrArg (fun f : T ⟶ T ↦ f ((1, 0) : ZMod 4 × ZMod 4)) e.inv_hom_id
  have he : ((1, 0) : ZMod 4 × ZMod 4) = 0 := by
    rw [← hc, hz]
    exact map_zero e.hom.hom
  exact (by decide : ((1, 0) : ZMod 4 × ZMod 4) ≠ 0) he

/-- **The original exact lower endpoint becomes nonexact under this tensor functor.**
For original `S⁻=(0 → ℤ →₄ ℤ)`, actual `T=(ZMod 4)²`, and native tensor `F`,
\[
  \operatorname{Exact}(S^-),\qquad\neg\operatorname{Exact}(FS^-).
\]
Thus the upper cokernel comparison does not grant unrestricted homology preservation.

Source: the actual lower mapped nonzero homology and native exactness/homology equivalence. -/
lemma lowerTensorPresentation_not_exact :
    ¬ (lowerPresentation.map (tensorRight T)).Exact := by
  intro h
  have hz := (ShortComplex.exact_iff_isZero_homology _).1 h
  have hT : IsZero T := hz.of_iso lowerTensorValueIso.symm
  have he : ((1, 0) : ZMod 4 × ZMod 4) = 0 :=
    congrArg (fun f : T ⟶ T ↦ f ((1, 0) : ZMod 4 × ZMod 4)) (hT.eq_of_src (𝟙 T) 0)
  exact (by decide : ((1, 0) : ZMod 4 × ZMod 4) ≠ 0) he

end CategoryTheory.NonsplitOneSidedTensorHomology
