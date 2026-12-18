/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.CoefficientQuotientNaturality

/-!
# Original source-map transport of the actual tensor coefficient quotient

A source map f:M→M' carries the actual coefficient inclusion image to
the corresponding original image in M' tensor N. Native mapQ gives its
actual quotient transport, and the native tensor quotient charts retain
source naturality. An actual End intertwining equation on f is retained
by the original induced quotient End maps.

Source identities and composition preserve the original quotient values.
No source injectivity, flatness or expected quotient isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vM' vM'' vN

namespace MathlibExt.TensorCoefficientQuotient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {M' : Type vM'} [AddCommGroup M'] [Module R M']
variable {M'' : Type vM''} [AddCommGroup M''] [Module R M'']
variable {N : Type vN} [AddCommGroup N] [Module R N]

/-- **An actual source map preserves the original coefficient inclusion images.**
For \(f:M\to M'\), one has \(J_{M,K}\le(f\otimes1_N)^{-1}(J_{M',K})\).

**Context.** Native tensor interchange sends an actual image witness
to its original tensor source-map image, without an expected range comparison.

Source: derived here. -/
theorem sourceMap_preserves_coefficientRange (f : M →ₗ[R] M') (K : Submodule R N) :
    coefficientRange M K ≤ (coefficientRange M' K).comap (f.rTensor N) := by
  rintro y ⟨x, rfl⟩
  refine ⟨f.rTensor K x, ?_⟩
  have h : (K.subtype.lTensor M').comp (f.rTensor K) =
      (f.rTensor N).comp (K.subtype.lTensor M) := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  exact LinearMap.congr_fun h x

/-- **The actual source map induces the original coefficient-range quotient map.**
The map \(Q_f:(M\otimes N)/J_{M,K}\to(M'\otimes N)/J_{M',K}\)
sends \([x]\) to \([(f\otimes1_N)(x)]\).

**Context.** The source and target denominators are the actual tensor
coefficient images, preserved by the preceding original source square.

Source: derived here. -/
def sourceQuotientMap (f : M →ₗ[R] M') (K : Submodule R N) :
    ((M ⊗[R] N) ⧸ coefficientRange M K) →ₗ[R]
      ((M' ⊗[R] N) ⧸ coefficientRange M' K) :=
  (coefficientRange M K).mapQ (coefficientRange M' K) (f.rTensor N)
    (sourceMap_preserves_coefficientRange f K)

/-- **The actual source quotient transport retains original representatives.**
One has \(Q_f([x])=[(f\otimes1_N)(x)]\).

**Context.** The original coefficient range denominators and native
quotient projections are unchanged, for every actual source tensor value \(x\).

Source: derived here. -/
@[simp] theorem sourceQuotientMap_mk (f : M →ₗ[R] M') (K : Submodule R N) (x : M ⊗[R] N) :
    sourceQuotientMap f K (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f.rTensor N x) := rfl

/-- **The original source map retains naturality of the native tensor quotient charts.**
One has \(c_{M',K}(f\otimes1_{N/K})=Q_f c_{M,K}\).

**Context.** Both charts are the native tensor quotient equivalences;
the original source map acts on their retained pure tensor representatives.

Source: derived here. -/
theorem tensorQuotientChart_source_square (f : M →ₗ[R] M') (K : Submodule R N) :
    (TensorProduct.tensorQuotientEquiv M' K).toLinearMap.comp (f.rTensor (N ⧸ K)) =
      (sourceQuotientMap f K).comp (TensorProduct.tensorQuotientEquiv M K).toLinearMap := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro q
  obtain ⟨n, rfl⟩ := K.mkQ_surjective q
  rfl

/-- **An actual original End square is preserved by source quotient transport.**
If \(fe=e'f\), then \(Q_f\bar e_K=\bar e'_K Q_f\).

**Context.** The actual source map and both original End values are
retained. Native tensor composition and the original source square prove the quotient equality.

Source: derived here. -/
theorem sourceQuotientMap_operator_square (f : M →ₗ[R] M') (e : Module.End R M)
    (e' : Module.End R M') (hf : f.comp e = e'.comp f) (K : Submodule R N) :
    (sourceQuotientMap f K).comp (quotientEnd e K) =
      (quotientEnd e' K).comp (sourceQuotientMap f K) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (coefficientRange M K).mkQ_surjective q
  change Submodule.Quotient.mk (f.rTensor N (e.rTensor N x)) =
    Submodule.Quotient.mk (e'.rTensor N (f.rTensor N x))
  apply congrArg Submodule.Quotient.mk
  have h : (f.rTensor N).comp (e.rTensor N) = (e'.rTensor N).comp (f.rTensor N) := by
    rw [← LinearMap.rTensor_comp, hf, LinearMap.rTensor_comp]
  exact LinearMap.congr_fun h x

/-- **Actual source quotient maps preserve original composition.**
For \(f:M\to M'\), \(g:M'\to M''\), one has \(Q_{gf}=Q_gQ_f\).

**Context.** The original source composition is retained on every
native quotient representative by tensor composition, without a desired comparison premise.

Source: derived here. -/
theorem sourceQuotientMap_comp (f : M →ₗ[R] M') (g : M' →ₗ[R] M'') (K : Submodule R N) :
    sourceQuotientMap (g.comp f) K = (sourceQuotientMap g K).comp (sourceQuotientMap f K) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (coefficientRange M K).mkQ_surjective q
  change Submodule.Quotient.mk ((g.comp f).rTensor N x) = _
  rw [LinearMap.rTensor_comp] <;> rfl

/-- **The actual source identity gives the original coefficient-range quotient identity.**
One has \(Q_{1_M}=1_{(M\otimes N)/J_{M,K}}\).

**Context.** The native tensor identity acts on the original quotient
representatives and leaves the actual coefficient image denominator unchanged.

Source: derived here. -/
@[simp] theorem sourceQuotientMap_id (K : Submodule R N) :
    sourceQuotientMap (LinearMap.id : M →ₗ[R] M) K = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (coefficientRange M K).mkQ_surjective q
  change Submodule.Quotient.mk ((LinearMap.id : M →ₗ[R] M).rTensor N x) = _
  rw [LinearMap.rTensor_id] <;> rfl

end MathlibExt.TensorCoefficientQuotient
