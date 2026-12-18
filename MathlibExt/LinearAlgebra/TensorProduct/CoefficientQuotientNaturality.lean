/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.CoefficientQuotientIntertwining

/-!
# Actual coefficient-reduction naturality of the original quotient End model

A coefficient map u:N→N' carrying K into K' carries the actual tensor
coefficient inclusion image into its target image. It therefore induces
the native quotient map on the original tensor image quotients. The two
native tensor quotient charts retain the original coefficient-reduction
square, and the actual quotient maps commute with every original End value.

Coefficient identities and composition retain their original order and
representatives; no flatness or expected quotient comparison is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vN vN' vN''

namespace MathlibExt.TensorCoefficientQuotient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {N : Type vN} [AddCommGroup N] [Module R N]
variable {N' : Type vN'} [AddCommGroup N'] [Module R N']
variable {N'' : Type vN''} [AddCommGroup N''] [Module R N'']

/-- **An actual coefficient map preserves the original tensor inclusion images.**
For \(u:N\to N'\), \(u(K)\subseteq K'\), one has
\(J_K\le(1_M\otimes u)^{-1}(J_{K'})\).

**Context.** The map on the actual coefficient submodule is the
native restriction of \(u\), and its original tensor image gives the target range witness.

Source: derived here. -/
theorem coefficientMap_preserves_coefficientRange (K : Submodule R N) (K' : Submodule R N')
    (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    coefficientRange M K ≤ (coefficientRange M K').comap (u.lTensor M) := by
  let uK : K →ₗ[R] K' := (u.domRestrict K).codRestrict K' (fun x => hu x.property)
  rintro y ⟨x, rfl⟩
  refine ⟨uK.lTensor M x, ?_⟩
  have h : (K'.subtype.lTensor M).comp (uK.lTensor M) =
      (u.lTensor M).comp (K.subtype.lTensor M) := by
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
    rfl
  exact LinearMap.congr_fun h x

/-- **The actual coefficient map induces the original tensor range-quotient map.**
The native map \(Q_u:(M\otimes N)/J_K\to(M\otimes N')/J_{K'}\)
sends \([x]\) to \([(1_M\otimes u)(x)]\).

**Context.** The original coefficient inclusion images and the
proved range-preservation square supply native mapQ; no desired quotient map is assumed.

Source: derived here. -/
def coefficientQuotientMap (K : Submodule R N) (K' : Submodule R N')
    (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    ((M ⊗[R] N) ⧸ coefficientRange M K) →ₗ[R]
      ((M ⊗[R] N') ⧸ coefficientRange M K') :=
  (coefficientRange M K).mapQ (coefficientRange M K') (u.lTensor M)
    (coefficientMap_preserves_coefficientRange K K' u hu)

/-- **The actual coefficient quotient map retains each tensor representative.**
One has \(Q_u([x])=[(1_M\otimes u)(x)]\) for every original \(x\).

**Context.** The source and target denominators are the original
coefficient inclusion images and their actual native quotient projections.

Source: derived here. -/
@[simp] theorem coefficientQuotientMap_mk (K : Submodule R N) (K' : Submodule R N')
    (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) (x : M ⊗[R] N) :
    coefficientQuotientMap K K' u hu (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (u.lTensor M x) := rfl

/-- **The native tensor quotient charts retain actual coefficient-reduction naturality.**
For the original \(\bar u:N/K\to N'/K'\), one has
\(c_{K'}(1_M\otimes\bar u)=Q_u c_K\).

**Context.** Both charts are the existing native tensor quotient
equivalences; pure tensor quotient representatives retain the original coefficient map \(u\).

Source: derived here. -/
theorem tensorQuotientChart_coefficient_square (K : Submodule R N) (K' : Submodule R N')
    (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    (TensorProduct.tensorQuotientEquiv M K').toLinearMap.comp ((K.mapQ K' u hu).lTensor M) =
      (coefficientQuotientMap K K' u hu).comp
        (TensorProduct.tensorQuotientEquiv M K).toLinearMap := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro q
  obtain ⟨n, rfl⟩ := K.mkQ_surjective q
  rfl

/-- **The actual original quotient coefficient map commutes with the original End action.**
One has \(Q_u\bar e_K=\bar e_{K'}Q_u\).

**Context.** The original End acts on the first tensor factor and
the coefficient map on the second. Native interchange proves this actual quotient square.

Source: derived here. -/
theorem coefficientQuotientMap_operator_square (e : Module.End R M)
    (K : Submodule R N) (K' : Submodule R N') (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    (coefficientQuotientMap K K' u hu).comp (quotientEnd e K) =
      (quotientEnd e K').comp (coefficientQuotientMap K K' u hu) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (coefficientRange M K).mkQ_surjective q
  change Submodule.Quotient.mk (u.lTensor M (e.rTensor N x)) =
    Submodule.Quotient.mk (e.rTensor N' (u.lTensor M x))
  apply congrArg Submodule.Quotient.mk
  have h : (u.lTensor M).comp (e.rTensor N) = (e.rTensor N').comp (u.lTensor M) := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  exact LinearMap.congr_fun h x

/-- **Actual coefficient quotient maps preserve original composition.**
For \(u(K)\subseteq K'\), \(v(K')\subseteq K''\), one has \(Q_{vu}=Q_vQ_u\).

**Context.** The original native coefficient maps and quotient
representatives retain the coefficient composition order, using native tensor composition.

Source: derived here. -/
theorem coefficientQuotientMap_comp (K : Submodule R N) (K' : Submodule R N')
    (K'' : Submodule R N'') (u : N →ₗ[R] N') (v : N' →ₗ[R] N'')
    (hu : K ≤ K'.comap u) (hv : K' ≤ K''.comap v) :
    coefficientQuotientMap K K'' (v.comp u) (hu.trans (Submodule.comap_mono hv)) =
      (coefficientQuotientMap K' K'' v hv).comp (coefficientQuotientMap K K' u hu) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (coefficientRange M K).mkQ_surjective q
  change Submodule.Quotient.mk ((v.comp u).lTensor M x) = _
  rw [LinearMap.lTensor_comp] <;> rfl

/-- **The actual identity coefficient map gives the original quotient identity.**
One has \(Q_{1_N}=1_{(M\otimes N)/J_K}\).

**Context.** The native tensor identity acts on each original
quotient representative, with the actual source denominator unchanged.

Source: derived here. -/
@[simp] theorem coefficientQuotientMap_id (K : Submodule R N) :
    coefficientQuotientMap (M := M) K K LinearMap.id (by rw [Submodule.comap_id]) =
      LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (coefficientRange M K).mkQ_surjective q
  change Submodule.Quotient.mk ((LinearMap.id : N →ₗ[R] N).lTensor M x) = _
  rw [LinearMap.lTensor_id] <;> rfl

end MathlibExt.TensorCoefficientQuotient
