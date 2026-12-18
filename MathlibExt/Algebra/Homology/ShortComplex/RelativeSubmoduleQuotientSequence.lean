/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SubmoduleFactorKernelSequenceMaps
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The concrete relative quotient in a nested-submodule sequence

For `P ≤ Q`, the concrete relative object `Q/(P.comap Q.subtype)` identifies
with the actual kernel of `M/P → M/Q`. The identification is a composite of
native quotient equivalence and the native first isomorphism theorem. Its
inclusion reads an original `q ∈ Q` as the class of `q` in `M/P`.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR v

namespace Submodule

variable {R : Type uR} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {P Q : Submodule R M}

/-- **The concrete relative quotient identifies with the original factor kernel.**
The first isomorphism theorem is applied to the original restriction of
`M → M/P` to `Q`. Its kernel and range are computed, not assumed.

Source: derived here.
-/
def relativeQuotientKernelEquiv (h : P ≤ Q) :
    (Q ⧸ P.comap Q.subtype) ≃ₗ[R] factorKernel h := by
  let f : Q →ₗ[R] M ⧸ P := P.mkQ.comp Q.subtype
  have hk : P.comap Q.subtype = LinearMap.ker f := by
    dsimp [f]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hr : LinearMap.range f = factorKernel h := by
    dsimp [f]
    rw [LinearMap.range_comp, Submodule.range_subtype, factorKernel_eq_image]
  exact (Submodule.quotEquivOfEq _ _ hk) ≪≫ₗ f.quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _ hr

/-- **The earned relative-kernel equivalence retains the original representative.**
The native first isomorphism theorem and equality equivalences do not change
the ambient quotient value.

Source: derived here.
-/
@[simp]
theorem relativeQuotientKernelEquiv_mk (h : P ≤ Q) (q : Q) :
    (relativeQuotientKernelEquiv h ((P.comap Q.subtype).mkQ q) : M ⧸ P) =
      P.mkQ (q : M) :=
  rfl

/-- **The actual relative quotient includes into the original middle quotient.**
This is the native kernel inclusion composed with the earned equivalence.
It introduces no new general lift or quotient-map construction.

Source: derived here.
-/
def relativeQuotientInclusion (h : P ≤ Q) : (Q ⧸ P.comap Q.subtype) →ₗ[R] M ⧸ P :=
  (factorKernel h).subtype.comp (relativeQuotientKernelEquiv h).toLinearMap

/-- **The relative inclusion reads `q` as its original class modulo `P`.**
This fixes the concrete first map used in the short exact sequence.

Source: derived here.
-/
@[simp]
theorem relativeQuotientInclusion_mk (h : P ≤ Q) (q : Q) :
    relativeQuotientInclusion h ((P.comap Q.subtype).mkQ q) = P.mkQ (q : M) :=
  rfl

/-- **The relative inclusion is injective under the original kernel reader.**
The proof uses injectivity of the earned equivalence and of subtype inclusion.

Source: derived here.
-/
theorem relativeQuotientInclusion_injective (h : P ≤ Q) :
    Function.Injective (relativeQuotientInclusion h) := by
  intro x y hxy
  apply (relativeQuotientKernelEquiv h).injective
  apply Subtype.ext
  exact hxy

/-- **Every original zero of the final quotient factor comes from the relative quotient.**
The inverse of the earned equivalence lifts the literal kernel element.
No predicted primitive or lift is supplied as a hypothesis.

Source: derived here.
-/
theorem relativeQuotientInclusion_exists (h : P ≤ Q) (x : M ⧸ P)
    (hx : Submodule.factor h x = 0) :
    ∃ y : Q ⧸ P.comap Q.subtype, relativeQuotientInclusion h y = x := by
  let k : factorKernel h := ⟨x, hx⟩
  refine ⟨(relativeQuotientKernelEquiv h).symm k, ?_⟩
  change ((relativeQuotientKernelEquiv h
    ((relativeQuotientKernelEquiv h).symm k)) : M ⧸ P) = x
  rw [LinearEquiv.apply_symm_apply]
  rfl

end Submodule

namespace CategoryTheory.ShortComplex

open CategoryTheory.Limits

variable {R : Type uR} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {P Q : Submodule R M}

/-- **Nested submodules give the concrete relative quotient short complex.**
The middle and last objects are `M/P` and `M/Q`; its first object is the
actual relative quotient of `Q` by the restricted smaller submodule.

Source: derived here.
-/
def relativeSubmoduleRow (h : P ≤ Q) : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.moduleCatMk (Submodule.relativeQuotientInclusion h)
    (Submodule.factor h) (by
      apply LinearMap.ext
      intro q
      exact (Submodule.relativeQuotientKernelEquiv h q).property)

/-- **The concrete relative quotient row is short exact from `P ≤ Q` alone.**
Its first injectivity and exact middle lift are earned from the native first
isomorphism theorem; its final surjectivity is native factor surjectivity.

Source: derived here.
-/
theorem relativeSubmoduleRow_shortExact (h : P ≤ Q) :
    (relativeSubmoduleRow h).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx =>
    Submodule.relativeQuotientInclusion_exists h x hx
  mono_f := (ModuleCat.mono_iff_injective _).mpr
    (Submodule.relativeQuotientInclusion_injective h)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.factor_surjective h)

/-- **The concrete relative row is isomorphic to the actual native kernel row.**
Only the first endpoint changes, by the earned equivalence. The middle and
last maps are identities on the original quotients.

Source: derived here.
-/
def relativeSubmoduleRowIso (h : P ≤ Q) :
    relativeSubmoduleRow h ≅ submoduleFactorRow h where
  hom :=
    { τ₁ := ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).toLinearMap
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro q
        rfl
      comm₂₃ := by simp only [Category.id_comp, Category.comp_id] }
  inv :=
    { τ₁ := ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).symm.toLinearMap
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro k
        change (Submodule.relativeQuotientKernelEquiv h
          ((Submodule.relativeQuotientKernelEquiv h).symm k) : M ⧸ P) = (k : M ⧸ P)
        rw [LinearEquiv.apply_symm_apply]
      comm₂₃ := by simp only [Category.id_comp, Category.comp_id] }
  hom_inv_id := by
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      exact (Submodule.relativeQuotientKernelEquiv h).symm_apply_apply q
    · simp only [Category.comp_id]
    · simp only [Category.comp_id]
  inv_hom_id := by
    apply ShortComplex.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro k
      exact (Submodule.relativeQuotientKernelEquiv h).apply_symm_apply k
    · simp only [Category.comp_id]
    · simp only [Category.comp_id]

end CategoryTheory.ShortComplex
