/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
public import Mathlib.Algebra.FiveLemma

/-!
# Bijectivity in a right-exact base-change diagram

Let S be a commutative R-algebra and U→V→W→0, U′→V′→W′→0 right-exact module sequences over R,S.
Suppose the first two vertical comparisons are S-linear equivalences S⊗_R U≅U′ and S⊗_R V≅V′,
and the third is an S-linear map v:S⊗_R W→W′.

If both squares commute, v is bijective. This is the tensor-source form of
`IsBaseChange.of_right_exact`: the unit-coefficient maps supplied by the two equivalences
are base changes, so the third unit-coefficient map is a base change as well. Its native
extension is the specified map v. No flatness hypothesis is needed.
-/

@[expose] public section
set_option autoImplicit false

open scoped TensorProduct

namespace LinearMap

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  {U V W U' V' W' : Type*}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
  [Module R U] [Module R V] [Module R W]
  [Module S U'] [Module S V'] [Module S W']

/-- Let R,S be commutative rings with S an R-algebra. Let a:U→V,q:V→W be R-linear and
a′:U′→V′,q′:V′→W′ S-linear, with im(a)=ker(q), im(a′)=ker(q′) and q,q′ surjective. Given
S-linear equivalences e_U:S⊗_R U≅U′, e_V:S⊗_R V≅V′ and v:S⊗_R W→W′, assume e_V∘(S⊗a)=a′∘e_U and
v∘(S⊗q)=q′∘e_V. Then v is bijective. The modules have their declared carrier universes, and no
flatness hypothesis is imposed on S. The proof applies `IsBaseChange.of_right_exact` to the
unit-coefficient maps and identifies its extension with v. -/
theorem baseChange_rightExact_bijective
    (a : U →ₗ[R] V) (q : V →ₗ[R] W) (a' : U' →ₗ[S] V') (q' : V' →ₗ[S] W')
    (v : S ⊗[R] W →ₗ[S] W') (eU : S ⊗[R] U ≃ₗ[S] U') (eV : S ⊗[R] V ≃ₗ[S] V')
    (h₁ : eV.toLinearMap.comp (a.baseChange S) = a'.comp eU.toLinearMap)
    (h₂ : v.comp (q.baseChange S) = q'.comp eV.toLinearMap)
    (hA : Function.Exact a q) (hq : Function.Surjective q)
    (hB : Function.Exact a' q') (hq' : Function.Surjective q') : Function.Bijective v := by
  letI : Module R U' := Module.compHom U' (algebraMap R S)
  letI : Module R V' := Module.compHom V' (algebraMap R S)
  letI : Module R W' := Module.compHom W' (algebraMap R S)
  letI : IsScalarTower R S U' := IsScalarTower.of_compHom R S U'
  letI : IsScalarTower R S V' := IsScalarTower.of_compHom R S V'
  letI : IsScalarTower R S W' := IsScalarTower.of_compHom R S W'
  let hU : U →ₗ[R] U' :=
    (eU.toLinearMap.restrictScalars R).comp (TensorProduct.mk R S U 1)
  let hV : V →ₗ[R] V' :=
    (eV.toLinearMap.restrictScalars R).comp (TensorProduct.mk R S V 1)
  let hW : W →ₗ[R] W' :=
    (v.restrictScalars R).comp (TensorProduct.mk R S W 1)
  have c₁ : hV.comp a = (a'.restrictScalars R).comp hU := by
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun h₁ ((1 : S) ⊗ₜ[R] x)
    change eV ((1 : S) ⊗ₜ[R] a x) = a' (eU ((1 : S) ⊗ₜ[R] x)) at h
    exact h
  have c₂ : hW.comp q = (q'.restrictScalars R).comp hV := by
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun h₂ ((1 : S) ⊗ₜ[R] x)
    change v ((1 : S) ⊗ₜ[R] q x) = q' (eV ((1 : S) ⊗ₜ[R] x)) at h
    exact h
  have bU : IsBaseChange S hU := IsBaseChange.of_equiv eU (fun _ => rfl)
  have bV : IsBaseChange S hV := IsBaseChange.of_equiv eV (fun _ => rfl)
  have bW : IsBaseChange S hW :=
    IsBaseChange.of_right_exact S hU hV hW c₁ c₂ bU bV hA hq hB hq'
  have he : bW.equiv.toLinearMap = v := by
    apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext'
    intro s x
    change bW.equiv (s ⊗ₜ[R] x) = v (s ⊗ₜ[R] x)
    rw [IsBaseChange.equiv_tmul]
    change s • v ((1 : S) ⊗ₜ[R] x) = v (s ⊗ₜ[R] x)
    rw [← v.map_smul]
    congr 1
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← he]
  exact bW.equiv.bijective

end LinearMap
