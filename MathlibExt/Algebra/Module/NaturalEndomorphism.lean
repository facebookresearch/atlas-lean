/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Natural endomorphisms of modules are central scalars

Let `A` be a semiring and `η` a family of `A`-linear endomorphisms `η M : M →ₗ[A] M`, one for each
`A`-module `M` in a fixed universe. Then `η` is natural (it commutes with every `A`-linear map)
if and only if there is a unique central element `z` of `A` with `η M x = z • x` for all `M` and
`x`. The element is `z = η A 1`; naturality against `a ↦ a • x` gives the formula, and linearity
of `η A` gives centrality.
-/

@[expose] public section

universe u

namespace Module

/-- A family of linear endomorphisms of all `A`-modules is natural if and only if it is
multiplication by a unique central element of `A`. -/
theorem natural_endomorphism_iff_existsUnique_central_smul
    {A : Type u} [Semiring A]
    (η : ∀ (M : Type u) [AddCommMonoid M] [Module A M], M →ₗ[A] M) :
    (∀ (M N : Type u) [AddCommMonoid M] [AddCommMonoid N]
        [Module A M] [Module A N] (f : M →ₗ[A] N),
        f.comp (η M) = (η N).comp f) ↔
      ∃! z : A,
        (∀ a : A, z * a = a * z) ∧
          ∀ (M : Type u) [AddCommMonoid M] [Module A M] (x : M),
            η M x = z • x := by
  constructor
  · intro hη
    let z : A := η A 1
    have hformula :
        ∀ (M : Type u) [AddCommMonoid M] [Module A M] (x : M),
          η M x = z • x := by
      intro M _ _ x
      let f : A →ₗ[A] M :=
        { toFun := fun a => a • x
          map_add' := by
            intro a b
            exact add_smul a b x
          map_smul' := by
            intro a b
            exact mul_smul a b x }
      have h :=
        congrArg (fun g : A →ₗ[A] M => g 1) (hη A M f)
      change f (η A 1) = η M (f 1) at h
      simpa [f, z] using h.symm
    have hcentral : ∀ a : A, z * a = a * z := by
      intro a
      have hform := hformula A a
      change η A a = z * a at hform
      have hlin := (η A).map_smul a (1 : A)
      change η A (a * 1) = a * η A 1 at hlin
      calc
        z * a = η A a := hform.symm
        _ = a * η A 1 := by simpa using hlin
        _ = a * z := by rfl
    refine ⟨z, ⟨hcentral, hformula⟩, ?_⟩
    intro y hy
    have hy1 := hy.2 A (1 : A)
    change η A 1 = y * 1 at hy1
    simpa [z] using hy1.symm
  · rintro ⟨z, hz, _⟩
    intro M N _ _ _ _ f
    apply LinearMap.ext
    intro x
    change f (η M x) = η N (f x)
    rw [hz.2 M x, hz.2 N (f x)]
    exact f.map_smul z x
end Module
