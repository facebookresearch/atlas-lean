/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change of a module over an algebra

For a field extension, or more generally a commutative `k`-algebra `K`, a `k`-algebra `A` and an
`A`-module `S` over `k`, the `K`-module `K ⊗[k] S` is a module over the `K`-algebra `K ⊗[k] A`,
with `(c ⊗ a) • (c' ⊗ x) = c c' ⊗ a x`.

* `TensorProduct.baseChangeAlgHom k K A S : K ⊗[k] A →ₐ[K] Module.End K (K ⊗[k] S)`, the action;
* `TensorProduct.BaseChange.instModule`, a scoped instance: the module structure it defines;
* `TensorProduct.BaseChange.tmul_smul_tmul`: the formula above;
* `TensorProduct.BaseChange.span_one_tmul`: the elements `1 ⊗ a`, `a` in a spanning set of `A`,
  span `K ⊗[k] A` over `K`.

The instance is scoped, as it would otherwise overlap other module structures on tensor products
when `A` is `k` or `K`.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace TensorProduct

variable (k K A S : Type*) [CommRing k] [CommRing K] [Algebra k K] [Ring A] [Algebra k A]
  [AddCommGroup S] [Module A S] [Module k S] [IsScalarTower k A S]

/-- The action of `K ⊗[k] A` on `K ⊗[k] S`: `c ⊗ a` acts as `c` times the base change of the action
of `a` on `S`. -/
noncomputable def baseChangeAlgHom : K ⊗[k] A →ₐ[K] Module.End K (K ⊗[k] S) :=
  Algebra.TensorProduct.lift (Algebra.ofId K (Module.End K (K ⊗[k] S)))
    ((Module.End.baseChangeHom k K S).comp (Algebra.lsmul k k S))
    fun c _ => Algebra.commute_algebraMap_left c _

theorem baseChangeAlgHom_tmul (c : K) (a : A) (c' : K) (x : S) :
    baseChangeAlgHom k K A S (c ⊗ₜ a) (c' ⊗ₜ x) = (c * c') ⊗ₜ (a • x) := by
  rw [baseChangeAlgHom]
  erw [Algebra.TensorProduct.lift_tmul]
  rw [mul_apply_eq_comp, AlgHom.comp_apply, Algebra.ofId_apply, Module.algebraMap_end_apply]
  change c • LinearMap.baseChange K (Algebra.lsmul k k S a) (c' ⊗ₜ[k] x) = _
  rw [LinearMap.baseChange_tmul, Algebra.lsmul_coe, TensorProduct.smul_tmul', smul_eq_mul]

namespace BaseChange

/-- The module structure of `K ⊗[k] S` over `K ⊗[k] A`, through `baseChangeAlgHom`. -/
noncomputable scoped instance instModule :
    @Module (K ⊗[k] A) (K ⊗[k] S) Ring.toSemiring TensorProduct.addCommMonoid :=
  Module.compHom _ (baseChangeAlgHom k K A S).toRingHom

theorem smul_def (u : K ⊗[k] A) (m : K ⊗[k] S) : u • m = baseChangeAlgHom k K A S u m := rfl

/-- `(c ⊗ a) • (c' ⊗ x) = c c' ⊗ a x`. -/
@[simp]
theorem tmul_smul_tmul (c : K) (a : A) (c' : K) (x : S) :
    (c ⊗ₜ[k] a) • (c' ⊗ₜ[k] x : K ⊗[k] S) = (c * c') ⊗ₜ (a • x) :=
  baseChangeAlgHom_tmul k K A S c a c' x

/-- The action of `K ⊗[k] A` on `K ⊗[k] S` is `K`-linear. -/
scoped instance instIsScalarTower : IsScalarTower K (K ⊗[k] A) (K ⊗[k] S) :=
  ⟨fun c u m => by
    rw [smul_def, smul_def, map_smul, LinearMap.smul_apply]⟩

/-- The elements `1 ⊗ a`, for `a` in a subset `X` spanning `A` over `k`, span `K ⊗[k] A` over
`K`. -/
theorem span_one_tmul {X : Set A} (hX : Submodule.span k X = ⊤) :
    Submodule.span K ((fun a => (1 : K) ⊗ₜ[k] a) '' X) = ⊤ := by
  rw [eq_top_iff]
  rintro u -
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => exact add_mem hu hv
  | tmul c a =>
    have ha : a ∈ Submodule.span k X := hX ▸ Submodule.mem_top
    have : (1 : K) ⊗ₜ[k] a ∈ Submodule.span K ((fun a => (1 : K) ⊗ₜ[k] a) '' X) := by
      induction ha using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [TensorProduct.tmul_smul, ← algebraMap_smul K r]
        exact Submodule.smul_mem _ _ hx
    have hc : c ⊗ₜ[k] a = c • ((1 : K) ⊗ₜ[k] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc]
    exact Submodule.smul_mem _ c this

end BaseChange

end TensorProduct
