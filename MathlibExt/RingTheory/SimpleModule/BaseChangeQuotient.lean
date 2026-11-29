/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.TensorProduct.BaseChangeModule
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Artinian.Module

/-!
# Simple modules over an extension of scalars are quotients of base changes

For a field extension `K/k` and a `k`-algebra `A`, an `A`-module `W` with a commuting `K`-vector
space structure is a module over `K ⊗[k] A`, with `(c ⊗ a) • w = c • a • w`.

* `TensorProduct.lsmulAlgHom k K A W : K ⊗[k] A →ₐ[K] Module.End K W`, the action;
* `TensorProduct.BaseChange.instModuleOfSMulCommClass`, a scoped instance: the module structure it
  defines, with `TensorProduct.BaseChange.tmul_smul`;
* `IsSimpleModule.exists_isSimpleModule_baseChange_surjective`: for a finite extension `K/k`, a
  simple `K ⊗[k] A`-module `W` of finite dimension over `K` is a quotient of `K ⊗[k] V` for a
  simple `A`-submodule `V` of `W`.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Lemma 2.2.5, p. 28.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace TensorProduct

variable (k K A W : Type*) [CommRing k] [CommRing K] [Algebra k K] [Ring A] [Algebra k A]
  [AddCommGroup W] [Module k W] [Module K W] [Module A W] [IsScalarTower k K W]
  [IsScalarTower k A W] [SMulCommClass A K W]

/-- The action of `K ⊗[k] A` on an `A`-module `W` with a commuting `K`-structure: `c ⊗ a` acts
as `w ↦ c • a • w`. -/
noncomputable def lsmulAlgHom : K ⊗[k] A →ₐ[K] Module.End K W :=
  Algebra.TensorProduct.lift (Algebra.ofId K (Module.End K W)) (Algebra.lsmul k K W)
    fun c _ => Algebra.commute_algebraMap_left c _

theorem lsmulAlgHom_tmul (c : K) (a : A) (w : W) :
    lsmulAlgHom k K A W (c ⊗ₜ a) w = c • a • w := by
  rw [lsmulAlgHom]
  erw [Algebra.TensorProduct.lift_tmul]
  change (algebraMap K (Module.End K W) c) ((Algebra.lsmul k K W a) w) = _
  rw [Module.algebraMap_end_apply]
  rfl

namespace BaseChange

/-- The module structure of an `A`-module `W` with a commuting `K`-structure over `K ⊗[k] A`,
through `lsmulAlgHom`. -/
noncomputable scoped instance instModuleOfSMulCommClass :
    @Module (K ⊗[k] A) W Ring.toSemiring AddCommGroup.toAddCommMonoid :=
  Module.compHom _ (lsmulAlgHom k K A W).toRingHom

theorem smul_def_of_smulCommClass (u : K ⊗[k] A) (w : W) : u • w = lsmulAlgHom k K A W u w :=
  rfl

/-- `(c ⊗ a) • w = c • a • w`. -/
@[simp]
theorem tmul_smul (c : K) (a : A) (w : W) : (c ⊗ₜ[k] a) • w = c • a • w :=
  lsmulAlgHom_tmul k K A W c a w

end BaseChange

end TensorProduct

open TensorProduct TensorProduct.BaseChange

/-- **Every simple module over an extension of scalars is a quotient of the base change of a
simple module.** Let `K/k` be a finite field extension, `A` a `k`-algebra, and `W` an `A`-module
with a commuting `K`-vector space structure of finite dimension over `K`, simple as a module over
`K ⊗[k] A`. Then there are a simple `A`-submodule `V` of `W` and a surjective `K ⊗[k] A`-linear
map `K ⊗[k] V → W`; in particular `W` occurs as a composition factor of `K ⊗[k] V`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Lemma 2.2.5, p. 28. -/
theorem IsSimpleModule.exists_isSimpleModule_baseChange_surjective (k K : Type*) {A W : Type*}
    [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [Ring A] [Algebra k A]
    [AddCommGroup W] [Module k W] [Module K W] [Module A W] [IsScalarTower k K W]
    [IsScalarTower k A W] [SMulCommClass A K W] [FiniteDimensional K W]
    [IsSimpleModule (K ⊗[k] A) W] :
    ∃ (V : Submodule A W) (f : K ⊗[k] V →ₗ[K ⊗[k] A] W),
      IsSimpleModule A V ∧ Function.Surjective f := by
  have : Module.Finite k W := Module.Finite.trans K W
  have : IsArtinian A W := isArtinian_of_tower k inferInstance
  have hW : Nontrivial W := IsSimpleModule.nontrivial (K ⊗[k] A) W
  obtain ⟨V, hV, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule A W)).resolve_left top_ne_bot
  have hVs : IsSimpleModule A V := isSimpleModule_iff_isAtom.2 hV
  -- the map `c ⊗ v ↦ c • v`
  let g₀ : K →ₗ[k] V →ₗ[k] W := LinearMap.mk₂ k (fun c (v : V) => c • (v : W))
    (fun c c' v => add_smul c c' _) (fun r c v => smul_assoc r c (v : W))
    (fun c v v' => by simp [smul_add]) (fun r c v => by
      rw [Submodule.coe_smul_of_tower, smul_comm])
  let g : K ⊗[k] V →ₗ[k] W := TensorProduct.lift g₀
  have hg : ∀ (c : K) (v : V), g (c ⊗ₜ v) = c • (v : W) := fun c v => rfl
  have hsmul : ∀ (u : K ⊗[k] A) (x : K ⊗[k] V), g (u • x) = u • g x := by
    intro u x
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => rw [add_smul, map_add, hu, hu', add_smul]
    | tmul c a =>
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => rw [smul_add, map_add, hx, hx', map_add, smul_add]
      | tmul c' v =>
        rw [TensorProduct.BaseChange.tmul_smul_tmul, hg, hg, TensorProduct.BaseChange.tmul_smul,
          Submodule.coe_smul, smul_comm a c', smul_smul]
  let f : K ⊗[k] V →ₗ[K ⊗[k] A] W :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := hsmul }
  refine ⟨V, f, hVs, ?_⟩
  -- the range of `f` is a nonzero submodule of the simple module `W`
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hne : LinearMap.range f ≠ ⊥ := by
    intro h
    have : f (1 ⊗ₜ v) ∈ LinearMap.range f := LinearMap.mem_range_self f _
    rw [h, Submodule.mem_bot] at this
    change g (1 ⊗ₜ v) = 0 at this
    rw [hg, one_smul] at this
    exact hv (Subtype.ext this)
  exact LinearMap.range_eq_top.1 ((eq_bot_or_eq_top (LinearMap.range f)).resolve_left hne)
