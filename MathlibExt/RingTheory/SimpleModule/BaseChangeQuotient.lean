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
space structure is a module over `K ⊗[k] A`, with `(c ⊗ a) • w = c • a • w`: Mathlib's
`TensorProduct.Algebra.module`, used here as a local instance.

* `IsSimpleModule.exists_baseChange_surjective`: for a simple `K ⊗[k] A`-module `W` and a nonzero
  `A`-submodule `V` of `W`, the map `K ⊗[k] V → W`, `c ⊗ v ↦ c • v`, is onto;
* `IsSimpleModule.exists_isSimpleModule_baseChange_surjective`: for a finite extension `K/k`, a
  simple `K ⊗[k] A`-module `W` of finite dimension over `K` is a quotient of `K ⊗[k] V` for a
  simple `A`-submodule `V` of `W`;
* `IsSimpleModule.exists_isSimpleModule_baseChange_surjective_of_finiteDimensional`: the same for
  any field extension `K/k` when `A` is finite-dimensional, which is Wiese's Lemma 2.2.5 in quotient
  form.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Lemma 2.2.5, p. 28.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange

attribute [local instance] TensorProduct.Algebra.module

/-- **A nonzero submodule of a simple module over an extension of scalars generates it.** Let `K/k`
be a field extension, `A` a `k`-algebra, `W` an `A`-module with a commuting `K`-vector space
structure, simple as a module over `K ⊗[k] A`, and `V` a nonzero `A`-submodule of `W`. Then the
`K ⊗[k] A`-linear map `K ⊗[k] V → W`, `c ⊗ v ↦ c • v`, is onto. -/
theorem IsSimpleModule.exists_baseChange_surjective (k K : Type*) {A W : Type*} [Field k]
    [Field K] [Algebra k K] [Ring A] [Algebra k A] [AddCommGroup W] [Module k W] [Module K W]
    [Module A W] [IsScalarTower k K W] [IsScalarTower k A W] [SMulCommClass K A W]
    [IsSimpleModule (K ⊗[k] A) W] (V : Submodule A W) [Nontrivial V] :
    ∃ f : K ⊗[k] V →ₗ[K ⊗[k] A] W,
      Function.Surjective f ∧ ∀ (c : K) (v : V), f (c ⊗ₜ v) = c • (v : W) := by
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
        rw [TensorProduct.BaseChange.tmul_smul_tmul, hg, hg, TensorProduct.Algebra.smul_def,
          Submodule.coe_smul, ← smul_comm c' a, smul_smul]
  let f : K ⊗[k] V →ₗ[K ⊗[k] A] W :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := hsmul }
  refine ⟨f, LinearMap.surjective_of_ne_zero fun h => ?_, hg⟩
  -- `f` is nonzero, as `f (1 ⊗ v) = v`
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have : g (1 ⊗ₜ v) = 0 := LinearMap.congr_fun h (1 ⊗ₜ v)
  rw [hg, one_smul] at this
  exact hv (Subtype.ext this)

/-- **Every simple module over a finite extension of scalars is a quotient of the base change of a
simple module.** Let `K/k` be a finite field extension, `A` a `k`-algebra, and `W` an `A`-module
with a commuting `K`-vector space structure of finite dimension over `K`, simple as a module over
`K ⊗[k] A`. Then there are a simple `A`-submodule `V` of `W` and a surjective `K ⊗[k] A`-linear
map `K ⊗[k] V → W`; in particular `W` occurs as a composition factor of `K ⊗[k] V`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Lemma 2.2.5, p. 28, in quotient form, for a finite extension `K/k`
and any `A`. -/
theorem IsSimpleModule.exists_isSimpleModule_baseChange_surjective (k K : Type*) {A W : Type*}
    [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [Ring A] [Algebra k A]
    [AddCommGroup W] [Module k W] [Module K W] [Module A W] [IsScalarTower k K W]
    [IsScalarTower k A W] [SMulCommClass K A W] [FiniteDimensional K W]
    [IsSimpleModule (K ⊗[k] A) W] :
    ∃ (V : Submodule A W) (f : K ⊗[k] V →ₗ[K ⊗[k] A] W),
      IsSimpleModule A V ∧ Function.Surjective f := by
  have : Module.Finite k W := Module.Finite.trans K W
  have : IsArtinian A W := isArtinian_of_tower k inferInstance
  have hW : Nontrivial W := IsSimpleModule.nontrivial (K ⊗[k] A) W
  obtain ⟨V, hV, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule A W)).resolve_left top_ne_bot
  have hVs : IsSimpleModule A V := isSimpleModule_iff_isAtom.2 hV
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨f, hf, -⟩ := IsSimpleModule.exists_baseChange_surjective k K V
  exact ⟨V, f, hVs, hf⟩

/-- **Every simple module over an extension of scalars of a finite-dimensional algebra is a quotient
of the base change of a simple module.** Let `K/k` be a field extension, `A` a finite-dimensional
`k`-algebra, and `W` an `A`-module with a commuting `K`-vector space structure, simple as a module
over `K ⊗[k] A`. Then there are a simple `A`-submodule `V` of `W` and a surjective
`K ⊗[k] A`-linear map `K ⊗[k] V → W`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Lemma 2.2.5, p. 28, in quotient form. -/
theorem IsSimpleModule.exists_isSimpleModule_baseChange_surjective_of_finiteDimensional
    (k K : Type*) {A W : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [AddCommGroup W] [Module k W] [Module K W] [Module A W]
    [IsScalarTower k K W] [IsScalarTower k A W] [SMulCommClass K A W]
    [IsSimpleModule (K ⊗[k] A) W] :
    ∃ (V : Submodule A W) (f : K ⊗[k] V →ₗ[K ⊗[k] A] W),
      IsSimpleModule A V ∧ Function.Surjective f := by
  have hW : Nontrivial W := IsSimpleModule.nontrivial (K ⊗[k] A) W
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  -- the cyclic submodule `A w` is finite-dimensional over `k`, hence Artinian
  set S := Submodule.span A {w}
  have : Module.Finite k S := by
    let φ : A →ₗ[k] S :=
      { toFun := fun a => ⟨a • w, S.smul_mem a (Submodule.mem_span_singleton_self w)⟩
        map_add' := fun a b => Subtype.ext (add_smul a b w)
        map_smul' := fun r a => Subtype.ext (smul_assoc r a w) }
    refine Module.Finite.of_surjective φ fun x => ?_
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 x.2
    exact ⟨a, Subtype.ext ha⟩
  have : IsArtinian A S := isArtinian_of_tower k inferInstance
  have : Nontrivial S := ⟨⟨⟨w, Submodule.mem_span_singleton_self w⟩, 0, fun h => hw
    (congrArg Subtype.val h)⟩⟩
  obtain ⟨V', hV', -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule A S)).resolve_left top_ne_bot
  have : IsSimpleModule A V' := isSimpleModule_iff_isAtom.2 hV'
  let e := Submodule.equivMapOfInjective S.subtype Subtype.val_injective V'
  have hVs : IsSimpleModule A (V'.map S.subtype) := IsSimpleModule.congr e.symm
  have : Nontrivial (V'.map S.subtype) := IsSimpleModule.nontrivial A _
  obtain ⟨f, hf, -⟩ := IsSimpleModule.exists_baseChange_surjective k K (V'.map S.subtype)
  exact ⟨_, f, hVs, hf⟩
