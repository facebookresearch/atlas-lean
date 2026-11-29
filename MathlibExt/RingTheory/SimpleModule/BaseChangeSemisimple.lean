/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.TensorProduct.BaseChangeHom
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Semisimplicity of the extension of scalars of a semisimple module

For a finite Galois extension `K/k`, a `k`-algebra `A` and a semisimple `A`-module `V` of finite
dimension over `k`, the extension of scalars `K ⊗[k] V` is a semisimple `K ⊗[k] A`-module.

* `TensorProduct.BaseChange.galoisSemilinear σ`: the action of `σ ∈ Gal(K/k)` on `K ⊗[k] V` by
  `σ ⊗ id`, semilinear over `σ ⊗ id` on `K ⊗[k] A`; it preserves the radical
  (`TensorProduct.BaseChange.galoisSemilinear_mem_jacobson`);
* `IsSemisimpleModule.baseChange`: the semisimplicity.

The proof is the trace argument of Wiese's proof of the semisimplicity of `K ⊗[k] B` for a
finite-dimensional semisimple algebra `B` and a finite separable extension, which he reduces to a
Galois one; here it is applied to the radical of the module, for a finite Galois extension.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Proposition 2.2.3 and its proof, p. 27.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange

namespace TensorProduct.BaseChange

variable {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]

/-- The automorphism `σ ⊗ id` of `K ⊗[k] A` for `σ ∈ Gal(K/k)`. -/
noncomputable def galoisRingEquiv (σ : K ≃ₐ[k] K) : K ⊗[k] A ≃+* K ⊗[k] A :=
  (Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[k] A)).toRingEquiv

@[simp]
theorem galoisRingEquiv_tmul (σ : K ≃ₐ[k] K) (c : K) (a : A) :
    galoisRingEquiv (A := A) σ (c ⊗ₜ a) = σ c ⊗ₜ a :=
  rfl

/-- The action `σ ⊗ id` of `σ ∈ Gal(K/k)` on `K ⊗[k] V`, semilinear over `σ ⊗ id` on
`K ⊗[k] A`. -/
noncomputable def galoisSemilinear (σ : K ≃ₐ[k] K) :
    K ⊗[k] V →ₛₗ[(galoisRingEquiv (A := A) σ).toRingHom] K ⊗[k] V where
  toFun := TensorProduct.map σ.toLinearMap LinearMap.id
  map_add' := map_add _
  map_smul' u x := by
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => rw [add_smul, map_add, hu, hu', map_add, add_smul]
    | tmul c a =>
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => rw [smul_add, map_add, hx, hx', map_add, smul_add]
      | tmul c' v =>
        rw [tmul_smul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
        change σ (c * c') ⊗ₜ[k] (a • v) = (σ c ⊗ₜ[k] a) • (σ c' ⊗ₜ[k] v)
        rw [tmul_smul_tmul, map_mul]

-- Not a `simp` lemma: `simp` first rewrites the index `(galoisRingEquiv σ).toRingHom` of the map's
-- type to a coercion (`RingEquiv.toRingHom_eq_coe`), after which this statement no longer matches;
-- use it with `rw` or `simp only`.
theorem galoisSemilinear_tmul (σ : K ≃ₐ[k] K) (c : K) (v : V) :
    galoisSemilinear (A := A) σ (c ⊗ₜ v) = σ c ⊗ₜ v :=
  rfl

/-- **The Galois action preserves the radical.** For `σ ∈ Gal(K/k)`, the map `σ ⊗ id` carries the
radical of the `K ⊗[k] A`-module `K ⊗[k] V` into itself. -/
theorem galoisSemilinear_mem_jacobson (σ : K ≃ₐ[k] K) {x : K ⊗[k] V}
    (hx : x ∈ Module.jacobson (K ⊗[k] A) (K ⊗[k] V)) :
    galoisSemilinear (A := A) σ x ∈ Module.jacobson (K ⊗[k] A) (K ⊗[k] V) :=
  have : RingHomSurjective (galoisRingEquiv (A := A) σ).toRingHom :=
    ⟨(galoisRingEquiv (A := A) σ).surjective⟩
  Module.map_jacobson_le (galoisSemilinear (A := A) σ) ⟨x, hx, rfl⟩

end TensorProduct.BaseChange

open TensorProduct TensorProduct.BaseChange

/- An element `1 ⊗ v` of the radical of `K ⊗[k] V` is zero, for `V` semisimple of finite
dimension. -/
private theorem eq_zero_of_one_tmul_mem_jacobson {k K A V : Type*} [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] [Ring A] [Algebra k A] [AddCommGroup V] [Module A V]
    [Module k V] [IsScalarTower k A V] [FiniteDimensional k V] [IsSemisimpleModule A V] (v : V)
    (hv : (1 : K) ⊗ₜ[k] v ∈ Module.jacobson (K ⊗[k] A) (K ⊗[k] V)) : v = 0 := by
  by_contra hv0
  have : IsArtinian A V := isArtinian_of_tower k inferInstance
  have hjac : Module.jacobson A V = ⊥ :=
    (IsArtinian.isSemisimpleModule_iff_jacobson A V).1 inferInstance
  have hvj : v ∉ Module.jacobson A V := by
    rw [hjac, Submodule.mem_bot]
    exact hv0
  -- a maximal submodule `U` that misses `v`
  obtain ⟨U, hU, hvU⟩ : ∃ U : Submodule A V, IsCoatom U ∧ v ∉ U := by
    simp only [Module.jacobson, Submodule.mem_sInf, Set.mem_ofPred_eq, not_forall] at hvj
    obtain ⟨U, hU, h⟩ := hvj
    exact ⟨U, hU, h⟩
  have : IsSimpleModule A (V ⧸ U) := isSimpleModule_iff_isCoatom.2 hU
  set s : V ⧸ U := U.mkQ v
  have hs : s ≠ 0 := by
    simp only [s, Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hvU
  -- the image `1 ⊗ s` of `1 ⊗ v` lies in the radical of `K ⊗[k] (V ⧸ U)`
  have hQ : (1 : K) ⊗ₜ[k] s ∈ Module.jacobson (K ⊗[k] A) (K ⊗[k] (V ⧸ U)) :=
    Module.map_jacobson_le (baseChangeLinearMap k K A U.mkQ) ⟨_, hv, rfl⟩
  -- and generates it
  have hspan : Submodule.span (K ⊗[k] A) {(1 : K) ⊗ₜ[k] s} = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul c t =>
      obtain ⟨a, rfl⟩ := (Submodule.span_singleton_eq_top_iff A s).1
        (IsSimpleModule.span_singleton_eq_top A hs) t
      have : c ⊗ₜ[k] (a • s) = (c ⊗ₜ[k] a) • ((1 : K) ⊗ₜ[k] s) := by
        rw [tmul_smul_tmul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    | add x y hx hy => exact add_mem hx hy
  have : Module.Finite (K ⊗[k] A) (K ⊗[k] (V ⧸ U)) :=
    Module.Finite.of_restrictScalars_finite K (K ⊗[k] A) (K ⊗[k] (V ⧸ U))
  have : Nontrivial (K ⊗[k] (V ⧸ U)) := by
    refine ⟨⟨(1 : K) ⊗ₜ[k] s, 0, fun h => ?_⟩⟩
    let b := Module.finBasis k K
    obtain ⟨i, hi⟩ : ∃ i, b.repr 1 i ≠ 0 := by
      by_contra! H
      exact one_ne_zero (b.repr.injective (by ext i; simpa using H i))
    have := congrArg (fun x => TensorProduct.equivFinsuppOfBasisLeft b x i) h
    simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.mapRange_apply, map_zero,
      Finsupp.zero_apply] at this
    exact smul_ne_zero hi hs this
  refine (Module.jacobson_lt_top (K ⊗[k] A) (K ⊗[k] (V ⧸ U))).ne ?_
  rw [eq_top_iff, ← hspan, Submodule.span_le, Set.singleton_subset_iff]
  exact hQ

/-- **Semisimplicity of the extension of scalars of a semisimple module.** Let `K/k` be a finite
Galois extension, `A` a `k`-algebra and `V` a semisimple `A`-module of finite dimension over `k`.
Then `K ⊗[k] V` is a semisimple `K ⊗[k] A`-module.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Proposition 2.2.3 and its proof, p. 27, which states it for a
finite-dimensional semisimple algebra and a finite separable extension, reduced there to a Galois
one; here the trace argument is applied to the radical of the module, for a finite Galois
extension. -/
theorem IsSemisimpleModule.baseChange (k K : Type*) {A V : Type*} [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] [IsGalois k K] [Ring A] [Algebra k A] [AddCommGroup V]
    [Module A V] [Module k V] [IsScalarTower k A V] [FiniteDimensional k V]
    [IsSemisimpleModule A V] : IsSemisimpleModule (K ⊗[k] A) (K ⊗[k] V) := by
  classical
  have : IsArtinian (K ⊗[k] A) (K ⊗[k] V) := isArtinian_of_tower K inferInstance
  rw [IsArtinian.isSemisimpleModule_iff_jacobson, eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  let b := Module.finBasis k K
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := V) b
  obtain ⟨v, hz'⟩ : ∃ v : Fin (Module.finrank k K) → V, z = ∑ i, b i ⊗ₜ[k] v i := by
    refine ⟨fun i => E z i, ?_⟩
    conv_lhs => rw [← E.symm_apply_apply z]
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype]
    intro i
    exact TensorProduct.tmul_zero _ _
  -- the traces `∑ i, Tr(y e_i) • v_i` vanish
  have htr : ∀ y : K, ∑ i, Algebra.trace k K (y * b i) • v i = 0 := fun y => by
    refine eq_zero_of_one_tmul_mem_jacobson (k := k) (K := K) (A := A) _ ?_
    have hmem : ∑ σ : K ≃ₐ[k] K, galoisSemilinear (A := A) σ ((y ⊗ₜ[k] (1 : A)) • z) ∈
        Module.jacobson (K ⊗[k] A) (K ⊗[k] V) :=
      Submodule.sum_mem _ fun σ _ =>
        galoisSemilinear_mem_jacobson σ (Submodule.smul_mem _ _ hz)
    convert hmem using 1
    rw [hz', Finset.smul_sum, TensorProduct.tmul_sum]
    simp only [tmul_smul_tmul, one_smul, map_sum, galoisSemilinear_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.sum_tmul, ← trace_eq_sum_automorphisms, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  -- by nondegeneracy of the trace form, every coordinate vanishes
  have hnd := traceForm_nondegenerate k K
  have hcoord : ∀ j, v j = 0 := fun j => by
    have := htr ((Algebra.traceForm k K).dualBasis hnd b j)
    simp only [← Algebra.traceForm_apply,
      LinearMap.BilinForm.apply_dualBasis_left, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact this
  rw [hz']
  simp [hcoord]
