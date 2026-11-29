/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BaseChangeGaloisTwist
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The simple constituents of an extension of scalars are Galois conjugate

Let `K/k` be a finite Galois extension, `A` a `k`-algebra and `V` a simple `A`-module of finite
dimension over `k`. Any two simple `K ⊗[k] A`-submodules `W`, `W'` of `K ⊗[k] V` are Galois
conjugate: for some `σ ∈ Gal(K/k)` there is a bijection `W → W'` semilinear over `σ ⊗ id`.

* `TensorProduct.BaseChange.iSup_map_galoisSemilinearEquiv_eq_top`: the Galois conjugates of a
  nonzero submodule of `K ⊗[k] V` span it;
* `IsSimpleModule.exists_semilinearEquiv_of_baseChange`: the conjugacy.

With the semisimplicity of `K ⊗[k] V` and the equal multiplicities of conjugate modules, this is
Wiese's decomposition `K ⊗[k] V ≅ ⊕_{σ ∈ G/D_W} (σW)^e`.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Proposition 2.2.11 and Corollary 2.2.12 with their proofs, pp. 29–30.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange

namespace TensorProduct.BaseChange

variable {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]

/-- **The Galois conjugates of a nonzero submodule span the extension of scalars.** Let `K/k` be a
finite Galois extension, `A` a `k`-algebra, `V` a simple `A`-module and `W ≠ 0` a
`K ⊗[k] A`-submodule of `K ⊗[k] V`. Then the images of `W` under the maps `σ ⊗ id`,
`σ ∈ Gal(K/k)`, span `K ⊗[k] V`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, proof of Proposition 2.2.11, pp. 29–30, where the sum of the
conjugates of a simple constituent is shown to be defined over `k`; here a trace argument shows
that it contains `1 ⊗ V`. -/
theorem iSup_map_galoisSemilinearEquiv_eq_top [FiniteDimensional k K] [IsGalois k K]
    [IsSimpleModule A V] (W : Submodule (K ⊗[k] A) (K ⊗[k] V)) (hW : W ≠ ⊥) :
    ⨆ σ : K ≃ₐ[k] K, W.map (galoisSemilinearEquiv (A := A) (V := V) σ).toLinearMap = ⊤ := by
  classical
  set U := ⨆ σ : K ≃ₐ[k] K, W.map (galoisSemilinearEquiv (A := A) (V := V) σ).toLinearMap
  let b := Module.finBasis k K
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := V) b
  have hnd := traceForm_nondegenerate k K
  let b' := (Algebra.traceForm k K).dualBasis hnd b
  -- a nonzero element of `W` and a nonzero coordinate of it
  obtain ⟨z, hzW, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨w, hzw⟩ : ∃ w : Fin (Module.finrank k K) → V, ∑ i, b i ⊗ₜ[k] w i = z := by
    refine ⟨fun i => E z i, ?_⟩
    conv_rhs => rw [← E.symm_apply_apply z]
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype]
    intro i
    exact TensorProduct.tmul_zero _ _
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! H
    exact hz0 (by rw [← hzw]; simp [H])
  -- `1 ⊗ w j` lies in `U`
  have h1 : (1 : K) ⊗ₜ[k] w j ∈ U := by
    have hmem : ∑ σ : K ≃ₐ[k] K, galoisSemilinearEquiv (A := A) σ ((b' j ⊗ₜ[k] (1 : A)) • z) ∈ U :=
      Submodule.sum_mem _ fun σ _ => (le_iSup (fun σ : K ≃ₐ[k] K =>
        W.map (galoisSemilinearEquiv (A := A) (V := V) σ).toLinearMap) σ) ⟨_, W.smul_mem _ hzW, rfl⟩
    convert hmem using 1
    rw [← hzw, Finset.smul_sum]
    simp only [tmul_smul_tmul, one_smul, map_sum, galoisSemilinearEquiv_tmul]
    rw [Finset.sum_comm]
    simp only [← TensorProduct.sum_tmul, ← trace_eq_sum_automorphisms,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum]
    congr 1
    simp only [← Algebra.traceForm_apply]
    simp only [b', LinearMap.BilinForm.apply_dualBasis_left, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- hence `1 ⊗ v` for every `v`, as `w j` generates `V`
  have h2 : ∀ v : V, (1 : K) ⊗ₜ[k] v ∈ U := fun v => by
    obtain ⟨a, rfl⟩ := (Submodule.span_singleton_eq_top_iff A (w j)).1
      (IsSimpleModule.span_singleton_eq_top A hj) v
    have : (1 : K) ⊗ₜ[k] (a • w j) = ((1 : K) ⊗ₜ[k] a) • ((1 : K) ⊗ₜ[k] w j) := by
      rw [tmul_smul_tmul, one_mul]
    rw [this]
    exact U.smul_mem _ h1
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    have : c ⊗ₜ[k] v = (c ⊗ₜ[k] (1 : A)) • ((1 : K) ⊗ₜ[k] v) := by
      rw [tmul_smul_tmul, mul_one, one_smul]
    rw [this]
    exact U.smul_mem _ (h2 v)
  | add x y hx hy => exact add_mem hx hy

end TensorProduct.BaseChange

open TensorProduct.BaseChange

/-- **The simple constituents of an extension of scalars are Galois conjugate.** Let `K/k` be a
finite Galois extension, `A` a `k`-algebra, `V` a simple `A`-module of finite dimension over `k`
and `W`, `W'` simple `K ⊗[k] A`-submodules of `K ⊗[k] V`. Then for some `σ ∈ Gal(K/k)` there is a
bijection `W → W'` semilinear over `σ ⊗ id`: an isomorphism from the conjugate `σW` onto `W'`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Corollary 2.2.12 and its proof, p. 30, with Proposition 2.2.11,
pp. 29–30. -/
theorem IsSimpleModule.exists_semilinearEquiv_of_baseChange {k K A V : Type*} [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] [IsGalois k K] [Ring A] [Algebra k A] [AddCommGroup V]
    [Module A V] [Module k V] [IsScalarTower k A V] [FiniteDimensional k V] [IsSimpleModule A V]
    (W W' : Submodule (K ⊗[k] A) (K ⊗[k] V)) [IsSimpleModule (K ⊗[k] A) W]
    [IsSimpleModule (K ⊗[k] A) W'] :
    ∃ σ : K ≃ₐ[k] K, Nonempty (W ≃ₛₗ[(galoisRingEquiv (A := A) σ).toRingHom] W') := by
  classical
  have : IsSemisimpleModule (K ⊗[k] A) (K ⊗[k] V) := IsSemisimpleModule.baseChange k K
  let g := fun σ : K ≃ₐ[k] K => galoisSemilinearEquiv (A := A) (V := V) σ
  let Wσ := fun σ : K ≃ₐ[k] K => W.map (g σ).toLinearMap
  have hsimσ : ∀ σ, IsSimpleModule (K ⊗[k] A) (Wσ σ) := fun σ => by
    have hW := (isSimpleModule_iff (K ⊗[k] A) W).1 ‹_›
    exact (isSimpleModule_iff (K ⊗[k] A) (Wσ σ)).2
      (Submodule.orderIsoMapComap ((g σ).submoduleMap W)).symm.isSimpleOrder
  have hWne : W ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.1 (IsSimpleModule.nontrivial (K ⊗[k] A) W)
  have hW'ne : W' ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.1 (IsSimpleModule.nontrivial (K ⊗[k] A) W')
  -- a projection onto `W'` is nonzero on some conjugate of `W`
  obtain ⟨q, hq⟩ := exists_isCompl W'
  let π := W'.projectionOnto q hq
  obtain ⟨σ, hσ⟩ : ∃ σ, π ∘ₗ (Wσ σ).subtype ≠ 0 := by
    by_contra! H
    have hle : ⨆ σ, Wσ σ ≤ LinearMap.ker π := iSup_le fun σ x hx => by
      have := LinearMap.congr_fun (H σ) ⟨x, hx⟩
      exact this
    rw [iSup_map_galoisSemilinearEquiv_eq_top W hWne] at hle
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'ne
    have : π x = 0 := hle (Submodule.mem_top)
    rw [show π x = ⟨x, hx⟩ from Submodule.projectionOnto_apply_left hq ⟨x, hx⟩] at this
    exact hx0 (congrArg Subtype.val this)
  have := hsimσ σ
  let e : Wσ σ ≃ₗ[K ⊗[k] A] W' :=
    LinearEquiv.ofBijective (π ∘ₗ (Wσ σ).subtype) (by
      have := LinearMap.bijective_or_eq_zero (R := K ⊗[k] A) (M := ↥(Wσ σ)) (N := ↥W')
        (π ∘ₗ (Wσ σ).subtype)
      exact this.resolve_right hσ)
  exact ⟨σ, ⟨((g σ).submoduleMap W).trans e⟩⟩
