/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BaseChangeSemisimple

/-!
# Galois conjugates of an extension of scalars

For a field extension `K/k`, a `k`-algebra `A`, an `A`-module `V` and `σ ∈ Gal(K/k)`, the map
`x ⊗ v ↦ σ x ⊗ v` is a bijection of `K ⊗[k] V` that is semilinear over the automorphism `σ ⊗ id`
of `K ⊗[k] A`: an isomorphism of `K ⊗[k] A`-modules from the conjugate `σ(K ⊗[k] V)` onto
`K ⊗[k] V`. In this file the conjugate of a module by `σ` is encoded by semilinear maps over
`σ ⊗ id`.

* `TensorProduct.BaseChange.galoisSemilinearEquiv σ`: the semilinear bijection;
* `TensorProduct.BaseChange.exists_injective_of_semilinearEquiv`: if `W' ≅ σW` and `W^e` embeds
  in `K ⊗[k] V`, then so does `W'^e`; so a module and its Galois conjugates occur in `K ⊗[k] V`
  with the same multiplicity.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Remark 2.2.8 (iii) and Lemma 2.2.9, p. 29.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange

namespace TensorProduct.BaseChange

variable {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]

-- `σ ⊗ id` and its inverse form a pair of inverse ring homomorphisms.
instance (σ : K ≃ₐ[k] K) : RingHomInvPair (galoisRingEquiv (A := A) σ).toRingHom
    (galoisRingEquiv (A := A) σ).symm.toRingHom :=
  ⟨RingHom.ext fun x => (galoisRingEquiv (A := A) σ).symm_apply_apply x,
    RingHom.ext fun x => (galoisRingEquiv (A := A) σ).apply_symm_apply x⟩

instance (σ : K ≃ₐ[k] K) : RingHomInvPair (galoisRingEquiv (A := A) σ).symm.toRingHom
    (galoisRingEquiv (A := A) σ).toRingHom :=
  ⟨RingHom.ext fun x => (galoisRingEquiv (A := A) σ).apply_symm_apply x,
    RingHom.ext fun x => (galoisRingEquiv (A := A) σ).symm_apply_apply x⟩

/-- The bijection `x ⊗ v ↦ σ x ⊗ v` of `K ⊗[k] V`, semilinear over the automorphism `σ ⊗ id` of
`K ⊗[k] A`: an isomorphism of `K ⊗[k] A`-modules from the conjugate `σ(K ⊗[k] V)` onto
`K ⊗[k] V`. -/
noncomputable def galoisSemilinearEquiv (σ : K ≃ₐ[k] K) :
    K ⊗[k] V ≃ₛₗ[(galoisRingEquiv (A := A) σ).toRingHom] K ⊗[k] V :=
  { galoisSemilinear (A := A) σ with
    invFun := TensorProduct.map σ.symm.toLinearMap LinearMap.id
    left_inv := fun x => by
      change (TensorProduct.map σ.symm.toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map σ.toLinearMap LinearMap.id) x = x
      rw [← TensorProduct.map_comp]
      have : σ.symm.toLinearMap ∘ₗ σ.toLinearMap = LinearMap.id := by ext; simp
      rw [this, LinearMap.id_comp, TensorProduct.map_id]
      rfl
    right_inv := fun x => by
      change (TensorProduct.map σ.toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map σ.symm.toLinearMap LinearMap.id) x = x
      rw [← TensorProduct.map_comp]
      have : σ.toLinearMap ∘ₗ σ.symm.toLinearMap = LinearMap.id := by ext; simp
      rw [this, LinearMap.id_comp, TensorProduct.map_id]
      rfl }

theorem galoisSemilinearEquiv_tmul (σ : K ≃ₐ[k] K) (c : K) (v : V) :
    galoisSemilinearEquiv (A := A) σ (c ⊗ₜ v) = σ c ⊗ₜ v :=
  rfl

/-- **Galois conjugates occur in an extension of scalars with the same multiplicity.** Let
`σ ∈ Gal(K/k)` and let `W'` be a conjugate of the `K ⊗[k] A`-module `W` by `σ`, given by a bijection
`ψ : W → W'` semilinear over `σ ⊗ id`. If `W^ι` embeds in `K ⊗[k] V`, then so does `W'^ι`, through
`f ↦ (σ ⊗ id) (φ (ψ⁻¹ ∘ f))`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Remark 2.2.8 (iii) and Lemma 2.2.9, p. 29. -/
theorem exists_injective_of_semilinearEquiv (σ : K ≃ₐ[k] K) {W W' ι : Type*} [AddCommGroup W]
    [Module (K ⊗[k] A) W] [AddCommGroup W'] [Module (K ⊗[k] A) W']
    (ψ : W ≃ₛₗ[(galoisRingEquiv (A := A) σ).toRingHom] W')
    (φ : (ι → W) →ₗ[K ⊗[k] A] K ⊗[k] V) (hφ : Function.Injective φ) :
    ∃ φ' : (ι → W') →ₗ[K ⊗[k] A] K ⊗[k] V, Function.Injective φ' := by
  refine ⟨{ toFun := fun f => galoisSemilinearEquiv (A := A) σ (φ fun i => ψ.symm (f i))
            map_add' := fun f g => by
              simp only [Pi.add_apply, map_add]
              rw [show (fun i => ψ.symm (f i) + ψ.symm (g i)) =
                (fun i => ψ.symm (f i)) + fun i => ψ.symm (g i) from rfl, map_add, map_add]
            map_smul' := fun u f => by
              simp only [Pi.smul_apply, LinearEquiv.map_smulₛₗ, RingHom.id_apply]
              rw [show (fun i => (galoisRingEquiv (A := A) σ).symm.toRingHom u • ψ.symm (f i)) =
                (galoisRingEquiv (A := A) σ).symm.toRingHom u • fun i => ψ.symm (f i) from rfl,
                map_smul, LinearEquiv.map_smulₛₗ]
              congr 1
              exact (galoisRingEquiv (A := A) σ).apply_symm_apply u }, ?_⟩
  intro f g h
  have h' := hφ ((galoisSemilinearEquiv (A := A) σ).injective h)
  funext i
  exact ψ.symm.injective (congrFun h' i)

end TensorProduct.BaseChange
