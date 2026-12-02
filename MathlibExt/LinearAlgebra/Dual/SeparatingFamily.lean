/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Finset.Sort

/-!
# A separating family of linear functionals

For a finite-dimensional vector space `V` over a field `K` and a family `ψ` of linear forms on `V`
that separates the points of `V`:

* `Module.Dual.exists_strictMono_bijective_of_forall_apply_eq_zero`: for a linearly ordered index
  type, some `finrank K V` of them, with increasing indices, give a linear bijection
  `V → K^{finrank K V}`. The `ψ i` span the dual space, by Mathlib's
  `Submodule.span_eq_top_of_ne_zero`.
-/

public section

set_option autoImplicit false

namespace Module.Dual

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Finitely many separating linear forms give coordinates.** On a vector space `V` of finite
dimension `r` over a field `K`, a family `ψ` of linear forms, indexed by a linearly ordered type,
such that only `0` is killed by all of them, contains `r` forms `ψ (n 1), …, ψ (n r)`, with
`n 1 < ⋯ < n r`, such that `v ↦ (ψ (n 1) v, …, ψ (n r) v)` is a bijection `V → K^r`: by
Mathlib's `Submodule.span_eq_top_of_ne_zero`, the `ψ i` span the dual, so `r` of them form a basis
of it. -/
theorem exists_strictMono_bijective_of_forall_apply_eq_zero [LinearOrder ι]
    (ψ : ι → Module.Dual K V) (hψ : ∀ v, (∀ i, ψ i v = 0) → v = 0) :
    ∃ n : Fin (finrank K V) → ι, StrictMono n ∧ Function.Bijective fun v j => ψ (n j) v := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K ψ
  have htop : Submodule.span K (Set.range ψ) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
    by_contra! h
    exact hz (hψ z fun i => h (ψ i) ⟨i, rfl⟩)
  rw [htop] at hspan
  let b : Basis κ K (Module.Dual K V) := Basis.mk hli hspan.ge
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex b
  set t : Finset ι := Finset.univ.image a
  have ht : t.card = finrank K V := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, ← Module.finrank_eq_card_basis b,
      Subspace.dual_finrank_eq]
  set n := t.orderEmbOfFin ht
  have hmem : ∀ k, ∃ j, n j = a k := by
    intro k
    have hk : a k ∈ (t : Set ι) := Finset.mem_coe.2 (Finset.mem_image_of_mem a (Finset.mem_univ k))
    rw [← Finset.range_orderEmbOfFin t ht] at hk
    obtain ⟨j, hj⟩ := hk
    exact ⟨j, hj⟩
  let f : V →ₗ[K] (Fin (finrank K V) → K) := LinearMap.pi fun j => ψ (n j)
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun v hv => ?_
    refine (Module.forall_dual_apply_eq_zero_iff K v).1 fun φ => ?_
    have hφ : φ ∈ Submodule.span K (Set.range (ψ ∘ a)) := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun φ _ => φ v = 0) ?_ (by simp)
      (fun φ₁ φ₂ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun c φ _ h => by simp [h]) hφ
    rintro _ ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := hmem k
    have := congrFun hv j
    simpa [f, hj] using this
  refine ⟨n, n.strictMono, hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])).1 hinj

end Module.Dual
