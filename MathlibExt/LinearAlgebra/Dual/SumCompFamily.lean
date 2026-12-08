/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Functionals vanishing on a common kernel

Over a field, a linear functional `φ` on `V` vanishes on every vector killed by all members of a
finite family of endomorphisms `f i` if and only if `φ = ∑ i, ψ i ∘ f i` for some functionals
`ψ i`. This extends `mem_span_of_iInf_ker_le_ker`, which treats a family of functionals, to a family
of endomorphisms. No finite-dimensionality is needed.

## Main declarations

* `Module.Dual.exists_eq_sum_comp_iff`
-/

@[expose] public section

namespace Module.Dual

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- Over a field `K`, a functional vanishes on the common kernel of a finite family of
endomorphisms `f i` if and only if it is a sum `∑ i, ψ i ∘ f i` of functionals composed with
the `f i`. -/
theorem exists_eq_sum_comp_iff (f : ι → V →ₗ[K] V) (φ : V →ₗ[K] K) :
    (∀ v : V, (∀ i : ι, f i v = 0) → φ v = 0) ↔
      ∃ ψ : ι → V →ₗ[K] K, φ = ∑ i, (ψ i).comp (f i) := by
  classical
  constructor
  · intro h
    have hφ : φ ∈ LinearMap.range (LinearMap.pi f).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro v hv
      exact h v fun i => congrFun (LinearMap.mem_ker.1 hv) i
    obtain ⟨Ψ, hΨ⟩ := hφ
    refine ⟨fun i => Ψ.comp (LinearMap.single K (fun _ : ι => V) i), ?_⟩
    ext v
    rw [← hΨ, LinearMap.dualMap_apply, LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, ← map_sum]
    congr 1
    ext j
    simp [LinearMap.pi_apply, Finset.sum_apply, Pi.single_apply]
  · rintro ⟨ψ, rfl⟩ v hv
    simp [hv]

end Module.Dual
