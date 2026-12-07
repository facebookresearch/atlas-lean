/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.BVAlgebra.FormalMaurerCartan

@[expose] public section

open MathlibExt Finset

namespace MathlibExtTest.FormalMaurerCartan

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] (G : DGBVAlgebra 𝒜)

/-! The `dΔ`-condition in the form of an equality of submodules. -/

example
    (h : LinearMap.range (G.d ∘ₗ G.delta) = (LinearMap.ker G.d ⊓ LinearMap.ker G.delta) ⊓
      (LinearMap.range G.d ⊔ LinearMap.range G.delta)) :
    (LinearMap.ker G.d ⊓ LinearMap.ker G.delta) ⊓
      (LinearMap.range G.d ⊔ LinearMap.range G.delta) ≤ LinearMap.range (G.d ∘ₗ G.delta) :=
  h.ge

example :
    LinearMap.range (G.d ∘ₗ G.delta) ≤ (LinearMap.ker G.d ⊓ LinearMap.ker G.delta) ⊓
      (LinearMap.range G.d ⊔ LinearMap.range G.delta) :=
  G.range_d_comp_delta_le

/-! The equation of order `2` reads `2 dφ₂ + [φ₁, φ₁] = 0`. -/

example [Invertible (2 : R)] [Invertible (3 : R)]
    (hdΔ : (LinearMap.ker G.d ⊓ LinearMap.ker G.delta) ⊓
      (LinearMap.range G.d ⊔ LinearMap.range G.delta) ≤ LinearMap.range (G.d ∘ₗ G.delta))
    {φ₁ : A} (hφ₁ : φ₁ ∈ 𝒜 2) (hd : G.d φ₁ = 0)
    (hΔ : G.delta φ₁ = 0) :
    ∃ φ₂ ∈ 𝒜 2, G.delta φ₂ = 0 ∧ (2 : R) • G.d φ₂ + G.bracket φ₁ φ₁ = 0 := by
  obtain ⟨φ, h0, h1, hgr, hΔφ, hMC⟩ := G.exists_maurerCartan_seq hdΔ hφ₁ hd hΔ
  refine ⟨φ 2, hgr 2, hΔφ 2, ?_⟩
  have h2 := hMC 2
  simpa [DGBVAlgebra.obstruction, Nat.antidiagonal_succ, h0, h1] using h2

/-! With `φ₀ = 0`, the obstruction of order `3` is `[φ₁, φ₂] + [φ₂, φ₁]`, for any sequence. -/

example {φ : ℕ → A} (h0 : φ 0 = 0) :
    G.obstruction φ 3 = G.bracket (φ 1) (φ 2) + G.bracket (φ 2) (φ 1) := by
  simp [DGBVAlgebra.obstruction, Nat.antidiagonal_succ, h0]

/-! The obstruction of a `Δ`-closed sequence of degree `2` is `Δ`-exact. -/

example {φ : ℕ → A} (hφ : ∀ i, φ i ∈ 𝒜 2) (hΔ : ∀ i, G.delta (φ i) = 0) (k : ℕ) :
    G.delta (G.obstruction φ k) = 0 ∧ G.obstruction φ k ∈ LinearMap.range G.delta :=
  ⟨DGBVAlgebra.delta_obstruction hφ hΔ k, DGBVAlgebra.obstruction_mem_range_delta hφ hΔ k⟩

end MathlibExtTest.FormalMaurerCartan
