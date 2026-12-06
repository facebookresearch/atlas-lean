/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.ENNReal.Basic

/-!
# Orbit infima for invariant distances

Let a group `G` act on `X` and let `d : X → X → ℝ≥0∞` be invariant (`d (g • x) (g • y) = d x y`).
For a set `I ⊆ X` and a point `ρ`, the infimum of `d (g • ρ) δ` over `g ∈ G` and `δ ∈ I` equals the
infimum of `d ρ σ` over the points `σ` whose orbit meets `I`: moving `ρ` by `g` is the same as
moving the target by `g⁻¹`.
-/

@[expose] public section

namespace MulAction

/-- For a `G`-invariant `d`, the infimum of `d (g • ρ) δ` over `g` and `δ ∈ I` equals the infimum of
`d ρ σ` over the points `σ` with `g • σ ∈ I` for some `g`. -/
theorem iInf_iInf_dist_smul_eq_iInf_exists_smul_mem
    {G X : Type*} [Group G] [MulAction G X]
    (d : X → X → ENNReal) (I : Set X)
    (h_inv : ∀ (g : G) (x y : X), d (g • x) (g • y) = d x y)
    (ρ : X) :
    (⨅ g : G, ⨅ δ : {x : X // x ∈ I}, d (g • ρ) δ.1) =
      ⨅ σ : {x : X // ∃ g : G, g • x ∈ I}, d ρ σ.1 := by
  apply le_antisymm
  · refine le_iInf (fun σ => ?_)
    rcases σ.property with ⟨g, hg⟩
    calc
      (⨅ g : G, ⨅ δ : {x : X // x ∈ I}, d (g • ρ) δ.1)
          ≤ (⨅ δ : {x : X // x ∈ I}, d (g • ρ) δ.1) := iInf_le _ g
      _ ≤ d (g • ρ) (g • σ.1) :=
        iInf_le (fun δ : {x : X // x ∈ I} => d (g • ρ) δ.1)
          (⟨g • σ.1, hg⟩ : {x : X // x ∈ I})
      _ = d ρ σ.1 := h_inv g ρ σ.1
  · refine le_iInf (fun g => ?_)
    refine le_iInf (fun δ => ?_)
    let σ : {x : X // ∃ h : G, h • x ∈ I} :=
      ⟨g⁻¹ • δ.1, ⟨g, by simp [δ.property]⟩⟩
    calc
      (⨅ σ : {x : X // ∃ h : G, h • x ∈ I}, d ρ σ.1)
          ≤ d ρ σ.1 := iInf_le _ σ
      _ = d (g • ρ) δ.1 := by
        symm
        simpa [σ] using h_inv g ρ (g⁻¹ • δ.1)
end MulAction
