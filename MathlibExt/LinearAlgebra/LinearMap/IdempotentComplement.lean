/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic.Abel

/-!
# Complements described by complementary idempotents

Let `β, γ` be complementary idempotent endomorphisms of a module `M` (`β + γ = id` and
`γβ = 0`; then also `βγ = γ - γ² = 0`), so that `M = range β ⊕ range γ`. A submodule `C₁` is the
range of an idempotent whose kernel is `range β` (that is, `C₁` is a complement of `range β` cut
out by a projection) if and only if `C₁ = range (γ - β ∘ θ ∘ γ)` for some endomorphism `θ`; the
projections onto complements of `range β` are exactly the maps `γ - βθγ`.
-/

@[expose] public section

namespace LinearMap

/-- For complementary idempotents `β, γ`, a submodule is the range of a projection along the
fixed kernel `range β` (an idempotent with kernel `range β`) if and only if it is the range of
`γ - β ∘ θ ∘ γ` for some endomorphism `θ`. -/
theorem exists_idempotent_ker_eq_range_iff_exists_range_sub_comp_eq
    {R M : Type*}
    [Ring R]
    [AddCommGroup M]
    [Module R M]
    (β γ : Module.End R M)
    (hββ : β.comp β = β)
    (hγγ : γ.comp γ = γ)
    (hsum : β + γ = LinearMap.id)
    (hγβ : γ.comp β = 0)
    (C₁ : Submodule R M) :
    (∃ δ : Module.End R M,
      δ.comp δ = δ ∧
        LinearMap.ker δ = LinearMap.range β ∧
          LinearMap.range δ = C₁) ↔
      ∃ θ : Module.End R M,
        LinearMap.range (γ - β.comp (θ.comp γ)) = C₁ := by
  have hββ' (x : M) : β (β x) = β x := by
    have h := congrArg (fun f : Module.End R M => f x) hββ
    simpa using h
  have hγγ' (x : M) : γ (γ x) = γ x := by
    have h := congrArg (fun f : Module.End R M => f x) hγγ
    simpa using h
  have hsum' (x : M) : β x + γ x = x := by
    have h := congrArg (fun f : Module.End R M => f x) hsum
    simpa using h
  have hγβ' (x : M) : γ (β x) = 0 := by
    have h := congrArg (fun f : Module.End R M => f x) hγβ
    simpa using h
  constructor
  · rintro ⟨δ, hδδ, hker, hrange⟩
    refine ⟨γ - δ, ?_⟩
    have hδδ' (x : M) : δ (δ x) = δ x := by
      have h := congrArg (fun f : Module.End R M => f x) hδδ
      simpa using h
    have hδβ (x : M) : δ (β x) = 0 := by
      have hx : β x ∈ LinearMap.ker δ := by
        rw [hker]
        exact ⟨x, rfl⟩
      change δ (β x) = 0 at hx
      exact hx
    have hδγ (x : M) : δ (γ x) = δ x := by
      calc
        δ (γ x) = 0 + δ (γ x) := by simp
        _ = δ (β x) + δ (γ x) := by rw [hδβ x]
        _ = δ (β x + γ x) := (map_add δ _ _).symm
        _ = δ x := by rw [hsum' x]
    have hmap : γ - β.comp ((γ - δ).comp γ) = δ := by
      ext x
      have hyker : γ x - δ x ∈ LinearMap.ker δ := by
        change δ (γ x - δ x) = 0
        calc
          δ (γ x - δ x) = δ (γ x) - δ (δ x) := map_sub δ _ _
          _ = δ x - δ x := by rw [hδγ x, hδδ' x]
          _ = 0 := sub_self _
      have hyrange : γ x - δ x ∈ LinearMap.range β := by
        rw [← hker]
        exact hyker
      have hyβ : β (γ x - δ x) = γ x - δ x := by
        rcases hyrange with ⟨z, hz⟩
        calc
          β (γ x - δ x) = β (β z) :=
            (congrArg (fun w : M => β w) hz).symm
          _ = β z := hββ' z
          _ = γ x - δ x := hz
      change γ x - β (γ (γ x) - δ (γ x)) = δ x
      rw [hγγ' x, hδγ x, hyβ]
      abel
    rw [hmap]
    exact hrange
  · rintro ⟨θ, hrange⟩
    let δ : Module.End R M := γ - β.comp (θ.comp γ)
    refine ⟨δ, ?_, ?_, ?_⟩
    · ext x
      change
        γ (γ x - β (θ (γ x))) -
            β (θ (γ (γ x - β (θ (γ x))))) =
          γ x - β (θ (γ x))
      have hx : γ (γ x - β (θ (γ x))) = γ x := by
        calc
          γ (γ x - β (θ (γ x))) =
              γ (γ x) - γ (β (θ (γ x))) := map_sub γ _ _
          _ = γ x - 0 := by
            rw [hγγ' x, hγβ' (θ (γ x))]
          _ = γ x := sub_zero _
      simp only [hx]
    · apply le_antisymm
      · intro x hx
        change γ x - β (θ (γ x)) = 0 at hx
        have heq : γ x = β (θ (γ x)) := sub_eq_zero.mp hx
        have hgzero : γ x = 0 := by
          calc
            γ x = γ (γ x) := (hγγ' x).symm
            _ = γ (β (θ (γ x))) :=
              congrArg (fun z : M => γ z) heq
            _ = 0 := hγβ' (θ (γ x))
        refine ⟨x, ?_⟩
        have hxsum := hsum' x
        simpa [hgzero] using hxsum
      · intro x hx
        rcases hx with ⟨y, rfl⟩
        change γ (β y) - β (θ (γ (β y))) = 0
        simp [hγβ' y]
    · simpa [δ] using hrange
end LinearMap
