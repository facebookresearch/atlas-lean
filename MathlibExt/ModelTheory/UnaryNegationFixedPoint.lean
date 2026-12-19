/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.UnaryNegationFragment

/-!
# Unfolding and transporting unary fixed-point applications

For a positive body, a least fixed-point application holds exactly when the body holds with
its bound predicate set to the least fixed point. A separate transfer principle works directly
with the raw pre-fixed-set semantics: if the preimage of every target pre-fixed set is pre-fixed
in the source, membership transfers along the map. The body-step hypothesis below ensures this
condition without requiring positivity or a bijection.
-/

@[expose] public section

namespace UnaryNegation.Formula

open FirstOrder

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
variable {p q n : ℕ}

/-- Unfold a positive application once, interpreting the bound predicate as the least fixed
point. This needs positivity for that predicate, not well-formedness of all other syntax. -/
theorem realize_lfp_unfold (φ : Formula L (p + 1) 1) (ρ : Fin p → Set M)
    (v : Fin n → M) (x : Fin n) (h : φ.HasPolarity (Fin.last p) true) :
    (lfp φ x).Realize ρ v ↔
      φ.Realize (Fin.snoc ρ (φ.fixedPointOperator ρ h).lfp) (fun _ => v x) := by
  rw [realize_lfp_iff φ ρ v x h]
  change v x ∈ (φ.fixedPointOperator ρ h).lfp ↔
    v x ∈ (φ.fixedPointOperator ρ h) (φ.fixedPointOperator ρ h).lfp
  rw [OrderHom.map_lfp]

/-- A map transfers fixed-point realization when a source body step on a preimage implies a
matching target body step. Pulling back a target pre-fixed set then gives a source pre-fixed
set. The map need not be injective or surjective. This is an implication for the raw semantics,
not a claim that a nonpositive body has a least fixed point. -/
theorem realize_lfp_map (φ : Formula L (p + 1) 1) (ψ : Formula L (q + 1) 1)
    (ρ : Fin p → Set M) (σ : Fin q → Set N) (f : M → N) (v : Fin n → M) (x : Fin n)
    (hstep : ∀ (T : Set N) (a : M),
      φ.Realize (Fin.snoc ρ (f ⁻¹' T)) (fun _ => a) →
        ψ.Realize (Fin.snoc σ T) (fun _ => f a)) :
    (lfp φ x).Realize ρ v → (lfp ψ x).Realize σ (f ∘ v) := by
  intro h T hT
  exact h (f ⁻¹' T) (fun a ha => hT (f a) (hstep T a ha))

/-- Pointwise implication between two bodies preserves membership in their raw fixed-point
applications. The assignments to the free predicate variables may differ. -/
theorem realize_lfp_mono_body (φ : Formula L (p + 1) 1) (ψ : Formula L (q + 1) 1)
    (ρ : Fin p → Set M) (σ : Fin q → Set M) (v : Fin n → M) (x : Fin n)
    (hstep : ∀ (S : Set M) (a : M), φ.Realize (Fin.snoc ρ S) (fun _ => a) →
      ψ.Realize (Fin.snoc σ S) (fun _ => a)) :
    (lfp φ x).Realize ρ v → (lfp ψ x).Realize σ v :=
  realize_lfp_map φ ψ ρ σ id v x hstep

end UnaryNegation.Formula
