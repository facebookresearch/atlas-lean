/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.FelsensteinPruning
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Proximity substitution model for conserved binding sites -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ProximitySubstitutionWanted

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning

open scoped BigOperators

/-- The proximity transition, with parent first and child second; `Fin 4` indexes A, C, G, T. -/
noncomputable def transition (p : Fin 4 → ℝ) (q : ℝ) (parent child : Fin 4) : ℝ :=
  q * (if child = parent then 1 else 0) + (1 - q) * p child

/-- Joint mass of an ancestral base and conditionally independent descendant bases. -/
noncomputable def starJoint {N : ℕ} (p : Fin 4 → ℝ) (q : Fin N → ℝ)
    (z : Fin 4 × (Fin N → Fin 4)) : ℝ :=
  p z.1 * ∏ j, transition p (q j) z.1 (z.2 j)

/-- Marginal mass of the observed descendants, summing over the joint state space. -/
noncomputable def starLikelihood {N : ℕ} (p : Fin 4 → ℝ) (q : Fin N → ℝ)
    (s : Fin N → Fin 4) : ℝ := by
  classical
  exact ∑ z : Fin 4 × (Fin N → Fin 4), if z.2 = s then starJoint p q z else 0

/-- Marginal mass of a window under the joint law of independent positions. -/
noncomputable def windowLikelihood {ℓ N : ℕ} (w : Fin 4 → Fin ℓ → ℝ)
    (q : Fin N → ℝ) (s : Fin ℓ → Fin N → Fin 4) : ℝ := by
  classical
  exact ∑ z : Fin ℓ → Fin 4 × (Fin N → Fin 4),
    if ∀ i, (z i).2 = s i then ∏ i, starJoint (fun a => w a i) q (z i) else 0

/-- Every edge has nonnegative duration and transition proximity `exp (-γ * duration)`. -/
def IsProximityTree {L : Type*} (p : Fin 4 → ℝ) (γ : ℝ) : Tree L (Fin 4) ℝ → Prop
  | .leaf _ => True
  | .node P l Q r =>
    (∃ duration : ℝ, 0 ≤ duration ∧ P = transition p (Real.exp (-γ * duration))) ∧
    (∃ duration : ℝ, 0 ≤ duration ∧ Q = transition p (Real.exp (-γ * duration))) ∧
    IsProximityTree p γ l ∧ IsProximityTree p γ r

/-- Indicator observations of the aligned base at each leaf. -/
def observed {L : Type*} (s : L → Fin 4) (l : L) (a : Fin 4) : ℝ :=
  if s l = a then 1 else 0

/-- The proximity substitution model for a conserved binding site: transitions compose by
multiplying proximities, preserve the position's weight vector, and tend to that vector as
proximity tends to zero from above. Marginalizing the normalized joint law of an ancestor and
its conditionally independent descendants gives the star-site ancestral sum; independent
positions give the product of site likelihoods. On rooted binary trees whose edges carry
these transitions, Felsenstein pruning computes the observed-column likelihood. Substituting
normalized background frequencies gives the background window and tree likelihoods.

The alphabet `Fin 4` is ordered A, C, G, T; `Fin ℓ` and `Fin N` index positions and descendants.
Rates and durations are nonnegative, so `exp (-γ * t)` belongs to `(0,1]`. Edge matrices take
parent state first and child state second, and observations are indicators of the aligned bases.

Source: R. Siddharthan, E. D. Siggia and E. van Nimwegen, "PhyloGibbs: a Gibbs sampling motif
finder that incorporates phylogeny", PLoS Computational Biology (2005), Results,
"Incorporating Phylogeny", and Materials and Methods, derivation of the aligned-window
probability and evolutionary model, https://doi.org/10.1371/journal.pcbi.0010067. -/
public theorem_wanted proximity_substitution_model (ℓ N : ℕ)
    (w : Fin 4 → Fin ℓ → ℝ)
    (hw_nonneg : ∀ a i, 0 ≤ w a i) (hw_sum : ∀ i, ∑ a, w a i = 1)
    (γ : ℝ) (hγ : 0 ≤ γ) (duration : Fin N → ℝ) (hduration : ∀ j, 0 ≤ duration j)
    (q : Fin N → ℝ) (hq_exp : ∀ j, q j = Real.exp (-γ * duration j))
    (s : Fin ℓ → Fin N → Fin 4)
    (b : Fin 4 → ℝ) (hb_nonneg : ∀ a, 0 ≤ b a) (hb_sum : ∑ a, b a = 1) :
    (∀ j, 0 < q j ∧ q j ≤ 1) ∧
    (∀ (i : Fin ℓ) (q₁ q₂ : ℝ), 0 < q₁ → q₁ ≤ 1 → 0 < q₂ → q₂ ≤ 1 →
      ∀ α β : Fin 4,
        (∑ c, transition (fun a => w a i) q₂ c α *
          transition (fun a => w a i) q₁ β c) =
        transition (fun a => w a i) (q₁ * q₂) β α) ∧
    (∀ (i : Fin ℓ) (r : ℝ), 0 < r → r ≤ 1 → ∀ α : Fin 4,
      (∑ β, transition (fun a => w a i) r β α * w β i) = w α i) ∧
    (∀ (i : Fin ℓ) (α β : Fin 4),
      Filter.Tendsto (fun r : ℝ => transition (fun a => w a i) r β α)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (w α i))) ∧
    (∀ i : Fin ℓ,
      (∀ z, 0 ≤ starJoint (fun a => w a i) q z) ∧
      (∑ z : Fin 4 × (Fin N → Fin 4), starJoint (fun a => w a i) q z) = 1) ∧
    (∀ i : Fin ℓ, starLikelihood (fun a => w a i) q (s i) =
      ∑ α, w α i * ∏ j,
        (q j * (if s i j = α then 1 else 0) + (1 - q j) * w (s i j) i)) ∧
    (windowLikelihood w q s = ∏ i, starLikelihood (fun a => w a i) q (s i)) ∧
    (∀ (L : Type) (i : Fin ℓ) (t : Tree L (Fin 4) ℝ) (x : L → Fin 4),
      IsProximityTree (fun a => w a i) γ t →
        (∀ α, prune (observed x) t α = bruteLik (observed x) t α) ∧
        likelihood (observed x) t (fun a => w a i) =
          ∑ α, w α i * prune (observed x) t α) ∧
    (windowLikelihood (fun a (_ : Fin ℓ) => b a) q s =
      ∏ i, ∑ α, b α * ∏ j,
        (q j * (if s i j = α then 1 else 0) + (1 - q j) * b (s i j))) ∧
    (∀ (L : Type) (t : Tree L (Fin 4) ℝ) (x : L → Fin 4),
      IsProximityTree b γ t → likelihood (observed x) t b =
        ∑ α, b α * prune (observed x) t α)

end WantedExt.Biology.ProximitySubstitutionWanted
