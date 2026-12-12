/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Ruch's chirality majorization theorem -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

/-- A ligand partition of `n`, padded with zeros: antitone `lam : Fin n → ℕ` summing to `n`. -/
def IsLigandPartition (n : ℕ) (lam : Fin n → ℕ) : Prop := Antitone lam ∧ ∑ i, lam i = n

/-- Dominance `μ ⊴ λ`: `μ₁ + ⋯ + μ_k ≤ λ₁ + ⋯ + λ_k` for every `k`. -/
def Dominates (n : ℕ) (μ lam : Fin n → ℕ) : Prop :=
  ∀ k : ℕ, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), μ i ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), lam i

/-- `Ω_λ`: assignments `f : Fin n → Fin n` of ligand types with `|f⁻¹(j)| = lam j`. -/
def partitionAssignments (n : ℕ) (lam : Fin n → ℕ) : Set (Fin n → Fin n) :=
  {f | ∀ j, Nat.card {i // f i = j} = lam j}

/-- `G`-orbit relation on `Ω_λ` for `f ↦ f ∘ g⁻¹`. -/
def ruchOrbitRel {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (lam : Fin n → ℕ)
    (f f' : partitionAssignments n lam) : Prop :=
  ∃ g ∈ G, (f' : Fin n → Fin n) = (f : Fin n → Fin n) ∘ ⇑g⁻¹

/-- `χ(λ)`: the number of chiral `G`-orbits on `Ω_λ`, those whose point stabilizers in `G` lie in
the rotation subgroup `G⁺` (equivalently, whose `G`-orbit splits into two `G⁺`-orbits). -/
noncomputable def chiralPairCount {n : ℕ} (G Gp : Subgroup (Equiv.Perm (Fin n)))
    (lam : Fin n → ℕ) : ℕ :=
  Nat.card {o : Quot (ruchOrbitRel G lam) // ∃ f, Quot.mk (ruchOrbitRel G lam) f = o ∧
    ∀ g ∈ G, (f : Fin n → Fin n) ∘ ⇑g⁻¹ = (f : Fin n → Fin n) → g ∈ Gp}

/-- The permutation action `(σ • F) f = F (f ∘ σ)` on functions on assignments. -/
def permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : (Fin n → Fin n) → ℂ) :
    (Fin n → Fin n) → ℂ :=
  fun f => F (f ∘ ⇑σ)

/-- `F` lies in the permutation module `ℂ[Ω_λ] ≅ ℂ[Sₙ/S_λ]`. -/
def SupportedOn {n : ℕ} (lam : Fin n → ℕ) (F : (Fin n → Fin n) → ℂ) : Prop :=
  ∀ f, f ∉ partitionAssignments n lam → F f = 0

/-- `ℂ[Sₙ/S_λ]` is isomorphic to a subrepresentation of `ℂ[Sₙ/S_μ]`: an injective equivariant
linear map from the first into the second. -/
def PermModuleEmbeds (n : ℕ) (lam μ : Fin n → ℕ) : Prop :=
  ∃ T : ((Fin n → Fin n) → ℂ) →ₗ[ℂ] ((Fin n → Fin n) → ℂ),
    (∀ F, SupportedOn lam F → SupportedOn μ (T F)) ∧
    (∀ F, SupportedOn lam F → T F = 0 → F = 0) ∧
    ∀ σ F, SupportedOn lam F → T (permAct σ F) = permAct σ (T F)

open scoped Classical in
/-- Ruch. For an achiral skeleton (`G⁺ ≤ G` of index `2`, `ε` the sign with kernel `G⁺`):
(1) `χ(λ) = |G|⁻¹ ∑_{g ∈ G} ε(g) fix_{Ω_λ}(g) = ⟨ε, π_λ|_G⟩`; (2) (Ruch–Schönhofer)
`ℂ[Sₙ/S_λ] ↪ ℂ[Sₙ/S_μ]` iff `μ ⊴ λ`; (3) `μ ⊴ λ` implies `χ(μ) ≥ χ(λ)`, so partitions admitting
chiral molecules form a down-set, and `χ(1ⁿ) = n!/|G| > 0`.

Source: E. Ruch and A. Schönhofer, *Theorie der Chiralitätsfunktionen*, Theor. Chim. Acta 19
(1970), 225–287, https://doi.org/10.1007/bf00532232. -/
public theorem_wanted ruch_chirality_majorization :
    ∀ (n : ℕ) (G Gp : Subgroup (Equiv.Perm (Fin n))), Gp ≤ G → Nat.card G = 2 * Nat.card Gp →
      (∀ lam, IsLigandPartition n lam → (chiralPairCount G Gp lam : ℚ) =
        (Nat.card G : ℚ)⁻¹ * ∑ᶠ g ∈ G, (if g ∈ Gp then (1 : ℚ) else -1) *
          (Nat.card {f : Fin n → Fin n // f ∈ partitionAssignments n lam ∧ f ∘ ⇑g = f} : ℚ)) ∧
      (∀ lam μ, IsLigandPartition n lam → IsLigandPartition n μ →
        (PermModuleEmbeds n lam μ ↔ Dominates n μ lam)) ∧
      (∀ lam μ, IsLigandPartition n lam → IsLigandPartition n μ → Dominates n μ lam →
        chiralPairCount G Gp lam ≤ chiralPairCount G Gp μ) ∧
      (∀ lam μ, IsLigandPartition n lam → IsLigandPartition n μ → Dominates n μ lam →
        0 < chiralPairCount G Gp lam → 0 < chiralPairCount G Gp μ) ∧
      (chiralPairCount G Gp (fun _ => 1) : ℚ) = (n.factorial : ℚ) / Nat.card G ∧
      0 < chiralPairCount G Gp (fun _ => 1)

end WantedExt.Chemistry.EnumerationTopology
