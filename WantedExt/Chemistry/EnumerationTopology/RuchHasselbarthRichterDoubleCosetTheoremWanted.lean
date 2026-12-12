/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Ruch–Hässelbarth–Richter double coset theorem -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

/-- `Ω_λ`: ligand assignments `f : Fin n → Fin m` with `|f⁻¹(j)| = lam j` for every type `j`. -/
def ligandAssignments (n m : ℕ) (lam : Fin m → ℕ) : Set (Fin n → Fin m) :=
  {f | ∀ j, Nat.card {i // f i = j} = lam j}

/-- `σ` lies in the Young subgroup `S_λ = {σ | f₀ ∘ σ = f₀}` of `f₀`. -/
def InYoung {n m : ℕ} (f₀ : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) : Prop := f₀ ∘ ⇑σ = f₀

/-- Same isomer: `f' = f ∘ g⁻¹` for some `g ∈ G`. -/
def rhrIsomerRel {n m : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (lam : Fin m → ℕ)
    (f f' : ligandAssignments n m lam) : Prop :=
  ∃ g ∈ G, (f' : Fin n → Fin m) = (f : Fin n → Fin m) ∘ ⇑g⁻¹

/-- Same left coset of `S_λ`: `π⁻¹ π' ∈ S_λ`. -/
def leftCosetRel {n m : ℕ} (f₀ : Fin n → Fin m) (π π' : Equiv.Perm (Fin n)) : Prop :=
  InYoung f₀ (π⁻¹ * π')

/-- Same double coset `G π S_λ`: `π' = g π s` with `g ∈ G` and `s ∈ S_λ`. -/
def doubleCosetRel {n m : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (f₀ : Fin n → Fin m)
    (π π' : Equiv.Perm (Fin n)) : Prop :=
  ∃ g ∈ G, ∃ s, InYoung f₀ s ∧ π' = g * π * s

/-- The power sum `x₁ᵏ + ⋯ + x_mᵏ`. -/
noncomputable def rhrPowerSum (m k : ℕ) : MvPolynomial (Fin m) ℚ := ∑ j, MvPolynomial.X j ^ k

/-- `Z(G)` with `s_k = x₁ᵏ + ⋯ + x_mᵏ`: `|G|⁻¹ ∑_{g ∈ G} ∏ over the cycles of `g` (fixed points
included) of the power sum of the cycle length. -/
noncomputable def rhrCycleIndex {n : ℕ} (m : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    MvPolynomial (Fin m) ℚ :=
  (Nat.card G : ℚ)⁻¹ • ∑ᶠ g ∈ G, (g.partition.parts.map (rhrPowerSum m)).prod

/-- Ruch–Hässelbarth–Richter. For `n ≥ 1`, a composition `lam` of `n` into `m` positive parts,
`G ≤ Sₙ` and `f₀ ∈ Ω_λ`: (1) `π ↦ f₀ ∘ π⁻¹` is `Sₙ`-equivariant and induces bijections
`Sₙ/S_λ ≃ Ω_λ` and a bijection from
the double cosets `G π S_λ` to the isomers (the `G`-orbits on `Ω_λ`);
(2) the stabilizer in `G` of `f₀ ∘ π⁻¹` is
`G ∩ π S_λ π⁻¹`, and `|G π S_λ| · |G ∩ π S_λ π⁻¹| = |G| |S_λ|`; (3) the number of isomers is the
Burnside average and the coefficient of `x^λ` in `Z(G)` at power sums; for the tetrahedral
rotation group `A₄` and four distinct ligands there are `2` isomers.

Source: E. Ruch, W. Hässelbarth and B. Richter, *Doppelnebenklassen als Klassenbegriff und
Nomenklaturprinzip für Isomere und ihre Abzählung*, Theor. Chim. Acta 19 (1970), 288–300,
https://doi.org/10.1007/bf00532233. -/
public theorem_wanted ruch_hasselbarth_richter_double_coset :
    (∀ (n m : ℕ) (lam : Fin m → ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (f₀ : Fin n → Fin m),
      1 ≤ n → (∀ j, 0 < lam j) → ∑ j, lam j = n → f₀ ∈ ligandAssignments n m lam →
      ∃ φ : Equiv.Perm (Fin n) → ligandAssignments n m lam,
        (∀ π, ((φ π : ligandAssignments n m lam) : Fin n → Fin m) = f₀ ∘ ⇑π⁻¹) ∧
        (∀ σ π, ((φ (σ * π) : ligandAssignments n m lam) : Fin n → Fin m) =
          ((φ π : ligandAssignments n m lam) : Fin n → Fin m) ∘ ⇑σ⁻¹) ∧
        (∃ e : Quot (leftCosetRel f₀) ≃ ligandAssignments n m lam,
          ∀ π, e (Quot.mk _ π) = φ π) ∧
        (∃ e : Quot (doubleCosetRel G f₀) ≃ Quot (rhrIsomerRel G lam),
          ∀ π, e (Quot.mk _ π) = Quot.mk _ (φ π)) ∧
        (∀ π, ∀ g ∈ G, (((φ π : ligandAssignments n m lam) : Fin n → Fin m) ∘ ⇑g⁻¹ =
          ((φ π : ligandAssignments n m lam) : Fin n → Fin m) ↔ InYoung f₀ (π⁻¹ * g * π))) ∧
        (∀ π, Nat.card {π' // doubleCosetRel G f₀ π π'} *
            Nat.card {g // g ∈ G ∧ InYoung f₀ (π⁻¹ * g * π)} =
          Nat.card G * Nat.card {σ // InYoung f₀ σ}) ∧
        (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) = (Nat.card G : ℚ)⁻¹ *
          ∑ᶠ g ∈ G, (Nat.card {f // f ∈ ligandAssignments n m lam ∧ f ∘ ⇑g = f} : ℚ) ∧
        (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) =
          (rhrCycleIndex m G).coeff (Finsupp.equivFunOnFinite.symm lam)) ∧
    Nat.card (Quot (doubleCosetRel (alternatingGroup (Fin 4)) (id : Fin 4 → Fin 4))) = 2

end WantedExt.Chemistry.EnumerationTopology
