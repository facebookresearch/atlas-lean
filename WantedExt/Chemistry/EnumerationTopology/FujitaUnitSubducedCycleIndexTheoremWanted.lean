/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Fujita's unit-subduced-cycle-index theorem -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

/-- The set `{x | P x}` is conjugate to `K`: `g {x | P x} g⁻¹ = K` for some `g`. -/
def IsConjugateTo {G : Type} [Group G] (P : G → Prop) (K : Subgroup G) : Prop :=
  ∃ g : G, ∀ x : G, P x ↔ g * x * g⁻¹ ∈ K

/-- Burnside's table of marks: `M i j` is the number of fixed points of `K i` on `G ⧸ K j`. -/
noncomputable def tableOfMarks {G : Type} [Group G] {s : ℕ} (K : Fin s → Subgroup G) :
    Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun i j => (Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y} : ℚ)

/-- The power sum `∑_{ℓ ∈ L} x_ℓ ^ d`. -/
noncomputable def fujitaPowerSum (L : Type) [Fintype L] (d : ℕ) : MvPolynomial L ℚ :=
  ∑ l, MvPolynomial.X l ^ d

/-- `USCI(Y ↓ H)` with `s_d = ∑_ℓ x_ℓ ^ d`: the product over the `H`-orbits `O` of `Y` of
`s_{|O|}`. -/
noncomputable def usciSubst {G : Type} [Group G] (L : Type) [Fintype L] (H : Subgroup G)
    (Y : Type) [MulAction G Y] : MvPolynomial L ℚ :=
  ∏ᶠ o : MulAction.orbitRel.Quotient H Y, fujitaPowerSum L (Nat.card o.orbit)

/-- `Ω_θ`: maps `X → L` with content `θ`. -/
def contentMaps (X L : Type) (θ : L → ℕ) : Set (X → L) :=
  {f | ∀ l, Nat.card {x // f x = l} = θ l}

/-- `G`-orbit relation on `Ω_θ` for the action `f ↦ f ∘ g⁻¹`. -/
def fujitaOrbitRel (G X L : Type) [Group G] [MulAction G X] (θ : L → ℕ)
    (f f' : contentMaps X L θ) : Prop :=
  ∃ g : G, ∀ x, (f' : X → L) x = (f : X → L) (g⁻¹ • x)

/-- `F i θ`: maps of content `θ` fixed by `K i`. -/
noncomputable def fixedCount {G : Type} [Group G] {s : ℕ} (K : Fin s → Subgroup G)
    (X L : Type) [MulAction G X] (θ : L → ℕ) (i : Fin s) : ℕ :=
  Nat.card {f : X → L // f ∈ contentMaps X L θ ∧ ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x}

/-- `A j θ`: `G`-orbits on `Ω_θ` whose point stabilizers are conjugate to `K j`. -/
noncomputable def orbitTypeCount {G : Type} [Group G] {s : ℕ} (K : Fin s → Subgroup G)
    (X L : Type) [MulAction G X] (θ : L → ℕ) (j : Fin s) : ℕ :=
  Nat.card {o : Quot (fujitaOrbitRel G X L θ) // ∃ f, Quot.mk (fujitaOrbitRel G X L θ) f = o ∧
    IsConjugateTo (fun g => ∀ x, (f : X → L) (g⁻¹ • x) = (f : X → L) x) (K j)}

/-- Fujita. Let `K 0 = {e}, …, K s = G` represent the conjugacy classes of subgroups in
nondecreasing order, and let each `G`-orbit `α` of `X` be isomorphic to `G ⧸ K (typ α)`. Then the
table of marks is upper triangular with positive diagonal and invertible;
`F_i(θ) = [x^θ] ∏_α USCI(G/K_{typ α} ↓ K_i)`; `F(θ) = A(θ) Mᵀ` and `A(θ) = F(θ) (Mᵀ)⁻¹`; and
`∑_j A_j(θ)` is the total number of isomers.

Source: S. Fujita, *Subduction of coset representations. An application to enumeration of
chemical structures with achiral and chiral ligands*, J. Math. Chem. 5 (1990), 121–156,
https://doi.org/10.1007/bf01166424. -/
public theorem_wanted fujita_usci :
    ∀ (G : Type) [Group G] [Finite G] (X : Type) [MulAction G X] [Finite X]
      (L : Type) [Fintype L] (s : ℕ) (K : Fin (s + 1) → Subgroup G),
      (∀ H : Subgroup G, ∃! j, IsConjugateTo (· ∈ H) (K j)) →
      Monotone (fun j => Nat.card (K j)) → K 0 = ⊥ → K (Fin.last s) = ⊤ →
      ∀ typ : MulAction.orbitRel.Quotient G X → Fin (s + 1),
        (∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α)) →
        (∀ a b, b < a → tableOfMarks K a b = 0) ∧ (∀ a, 0 < tableOfMarks K a a) ∧
        IsUnit (tableOfMarks K).det ∧
        ∀ θ : L → ℕ,
          (∀ i, (fixedCount K X L θ i : ℚ) = (∏ᶠ α, usciSubst L (K i) (G ⧸ K (typ α))).coeff
            (Finsupp.equivFunOnFinite.symm θ)) ∧
          (fun i => (fixedCount K X L θ i : ℚ)) =
            Matrix.vecMul (fun j => (orbitTypeCount K X L θ j : ℚ))
              (Matrix.transpose (tableOfMarks K)) ∧
          (fun j => (orbitTypeCount K X L θ j : ℚ)) =
            Matrix.vecMul (fun i => (fixedCount K X L θ i : ℚ))
              (Matrix.transpose (tableOfMarks K))⁻¹ ∧
          ∑ j, orbitTypeCount K X L θ j = Nat.card (Quot (fujitaOrbitRel G X L θ))

end WantedExt.Chemistry.EnumerationTopology
