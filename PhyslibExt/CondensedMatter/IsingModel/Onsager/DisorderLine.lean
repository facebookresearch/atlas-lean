/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PeriodicSquareLattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Disorder lines in the periodic square-lattice Ising model

## i. Overview

A Kadanoff–Ceva disorder line reverses the couplings of the bonds crossed by a dual-lattice
seam. Its finite-volume correlation is the partition function with those reversed couplings,
divided by the original partition function. We use the existing periodic square lattice, with
one horizontal and one vertical bond per site, and allow a real coupling on each bond.
Thus the small-volume self bonds and parallel bonds of that model remain present.

The disorder observable is an exponential of the spin-bond sum on the seam. Its expectation
uses the actual normalized finite Gibbs sum. Local spin flips act by an involution on spin
configurations and reverse the couplings across the corresponding cut. On a torus, cut
deformations preserve a winding sector; arbitrary endpoint-only path independence requires
additional topology and is outside this module.

## ii. Key results

- `disorderObservable` : the spin-dependent exponential insertion
- `gibbsExpectation` : a normalized finite Boltzmann sum
- `flipCouplings` : reversal of couplings on a finite seam
- `cut` : bonds crossing a local spin-flip region

## iii. Table of contents

- A. Bond couplings and Gibbs expectations
- B. Disorder insertions and local spin flips

## iv. References

- [E. Fradkin, *Disorder Operators and their Descendants*
  (§II.A, (2.2), (2.4), pp.4–6)][fradkin2016disorder-v1]
- L. Kadanoff and H. Ceva introduced the disorder construction described in that source.
  The existing periodic model preserves its original Lean FRO / Kim Morrison attribution.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace StatMech.Onsager.SquareLattice.DisorderLine

variable {L : ℕ} [NeZero L]

/-! ## A. Bond couplings and Gibbs expectations -/

/-- The bond from a periodic site to its right (`false`) or upward (`true`) neighbour.
The site and direction distinguish the parallel bonds at side length two. -/
abbrev Bond (L : ℕ) [NeZero L] := IsingSite L × Bool

/-- The other endpoint of an indexed periodic bond. -/
def endpoint (e : Bond L) : IsingSite L :=
  if e.2 then upNeighbour e.1 else rightNeighbour e.1

/-- The product of the two real spins on an indexed bond. -/
def bondSpin (σ : IsingSite L → Bool) (e : Bond L) : ℝ :=
  spinValue (σ e.1) * spinValue (σ (endpoint e))

/-- The exchange sum whose negative is the zero-field Ising energy. -/
noncomputable def exchange (J : Bond L → ℝ) (σ : IsingSite L → Bool) : ℝ :=
  ∑ e : Bond L, J e * bondSpin σ e

/-- The actual finite-volume Boltzmann weight at inverse temperature `β`. -/
noncomputable def weight (β : ℝ) (J : Bond L → ℝ) (σ : IsingSite L → Bool) : ℝ :=
  Real.exp (β * exchange J σ)

/-- The partition function summed over all periodic-lattice spin configurations. -/
noncomputable def partition (β : ℝ) (J : Bond L → ℝ) : ℝ :=
  ∑ σ : IsingSite L → Bool, weight β J σ

/-- The normalized finite Gibbs expectation of a spin-dependent observable. -/
noncomputable def gibbsExpectation (β : ℝ) (J : Bond L → ℝ)
    (O : (IsingSite L → Bool) → ℝ) : ℝ :=
  (∑ σ : IsingSite L → Bool, weight β J σ * O σ) / partition β J

/-! ## B. Disorder insertions and local spin flips -/

/-- Reverse exactly the couplings on the seam `Γ`. -/
noncomputable def flipCouplings (Γ : Finset (Bond L)) (J : Bond L → ℝ) : Bond L → ℝ :=
  fun e => if e ∈ Γ then -J e else J e

/-- The Kadanoff–Ceva spin insertion `exp(-2β ∑ e ∈ Γ, J_e σ_src σ_dst)`.
Its Gibbs expectation is to be identified with the seam partition ratio.

Source: [E. Fradkin, *Disorder Operators and their Descendants*
(§II.A, (2.2), (2.4), pp.4–5)][fradkin2016disorder-v1]. -/
noncomputable def disorderObservable (β : ℝ) (J : Bond L → ℝ)
    (Γ : Finset (Bond L)) (σ : IsingSite L → Bool) : ℝ :=
  Real.exp (-2 * β * ∑ e ∈ Γ, J e * bondSpin σ e)

/-- Flip the spin at precisely those sites where the region mask `η` is `true`. -/
def flipSpins (η σ : IsingSite L → Bool) : IsingSite L → Bool :=
  fun p => if η p then !(σ p) else σ p

/-- The bonds with one endpoint in the spin-flip region and the other outside it. -/
noncomputable def cut (η : IsingSite L → Bool) : Finset (Bond L) :=
  univ.filter fun e => η e.1 ≠ η (endpoint e)

end StatMech.Onsager.SquareLattice.DisorderLine
