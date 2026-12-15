/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PeriodicSquareLattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring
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
- `partition_unit` : exact agreement with the existing periodic partition
- `gibbsExpectation_disorderObservable` : the actual Gibbs insertion equals the seam ratio
- `partition_flip_cut` : local spin-flip invariance of the partition
- `gibbsExpectation_disorderObservable_cut` : cut-deformation invariance

## iii. Table of contents

- A. Bond couplings and Gibbs expectations
- B. Disorder insertions and local spin flips
- C. Finite Gibbs identities
- D. Local spin reindexing and cut deformations

## iv. References

- [E. Fradkin, *Disorder Operators and their Descendants*
  (§II.A, (2.2), (2.4), pp.4–6)][fradkin2016disorder-v1]
-/

@[expose] public section

open scoped BigOperators symmDiff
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
Fradkin defines the disorder correlator as the seam partition ratio in (2.2), with the
modified partition sum in (2.4). Writing that ratio as the Gibbs expectation of this
explicit insertion is derived here and proved by `gibbsExpectation_disorderObservable`.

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


/-! ## C. Finite Gibbs identities -/

lemma partition_pos (β : ℝ) (J : Bond L → ℝ) : 0 < partition β J := by
  classical
  unfold partition
  apply Finset.sum_pos
  · intro σ _; exact Real.exp_pos _
  · exact Finset.univ_nonempty

lemma exchange_unit (σ : IsingSite L → Bool) :
    exchange (fun _ : Bond L => 1) σ = -isingEnergy L σ := by
  classical
  simp [exchange, Bond, Fintype.sum_prod_type, bondSpin,
    endpoint, isingEnergy, Finset.sum_add_distrib, add_comm]

/-- The unit-coupling partition is exactly the existing periodic Ising partition. -/
lemma partition_unit (β : ℝ) :
    partition β (fun _ : Bond L => 1) = isingPartitionFunction L β := by
  simp only [partition, weight, exchange_unit, isingPartitionFunction, mul_neg, neg_mul]

lemma exchange_flipCouplings (J : Bond L → ℝ) (Γ : Finset (Bond L))
    (σ : IsingSite L → Bool) :
    exchange (flipCouplings Γ J) σ =
      exchange J σ - 2 * ∑ e ∈ Γ, J e * bondSpin σ e := by
  classical
  have hterm (e : Bond L) : flipCouplings Γ J e * bondSpin σ e =
      J e * bondSpin σ e - 2 * (if e ∈ Γ then J e * bondSpin σ e else 0) := by
    by_cases h : e ∈ Γ
    · simp only [flipCouplings, ite_eq_left h]
      ring
    · simp [flipCouplings, h]
  have hsum : (∑ e : Bond L, if e ∈ Γ then J e * bondSpin σ e else 0) =
      ∑ e ∈ Γ, J e * bondSpin σ e := by
    rw [← Finset.sum_filter]
    simp
  simp only [exchange, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]

lemma weight_mul_disorderObservable (β : ℝ) (J : Bond L → ℝ)
    (Γ : Finset (Bond L)) (σ : IsingSite L → Bool) :
    weight β J σ * disorderObservable β J Γ σ = weight β (flipCouplings Γ J) σ := by
  rw [weight, disorderObservable, ← Real.exp_add, weight, exchange_flipCouplings]
  congr 1
  ring

/-- The explicit spin insertion has the Kadanoff–Ceva seam partition ratio as its actual
finite Gibbs expectation (derived here). Fradkin supplies the ratio definition (2.2) and
the modified partition sum (2.4), for a uniform ferromagnetic coupling. The insertion
identity and its extension to arbitrary real bond couplings and inverse temperature are
derived here; no sign condition is needed for this finite-volume identity.

Source: [E. Fradkin, *Disorder Operators and their Descendants*
(§II.A, (2.2), (2.4), pp.4–5)][fradkin2016disorder-v1]. -/
theorem gibbsExpectation_disorderObservable (β : ℝ) (J : Bond L → ℝ)
    (Γ : Finset (Bond L)) :
    gibbsExpectation β J (disorderObservable β J Γ) =
      partition β (flipCouplings Γ J) / partition β J := by
  simp only [gibbsExpectation, weight_mul_disorderObservable, partition]

lemma gibbsExpectation_disorderObservable_pos (β : ℝ) (J : Bond L → ℝ)
    (Γ : Finset (Bond L)) : 0 < gibbsExpectation β J (disorderObservable β J Γ) := by
  rw [gibbsExpectation_disorderObservable]
  exact div_pos (partition_pos _ _) (partition_pos _ _)

@[simp]
lemma disorderObservable_empty (β : ℝ) (J : Bond L → ℝ) (σ : IsingSite L → Bool) :
    disorderObservable β J ∅ σ = 1 := by
  simp [disorderObservable]

lemma gibbsExpectation_one (β : ℝ) (J : Bond L → ℝ) :
    gibbsExpectation β J (fun _ => 1) = 1 := by
  simp only [gibbsExpectation, mul_one]
  exact div_self (ne_of_gt (partition_pos β J))

/-! ## D. Local spin reindexing and cut deformations -/

@[simp]
lemma flipSpins_involutive (η σ : IsingSite L → Bool) :
    flipSpins η (flipSpins η σ) = σ := by
  funext p
  cases h : η p <;> simp [flipSpins, h]

/-- The actual involutive change of spin configurations used in a local gauge transformation. -/
def flipSpinsEquiv (η : IsingSite L → Bool) : (IsingSite L → Bool) ≃ (IsingSite L → Bool) where
  toFun := flipSpins η
  invFun := flipSpins η
  left_inv := flipSpins_involutive η
  right_inv := flipSpins_involutive η

lemma cut_term (J : Bond L → ℝ) (η σ : IsingSite L → Bool) (e : Bond L) :
    flipCouplings (cut η) J e * bondSpin σ e = J e * bondSpin (flipSpins η σ) e := by
  classical
  cases h₁ : η e.1 <;> cases h₂ : η (endpoint e) <;>
    cases h₃ : σ e.1 <;> cases h₄ : σ (endpoint e) <;>
    simp [flipCouplings, cut, bondSpin, flipSpins, spinValue, h₁, h₂, h₃, h₄]

lemma exchange_flip_cut (J : Bond L → ℝ) (η σ : IsingSite L → Bool) :
    exchange (flipCouplings (cut η) J) σ = exchange J (flipSpins η σ) := by
  classical
  exact Finset.sum_congr rfl (fun e _ => cut_term J η σ e)

/-- Local spin flips preserve the actual zero-field finite partition sum when the incident
cut couplings are reversed. This includes all self and parallel bonds of the periodic model.
Fradkin states the gauge invariance for a uniform coupling with bond signs `τ = ±1`.
The extension to arbitrary real bond couplings and flips of a whole region is derived here.

Source: [E. Fradkin, *Disorder Operators and their Descendants*
(§II.A, paragraph following (2.4), p.5)][fradkin2016disorder-v1]. -/
theorem partition_flip_cut (β : ℝ) (J : Bond L → ℝ) (η : IsingSite L → Bool) :
    partition β (flipCouplings (cut η) J) = partition β J := by
  classical
  simp only [partition, weight, exchange_flip_cut]
  exact Equiv.sum_comp (flipSpinsEquiv η) (fun σ => Real.exp (β * exchange J σ))

lemma flipCouplings_symmDiff (Γ Δ : Finset (Bond L)) (J : Bond L → ℝ) :
    flipCouplings (Γ ∆ Δ) J = flipCouplings Δ (flipCouplings Γ J) := by
  classical
  funext e
  by_cases hΓ : e ∈ Γ <;> by_cases hΔ : e ∈ Δ <;>
    simp [flipCouplings, Finset.mem_symmDiff, hΓ, hΔ]

/-- A disorder seam can be deformed by a cut without changing its finite Gibbs expectation.
On the torus this is cut-deformation invariance, with no assertion that different winding
sectors have the same correlation.

Source: [E. Fradkin, *Disorder Operators and their Descendants*
(§II.A, local gauge argument following (2.4), pp.5–6)][fradkin2016disorder-v1]. -/
theorem gibbsExpectation_disorderObservable_cut (β : ℝ) (J : Bond L → ℝ)
    (Γ : Finset (Bond L)) (η : IsingSite L → Bool) :
    gibbsExpectation β J (disorderObservable β J (Γ ∆ cut η)) =
      gibbsExpectation β J (disorderObservable β J Γ) := by
  rw [gibbsExpectation_disorderObservable, gibbsExpectation_disorderObservable,
    flipCouplings_symmDiff, partition_flip_cut]

lemma disorderObservable_self_bond (β : ℝ) (J : Bond L → ℝ) (e : Bond L)
    (he : endpoint e = e.1) (σ : IsingSite L → Bool) :
    disorderObservable β J {e} σ = Real.exp (-2 * β * J e) := by
  classical
  simp only [disorderObservable, Finset.sum_singleton, bondSpin, he]
  cases h : σ e.1 <;> simp [spinValue]


lemma gibbsExpectation_const (β : ℝ) (J : Bond L → ℝ) (c : ℝ) :
    gibbsExpectation β J (fun _ => c) = c := by
  rw [gibbsExpectation, ← Finset.sum_mul]
  change partition β J * c / partition β J = c
  rw [mul_comm, mul_div_assoc, div_self (ne_of_gt (partition_pos β J)), mul_one]

lemma partition_zero_beta (J : Bond L → ℝ) :
    partition 0 J = (2 : ℝ) ^ (L * L) := by
  simp [partition, weight, IsingSite, Fintype.card_prod]

end StatMech.Onsager.SquareLattice.DisorderLine
