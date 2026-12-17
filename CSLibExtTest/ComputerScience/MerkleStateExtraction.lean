/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.MerkleStateExtraction
import Mathlib.Data.Nat.Pairing

/-!
# Tests for state extraction

Accepted repeated positions, rejected openings, and unqueried defaults are checked on a
five-leaf tree with `Nat.pair`. Two conflicting accepted openings at length two under a constant
Boolean hash force extraction failure and a collision, both with probability one.
`CSLibExtTest.ComputerScience.MerkleStateExtraction.injective_extraction` specializes
`Cslib.Crypto.MerkleStateExtraction.stateExtraction` to injective
node hashes, giving exact agreement and zero extraction-failure probability.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.MerkleStateExtraction

open Cslib.Crypto Cslib.Crypto.Framework Cslib.Crypto.MerkleStateExtraction

private def pairHash : ℕ × ℕ → ℕ := fun p => Nat.pair p.1 p.2

private def consistent : ℕ × List (Fin 5 × ℕ × List ℕ) :=
  (134327, [(2, 4, [4, 5, 5]), (2, 3, [4, 5, 5]), (2, 3, [4, 5, 5]),
    (0, 1, [2, 19, 5])])

private theorem consistent_transcript :
    agrees pairHash 5 consistent (extractTable pairHash 5 99 consistent) = true ∧
      extractTable pairHash 5 99 consistent 2 = 3 ∧
      extractTable pairHash 5 99 consistent 0 = 1 ∧
      extractTable pairHash 5 99 consistent 1 = 99 ∧
      ¬ IsCollision pairHash (collisionCandidate pairHash 5 99 consistent) := by
  decide

private def conflicting : Bool × List (Fin 2 × Bool × List Bool) :=
  (false, [(0, false, [false]), (0, true, [false])])

private theorem conflicting_transcript :
    MerkleTree.verify (fun _ _ => false) 2 0 false [false] false = true ∧
      MerkleTree.verify (fun _ _ => false) 2 0 true [false] false = true ∧
      extractTable (fun _ => false) 2 true conflicting 0 = false ∧
      extractTable (fun _ => false) 2 true conflicting 1 = true ∧
      agrees (fun _ => false) 2 conflicting
        (extractTable (fun _ => false) 2 true conflicting) = false ∧
      IsCollision (fun _ : Bool × Bool => false)
        (collisionCandidate (fun _ => false) 2 true conflicting) := by
  decide

private noncomputable def constFamily : HashFamily Unit (Bool × Bool) Bool where
  gen := PMF.pure ()
  hash _ _ := false

private theorem failure_probability :
    failureAdvantage constFamily 2 true (PMF.pure ()) (fun _ _ => conflicting) = 1 := by
  unfold failureAdvantage
  change winProb ((PMF.pure ()).bind fun _ => (PMF.pure ()).map fun _ => true) = 1
  rw [PMF.pure_bind, PMF.pure_map, winProb_pure]
  rfl

private theorem collision_probability :
    collAdvantage constFamily
      (reduction constFamily 2 true (PMF.pure ()) (fun _ _ => conflicting)) = 1 := by
  apply collAdvantage_eq_one_of_forall
  intro k ρ
  exact conflicting_transcript.2.2.2.2.2

/-- `CSLibExtTest.ComputerScience.MerkleStateExtraction.injective_extraction` derives agreement,
zero extraction-failure probability, and negligibility for injective node hashes. -/
theorem injective_extraction {K R : ℕ → Type*} [∀ s, Nonempty (R s)]
    (H : (s : ℕ) → HashFamily (K s) (ℕ × ℕ) ℕ)
    (hinj : ∀ s k, Function.Injective ((H s).hash k))
    (size queries : Polynomial ℕ) (default : ℕ → ℕ) (coins : (s : ℕ) → PMF (R s))
    (run : (s : ℕ) → K s → R s → ℕ × List (Fin (size.eval s) × ℕ × List ℕ))
    (hqueries : ∀ s k ρ, (run s k ρ).2.length ≤ queries.eval s) :
    (∀ s k ρ, ∀ o ∈ (run s k ρ).2,
      MerkleTree.verify (Function.curry ((H s).hash k)) (size.eval s)
        o.1 o.2.1 o.2.2 (run s k ρ).1 = true →
      extractTable ((H s).hash k) (size.eval s) (default s) (run s k ρ) o.1 = o.2.1) ∧
      (∀ s, failureAdvantage (H s) (size.eval s) (default s) (coins s) (run s) = 0) ∧
      NegligibleAdv (fun s =>
        failureAdvantage (H s) (size.eval s) (default s) (coins s) (run s)) := by
  have hCR : CollisionResistant H R (fun _ => True) := by
    intro A _
    have hz : (fun s => collAdvantage (H s) (A s)) = fun _ => 0 := by
      funext s
      exact collAdvantage_eq_zero_of_injective (H s) (hinj s) (A s)
    rw [hz]
    exact negligibleAdv_zero
  obtain ⟨ha, hb, hn⟩ := stateExtraction H size queries default coins run hqueries
    (fun _ => True) hCR trivial
  refine ⟨?_, ?_, hn⟩
  · intro s k ρ
    rcases ha s k ρ with ⟨T, rfl, hT⟩ | hc
    · exact hT
    · exact (hc.1 (hinj s k hc.2)).elim
  · intro s
    have h := hb s
    rw [collAdvantage_eq_zero_of_injective (H s) (hinj s)] at h
    exact le_antisymm h (winProb_nonneg _)

end CSLibExtTest.ComputerScience.MerkleStateExtraction

end
