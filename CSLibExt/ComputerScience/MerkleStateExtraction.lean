/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.Commitment.MerkleVectorCommitment

/-!
# State extraction from multi-opening Merkle commitments

`Cslib.Crypto.MerkleStateExtraction.extractTable` completes the accepted observations, and
`Cslib.Crypto.MerkleStateExtraction.agrees` checks their consistency.
`Cslib.Crypto.MerkleStateExtraction.collisionCandidate` scans conflicting openings;
`Cslib.Crypto.MerkleStateExtraction.reduction` applies it to a prover's transcript.
`Cslib.Crypto.MerkleStateExtraction.failureAdvantage` measures extraction failure.

## Main results

`Cslib.Crypto.MerkleStateExtraction.stateExtraction` proves consistency or a hash collision,
bounds extraction failure by collision advantage, and transfers collision resistance under
the stated reduction-admissibility hypothesis.

## References

D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 8.9, Theorem 8.8 (position binding and its collision reduction); J. Kilian,
*A Note on Efficient Zero-Knowledge Proofs and Arguments*, STOC 1992. The multi-opening
consistency and transcript extraction formulation is the consequence of position binding
stated here.
-/

@[expose] public section

namespace Cslib.Crypto.MerkleStateExtraction

open Cslib.Crypto.Framework
open Cslib.Crypto.Protocols.Commitment

/-- Extract the first accepted value at each position, completing unqueried positions with
the supplied default. An opening is a position, a leaf value, and an authentication path. -/
def extractTable {D : Type*} [DecidableEq D] (H : D × D → D) (n : ℕ) (default : D)
    (out : D × List (Fin n × D × List D)) : Fin n → D :=
  fun i => ((out.2.find? fun o =>
    decide (o.1 = i) && MerkleTree.verify (Function.curry H) n o.1 o.2.1 o.2.2 out.1).map
      fun o => o.2.1).getD default

/-- Whether all accepted openings in one same-root transcript agree with a single table. -/
def agrees {D : Type*} [DecidableEq D] (H : D × D → D) (n : ℕ)
    (out : D × List (Fin n × D × List D)) (T : Fin n → D) : Bool :=
  out.2.all fun o =>
    !MerkleTree.verify (Function.curry H) n o.1 o.2.1 o.2.2 out.1 || decide (T o.1 = o.2.1)

/-- Scan for two accepted openings with unequal values at one position and apply the existing
Merkle collision extractor. If no such pair is found, return an equal-input candidate. -/
def collisionCandidate {D : Type*} [DecidableEq D] (H : D × D → D) (n : ℕ) (default : D)
    (out : D × List (Fin n × D × List D)) : (D × D) × (D × D) :=
  match (out.2.flatMap fun o => out.2.map fun o' => (o, o')).find? (fun p =>
    decide (p.1.1 = p.2.1) && decide (p.1.2.1 ≠ p.2.2.1) &&
      MerkleTree.verify (Function.curry H) n p.1.1 p.1.2.1 p.1.2.2 out.1 &&
      MerkleTree.verify (Function.curry H) n p.2.1 p.2.2.1 p.2.2.2 out.1) with
  | some p => MerkleVectorCommitment.extract H n
      (some out.1, p.1.1, p.1.2, p.2.2)
  | none => ((default, default), (default, default))

/-- Run the transcript prover on the same key and coins and extract a collision candidate. -/
def reduction {K D R : Type*} [DecidableEq D] (H : HashFamily K (D × D) D) (n : ℕ)
    (default : D) (coins : PMF R) (run : K → R → D × List (Fin n × D × List D)) :
    CollisionFinder K (D × D) R where
  coins := coins
  find k ρ := collisionCandidate (H.hash k) n default (run k ρ)

/-- Probability that some accepted opening disagrees with the table extracted from the entire
transcript, sampling the hash key independently of the prover's random tape. -/
noncomputable def failureAdvantage {K D R : Type*} [DecidableEq D]
    (H : HashFamily K (D × D) D) (n : ℕ) (default : D) (coins : PMF R)
    (run : K → R → D × List (Fin n × D × List D)) : ℝ :=
  winProb (H.gen.bind fun k => coins.map fun ρ =>
    let out := run k ρ
    !agrees (H.hash k) n out (extractTable (H.hash k) n default out))

private theorem collision_of_conflict {D : Type*} [DecidableEq D] (H : D × D → D)
    (n : ℕ) (default : D) (out : D × List (Fin n × D × List D))
    (o o' : Fin n × D × List D) (ho : o ∈ out.2) (ho' : o' ∈ out.2)
    (hi : o.1 = o'.1) (hne : o.2.1 ≠ o'.2.1)
    (hv : MerkleTree.verify (Function.curry H) n o.1 o.2.1 o.2.2 out.1 = true)
    (hv' : MerkleTree.verify (Function.curry H) n o'.1 o'.2.1 o'.2.2 out.1 = true) :
    IsCollision H (collisionCandidate H n default out) := by
  unfold collisionCandidate
  split
  next p hp =>
    have h := List.find?_some hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hpos, hne'⟩, h₁⟩, h₂⟩ := h
    rw [← hpos] at h₂
    exact MerkleVectorCommitment.collision_of_openings hne' h₁ h₂
  next hp =>
    have hm : (o, o') ∈ out.2.flatMap (fun a => out.2.map fun b => (a, b)) :=
      List.mem_flatMap.mpr ⟨o, ho, List.mem_map.mpr ⟨o', ho', rfl⟩⟩
    have h := List.find?_eq_none.mp hp (o, o') hm
    apply False.elim
    apply h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hi, hne⟩, hv⟩, hv'⟩

private theorem agreement_or_collision {D : Type*} [DecidableEq D] (H : D × D → D)
    (n : ℕ) (default : D) (out : D × List (Fin n × D × List D)) :
    agrees H n out (extractTable H n default out) = true ∨
      IsCollision H (collisionCandidate H n default out) := by
  classical
  by_cases hc : IsCollision H (collisionCandidate H n default out)
  · exact Or.inr hc
  · left
    apply List.all_eq_true.mpr
    intro o ho
    by_cases hv : MerkleTree.verify (Function.curry H) n o.1 o.2.1 o.2.2 out.1 = true
    · cases hf : out.2.find? (fun a => decide (a.1 = o.1) &&
          MerkleTree.verify (Function.curry H) n a.1 a.2.1 a.2.2 out.1) with
      | none =>
        have h := List.find?_eq_none.mp hf o ho
        simp [hv] at h
      | some a =>
        have ha := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        have heq : a.2.1 = o.2.1 := by
          by_contra hne
          exact hc (collision_of_conflict H n default out a o ha ho hp.1 hne hp.2 hv)
        simp [hv, extractTable, hf, heq]
    · simp [hv]

private theorem failureAdvantage_le {K D R : Type*} [DecidableEq D]
    (H : HashFamily K (D × D) D) (n : ℕ) (default : D) (coins : PMF R)
    (run : K → R → D × List (Fin n × D × List D)) :
    failureAdvantage H n default coins run ≤
      collAdvantage H (reduction H n default coins run) := by
  simp only [failureAdvantage, collAdvantage, collGame, reduction]
  apply winProb_bind_map_mono
  intro k _ ρ hf
  rcases agreement_or_collision (H.hash k) n default (run k ρ) with ha | hc
  · simp [ha] at hf
  · exact decide_eq_true hc

/-- **State extraction from multi-opening Merkle commitments.** Fix a polynomial `size` with
natural coefficients, so that the table length at security parameter `s` is exactly
`size.eval s` (hence nondecreasing in `s`), not merely polynomially bounded, and fix a
collision-resistant keyed node-hash family. A prover's random tape determines
one root and a transcript of polynomially many openings at adaptively chosen positions, possibly
from several runs using that same root. The explicit extractor returns one table agreeing with
every accepted opening, unless the explicit reduction finds a hash collision. The probability
of extraction failure is at most the reduction's collision-finding advantage and is negligible.

The size is fixed for each security parameter, as in Boneh and Shoup's authenticated data
structure over a table of fixed length. The claim applies in particular when
`MerkleTree.root (Function.curry (H.hash k)) (List.ofFn T₀) = some r` and the prover uses `r`.
An extracted table completes the
observed entries; unqueried entries are assigned the default. No recovery of unqueried values
or equality of this arbitrary completion's root with the claimed root is asserted.

The scan uses the existing two-opening collision reduction, based on
`MerkleTree.findCollisionAux_complete`; for a known committed table the corresponding
constructive inclusion-soundness result is `MerkleTree.verify_sound_findCollision`.
Its pair scan has quadratically many comparisons in the transcript length. Table extraction
scans the transcript once per position. The polynomial size and transcript bounds express the
finite efficient setting. As in the existing framework, `Admissible` is the caller's class of
efficient collision finders, and `hred` records admissibility of the prover followed by this
reduction; a query-count bound alone does not assert polynomial-time computation.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 8.9, Theorem 8.8 (position binding and its collision reduction); J. Kilian,
*A Note on Efficient Zero-Knowledge Proofs and Arguments*, STOC 1992. The multi-opening
consistency and transcript extraction formulation is the consequence of position binding
stated here. -/
public theorem stateExtraction {K D R : ℕ → Type*} [∀ s, DecidableEq (D s)]
    [∀ s, Nonempty (D s)] [∀ s, Nonempty (R s)]
    (H : (s : ℕ) → HashFamily (K s) (D s × D s) (D s))
    (size queries : Polynomial ℕ) (default : (s : ℕ) → D s)
    (coins : (s : ℕ) → PMF (R s))
    (run : (s : ℕ) → K s → R s →
      D s × List (Fin (size.eval s) × D s × List (D s)))
    (hqueries : ∀ s k ρ, (run s k ρ).2.length ≤ queries.eval s)
    (Admissible : ((s : ℕ) → CollisionFinder (K s) (D s × D s) (R s)) → Prop)
    (hCR : CollisionResistant H R Admissible)
    (hred : Admissible fun s => reduction (H s) (size.eval s) (default s) (coins s) (run s)) :
    (∀ s k ρ,
      let out := run s k ρ
      (∃ T : Fin (size.eval s) → D s,
        T = extractTable ((H s).hash k) (size.eval s) (default s) out ∧
        ∀ o ∈ out.2,
          MerkleTree.verify (Function.curry ((H s).hash k)) (size.eval s)
            o.1 o.2.1 o.2.2 out.1 = true → T o.1 = o.2.1) ∨
        IsCollision ((H s).hash k)
          (collisionCandidate ((H s).hash k) (size.eval s) (default s) out)) ∧
    (∀ s, failureAdvantage (H s) (size.eval s) (default s) (coins s) (run s) ≤
      collAdvantage (H s)
        (reduction (H s) (size.eval s) (default s) (coins s) (run s))) ∧
    NegligibleAdv (fun s =>
      failureAdvantage (H s) (size.eval s) (default s) (coins s) (run s))
    := by
  have _hqueries := hqueries
  have hbound := fun s => failureAdvantage_le (H s) (size.eval s) (default s) (coins s) (run s)
  refine ⟨?_, hbound, (hCR _ hred).mono hbound⟩
  intro s k ρ
  rcases agreement_or_collision ((H s).hash k) (size.eval s) (default s) (run s k ρ)
      with ha | hc
  · left
    refine ⟨extractTable ((H s).hash k) (size.eval s) (default s) (run s k ρ), rfl, ?_⟩
    intro o ho hv
    have h := List.all_eq_true.mp ha o ho
    simpa [hv] using h
  · exact Or.inr hc

end Cslib.Crypto.MerkleStateExtraction

end
