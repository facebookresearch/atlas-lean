/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRFPreparedDistance

/-!
# Run the complete RF verifier once the outer product frames are unpacked

Retain the original audit decoded from each six-word tree record. Reject
malformed or unsatisfied audits and leaf matchings, then compare the two
projected split sets against the exact signed threshold. Every exit is
bounded, including failed graph, row and sign checks.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type}

-- Preserve the original raw and typed audits when one tree passes all its checks.
noncomputable def rfAcceptedTreeRecord (k : Fin 50 ↪ K) (S : Store K) :
    Option (Σ t : TreeCode, RawTreeAudit × TreeAudit t) :=
  open scoped Classical in
  (decodeOneTreeHeader k S).bind fun (t, d) =>
    (decodeTreeAudit t d).bind fun a =>
      if SimpleEdgeList t ∧ a.Valid then some ⟨t, d, a⟩ else none

private theorem rfAcceptedTreeRecord_fields {k : Fin 50 ↪ K} {S : Store K}
    {rec : Σ t : TreeCode, RawTreeAudit × TreeAudit t} (h : rfAcceptedTreeRecord k S = some rec) :
    decodeOneTreeHeader k S = some (rec.1, rec.2.1) ∧
      decodeTreeAudit rec.1 rec.2.1 = some rec.2.2 ∧ SimpleEdgeList rec.1 ∧ rec.2.2.Valid := by
  unfold rfAcceptedTreeRecord at h
  obtain ⟨⟨t, d⟩, htd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨htd, ha, by assumption⟩
  · cases h

private theorem checkedTreeFields_eq_map (k : Fin 50 ↪ K) (S : Store K) :
    checkedTreeFields k S = (rfAcceptedTreeRecord k S).map Sigma.fst := by
  unfold checkedTreeFields rfAcceptedTreeRecord
  cases h : decodeOneTreeHeader k S with
  | none => rfl
  | some td =>
    obtain ⟨t, d⟩ := td
    cases hA : decodeTreeAudit t d with
    | none => simp only [hA, Option.bind, Option.map_none]
    | some a =>
      by_cases hV : SimpleEdgeList t ∧ a.Valid
      · simp only [hA, Option.bind, ite_eq_left hV, Option.map_some]
      · simp only [hA, Option.bind, ite_eq_right hV, Option.map_none]

variable [DecidableEq K]

-- Execute the two tree checks, the leaf check and the exact comparison.
noncomputable def stackRFLocalVerifier (k : Fin 171 ↪ K) : Program K Bool :=
  let l := rfLeafPhaseSlots k
  bind (stackCheckedTrees (rfTreePhaseSlots l)) fun _ =>
    bind (stackPreparedLeafMatch (rfLeafMatchSlots.trans l)) fun _ => stackRFProjectedDistance k

-- Account for each stage by its uniform bound on the original raw word length.
def rfLocalVerifierCost (B : ℕ) : ℕ :=
  (checkedTreeCost B + checkedTreeCost B) +
    (preparedLeafMatchCost (preparedTreeWordBound B) +
      rfProjectedDistanceCost (preparedTreeWordBound B))

-- The exact local computation, independent of how the caller fills the header stacks.
noncomputable def rfLocalAuditResult (k : Fin 171 ↪ K) (S : Store K) : Option Bool :=
  open scoped Classical in
  let p := rfTreePhaseSlots (rfLeafPhaseSlots k)
  (rfAcceptedTreeRecord (rfLeftTreeSlots.trans p) S).bind fun t =>
    (rfAcceptedTreeRecord (rfRightTreeSlots.trans p) S).bind fun s =>
      (bitDecode (α := List ℕ) (S (k 1))).bind fun rows =>
        if IsLeafMatch t.1 s.1 rows then
          (bitDecode (α := Bool) (S (k 4))).map fun sign =>
            decide ((maskDistance t.2.2 s.2.2 rows : ℤ) ≤
              if sign then -(decodeNat (S (k 0)) : ℤ) else (decodeNat (S (k 0)) : ℤ))
        else none

/-- **The entire local RF verifier runs within its uniform budget on every raw header.**

Source: derived here. -/
theorem stackRFLocalVerifier_run (k : Fin 171 ↪ K) (S : Store K) (B : ℕ)
    (he : ∀ i : Fin 171, 16 ≤ i.val → S (k i) = []) (hb : ∀ j, (S j).length ≤ B) :
    (stackRFLocalVerifier k).Runs (rfLocalVerifierCost B) S
      (fun ans _ => ans = rfLocalAuditResult k S) := by
  classical
  let l := rfLeafPhaseSlots k
  let p := rfTreePhaseSlots l
  let L := rfLeftTreeSlots.trans p
  let R := rfRightTreeSlots.trans p
  let F := rfLeafMatchSlots.trans l
  let P := stackCheckedTrees p
  let Q := stackPreparedLeafMatch F
  let Z := stackRFProjectedDistance k
  let D := preparedTreeWordBound B
  let M := checkedTreeCost B + checkedTreeCost B
  let N := preparedLeafMatchCost D
  let E := rfProjectedDistanceCost D
  have hP := stackCheckedTrees_run p S B
    (fun i hi => he (Fin.castLE (by decide : 104 ≤ 171) i) hi) (fun i => hb (p i))
  change Works P M S ((checkedTreeFields L S).bind fun t =>
    (checkedTreeFields R S).map fun s => ((), bothTreesPrepared p S t s)) at hP
  rw [checkedTreeFields_eq_map, checkedTreeFields_eq_map] at hP
  change (bind P (fun _ => bind Q fun _ => Z)).Runs (M + (N + E)) S
    (fun ans _ => ans = (rfAcceptedTreeRecord L S).bind fun t =>
      (rfAcceptedTreeRecord R S).bind fun s =>
        (bitDecode (α := List ℕ) (S (k 1))).bind fun rows =>
          if IsLeafMatch t.1 s.1 rows then
            (bitDecode (α := Bool) (S (k 4))).map fun sign =>
              decide ((maskDistance t.2.2 s.2.2 rows : ℤ) ≤
                if sign then -(decodeNat (S (k 0)) : ℤ) else (decodeNat (S (k 0)) : ℤ))
          else none)
  cases hL : rfAcceptedTreeRecord L S with
  | none =>
    rw [hL] at hP
    have H := bind_none (q := fun _ : Unit => bind Q fun _ => Z) hP
    exact runs_of_failure (H.mono (Nat.le_add_right _ _)) (fun _ => rfl)
  | some tr =>
    cases hR : rfAcceptedTreeRecord R S with
    | none =>
      rw [hL, hR] at hP
      have H := bind_none (q := fun _ : Unit => bind Q fun _ => Z) hP
      exact runs_of_failure (H.mono (Nat.le_add_right _ _)) (fun _ => rfl)
    | some sr =>
      rw [hL, hR] at hP
      obtain ⟨htd, ha, hSimpleT, _⟩ := rfAcceptedTreeRecord_fields hL
      obtain ⟨hsd, hA, hSimpleS, _⟩ := rfAcceptedTreeRecord_fields hR
      have hTreeL := (decodeTreeAudit_guard_mask ha).1
      have hTreeR := (decodeTreeAudit_guard_mask hA).1
      have hQ := stackRFLeafMatch_run l S tr.1 sr.1 tr.2.1 sr.2.1 B hSimpleT hSimpleS htd hsd
        hTreeL hTreeR hb (fun i hi => he (Fin.castLE (by decide : 117 ≤ 171) i)
          (show 16 ≤ i.val from by omega))
      let T := bothTreesPrepared p S tr.1 sr.1
      change Works Q N T ((bitDecode (α := List ℕ) (S (k 1))).bind fun rows =>
        if IsLeafMatch tr.1 sr.1 rows then
          some ((), rfMatchedStore k S tr.1 sr.1 rows) else none) at hQ
      apply bind_some_runs (q := fun _ : Unit => bind Q fun _ => Z) hP
      cases hRows : bitDecode (α := List ℕ) (S (k 1)) with
      | none =>
        rw [hRows] at hQ
        have H := bind_none (q := fun _ : Unit => Z) hQ
        exact runs_of_failure (H.mono (Nat.le_add_right _ _)) (fun _ => rfl)
      | some rows =>
        rw [hRows, Option.bind] at hQ
        by_cases hMatch : IsLeafMatch tr.1 sr.1 rows
        · rw [ite_eq_left hMatch] at hQ
          have hZ := stackRFDistanceFromAudits_run k S tr.1 sr.1 tr.2.1 sr.2.1 tr.2.2 sr.2.2 rows
            B ha hA hSimpleT hMatch htd hsd hRows hb (fun i hi => he i (by omega))
          have H := bind_some_runs (q := fun _ : Unit => Z) hQ hZ
          simpa only [Option.bind, ite_eq_left hMatch] using H
        · rw [ite_eq_right hMatch] at hQ
          have H := bind_none (q := fun _ : Unit => Z) hQ
          apply runs_of_failure (H.mono (Nat.le_add_right _ _))
          intro _
          simp only [Option.bind, ite_eq_right hMatch]

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
