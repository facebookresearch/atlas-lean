/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Examples.Fixtures
import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Relation

/-!
The conformance theorems' hypotheses hold on a concrete zone, so the theorems are not vacuous:
`ZoneOk`, `QueryOk`, `ValidSampler` and a positive CNAME chain, each instantiated.
-/

namespace DnsTest

open Dns

/-- A zone with an apex, an address and an alias of it. -/
def small : Zone :=
  [soa "example", rr "example" RRType.NS, rr "www.example" RRType.A, cname "alias.example" "www.example"]

theorem small_zone : zoneOf (storeOf small) zeroId = small := by decide +kernel

private theorem owner_of_any {z : Zone} {n : Name} {p : RR → Bool} (h : (rrsAt z n).any p = true) :
    n ∈ z.map (·.owner) := by
  obtain ⟨r, hr, -⟩ := List.any_eq_true.mp h
  obtain ⟨hz, he⟩ := List.mem_filter.mp hr
  exact List.mem_map.mpr ⟨r, hz, by simpa using he⟩

/-- `ZoneOk.delegationTop` at one name, as a Boolean. -/
def delegOk (z : Zone) : Name → Bool
  | [] => true
  | _ :: t => match nearest (isCut z) t with
    | some p => isApex z p
    | none => true

theorem small_ok : ZoneOk (storeOf small) zeroId := by
  have fin : ∀ n ∈ small.map (·.owner),
      (isApex small n = true → isCut small n = true) ∧
      (isCut small n = true → (nearest (isApex small) n).isSome) ∧
      ((rrsAt small n).any (fun r => decide (r.rtype = RRType.CNAME)) = true →
        (rrsAt small n).length = 1) ∧
      (isCut small n = true → isApex small n = false → delegOk small n = true) := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, by decide +kernel⟩ <;> rw [small_zone]
  · exact fun n h => (fin n (owner_of_any h)).1 h
  · exact fun n h => (fin n (owner_of_any h)).2.1 h
  · intro l t p h ha hp
    have := (fin _ (owner_of_any h)).2.2.2 h ha
    simp only [delegOk, hp] at this; exact this
  · exact fun n h => (fin n (owner_of_any h)).2.2.1 h

theorem www_ok : QueryOk (zoneOf (storeOf small) zeroId) (nm "www.example") := by
  rw [small_zone]
  have he : «exists» small (nm "www.example") = true := by decide +kernel
  refine ⟨by decide +kernel, fun _ => by decide +kernel, ?_, ?_, ?_⟩ <;> intros <;> simp_all

theorem firstK_valid : ValidSampler firstK := fun k l =>
  ⟨by simp [firstK], l.take k, List.take_sublist _ _, List.Perm.refl _⟩

/-- `step_conforms` applies to `www.example A`. -/
example : step firstK 1 (storeOf small) zeroId (nm "www.example") RRType.A =
    (lookup (zoneOf (storeOf small) zeroId) (nm "www.example") RRType.A).toStep firstK 1
      (nm "www.example") :=
  step_conforms small_ok www_ok (by decide) firstK 1

/-- `serve_chain_conforms` applies to the alias: the RFC chain is positive and FBDNS sends it. -/
example : ∃ pre last, pre ++ last = [cname "alias.example" "www.example", rr "www.example" RRType.A] ∧
    serve chasing firstK (storeOf small) oneLoc ⟨nm "alias.example", RRType.A, false⟩ =
      .reply RCode.noError true (pre ++ arrange firstK 1 last) [] := by
  have hT : ∀ t, (∃ r ∈ zoneOf (storeOf small) zeroId, r.rtype = RRType.CNAME ∧ r.data = .target t) →
      QueryOk (zoneOf (storeOf small) zeroId) t := by
    intro t ⟨r, hr, _, hd⟩
    rw [small_zone] at hr
    simp only [small, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [soa, rr, cname] at hd
    subst hd; exact www_ok
  have hq : QueryOk (zoneOf (storeOf small) zeroId) (nm "alias.example") := by
    rw [small_zone]
    refine ⟨by decide +kernel, fun _ => by decide +kernel, ?_, ?_, ?_⟩ <;> intros <;>
      simp_all [show «exists» small (nm "alias.example") = true by decide +kernel]
  have hch : chain .original (zoneOf (storeOf small) zeroId) RRType.A (chasing.maxHops + 1) [] []
      (nm "alias.example") = .response ⟨RCode.noError, true,
        [cname "alias.example" "www.example", rr "www.example" RRType.A], []⟩ := by decide +kernel
  obtain ⟨pre, last, hans, h⟩ := serve_chain_conforms (cfg := chasing) (sample := firstK)
    (sel := oneLoc) (q := ⟨nm "alias.example", RRType.A, false⟩) .original small_ok
    (fun _ => rfl) rfl (Or.inl rfl) firstK_valid (by decide) (by decide) hq hT hch rfl
  exact ⟨pre, last, hans.symm, h⟩

end DnsTest
