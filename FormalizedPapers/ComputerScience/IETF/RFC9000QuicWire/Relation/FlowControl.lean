/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Spec.FlowControl
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Model.FlowControl

/-!
# mvfst flow control and final size against RFC 9000 §4

On every state that satisfies the invariants the receive path maintains (offsets and
limits below 2^62, the largest offset within the stream limit, the connection count
within its limit, the final size at least the largest offset), mvfst's STREAM checks
agree with §4.1 and §4.5; its RESET_STREAM checks agree except that a changed final
size is STREAM_STATE_ERROR where §4.5 says FINAL_SIZE_ERROR (SHOULD). MAX_DATA and
MAX_STREAM_DATA are monotone (§4.1), the limits mvfst advertises never decrease and
stay variable-length integers, and on an Open receive side stream flow control enforces
the §19.8 bound.
-/

namespace Quic.Relation

open Quic.Mvfst Quic.Spec

/-- mvfst's receive result agrees with the RFC verdict. -/
def AgreesRecv : Except Code (StreamRecv × Nat) → Except (List Code) (RecvState × Nat) → Prop
  | .ok (m, sum), .ok (s, cs) =>
    m.finalReadOffset = s.finalSize ∧ m.maxOffsetObserved = s.largest ∧ sum = cs
  | .error e, .error allowed => e ∈ allowed
  | _, _ => False

theorem increment_ok {a d : Nat} (h : a + d < 2 ^ 64) :
    incrementWithOverFlowCheck a d = .ok (a + d) := by
  unfold incrementWithOverFlowCheck uint64Max
  rw [ite_eq_right (by omega_nc)]

/-- `updateFlowControlOnStreamData` below the `uint64_t` range: the §4.1 checks. -/
theorem updateFlowControlOnStreamData_eq {sa cs ca prev e : Nat} (h : cs + e < 2 ^ 64) :
    updateFlowControlOnStreamData sa cs ca prev e =
      if sa < e then .error .FLOW_CONTROL_ERROR
      else if cs + (max prev e - prev) > ca then .error .FLOW_CONTROL_ERROR
      else .ok (cs + (max prev e - prev)) := by
  unfold updateFlowControlOnStreamData
  have hd : max prev e - prev ≤ e := by omega_nc
  simp only [increment_ok (show cs + (max prev e - prev) < 2 ^ 64 by omega_nc)]

/-- The receive-path invariants: values below 2^62, the largest offset within the
stream limit, the connection count within its limit, and a known final size between
the largest offset and the stream limit. -/
structure RecvInv (fro : Option Nat) (mo cs sa ca : Nat) : Prop where
  mo_le : mo ≤ sa
  sa_lt : sa < 2 ^ 62
  cs_le : cs ≤ ca
  ca_lt : ca < 2 ^ 62
  final : ∀ f, fro = some f → mo ≤ f ∧ f ≤ sa

/-- STREAM data (§4.1, §4.5): on every state satisfying `RecvInv` and every frame with
offset and length below 2^62, mvfst's checks agree with `receiveStream`. -/
theorem appendStreamData_agrees (fro : Option Nat) (mo cs sa ca off len : Nat) (fin : Bool)
    (inv : RecvInv fro mo cs sa ca) (hoff : off < 2 ^ 62) (hlen : len < 2 ^ 62) :
    AgreesRecv (appendStreamData ⟨fro, mo⟩ sa cs ca off len fin)
      (receiveStream ⟨mo, fro⟩ cs sa ca off len fin) := by
  obtain ⟨hmo, hsa, hcs, hca, hfin⟩ := inv
  unfold appendStreamData receiveStream
  simp only [updateFlowControlOnStreamData_eq (show cs + (off + len) < 2 ^ 64 by omega_nc)]
  by_cases h0 : len = 0 ∧ fin = false
  · obtain ⟨rfl, rfl⟩ := h0
    simp [AgreesRecv]
  · have h0' : (!fin && decide (len = 0)) = false := by
      cases fin <;> simp_all
    simp only [h0', h0, Bool.false_eq_true, ite_false]
    cases fro with
    | none =>
      cases fin <;>
      by_cases c1 : sa < off + len <;>
      by_cases c2 : cs + (max mo (off + len) - mo) > ca <;>
      by_cases c3 : mo > off + len <;>
      simp [AgreesRecv, errorsOf, c1, c2, c3, -Nat.left_eq_add] <;> omega_nc
    | some f =>
      obtain ⟨hmf, hfs⟩ := hfin f rfl
      by_cases c3 : off + len = f
      · subst c3
        cases fin <;>
        by_cases c1 : sa < off + len <;>
        by_cases c2 : cs + (max mo (off + len) - mo) > ca <;>
        by_cases c5 : mo > off + len <;>
        simp [AgreesRecv, errorsOf, c1, c2, c5, -Nat.left_eq_add] <;> omega_nc
      · have c3' : ¬f = off + len := fun h => c3 h.symm
        cases fin <;>
        by_cases c1 : sa < off + len <;>
        by_cases c2 : cs + (max mo (off + len) - mo) > ca <;>
        by_cases c4 : off + len > f <;>
        by_cases c5 : mo > off + len <;>
        simp [AgreesRecv, errorsOf, c1, c2, c3, c3', c4, c5, -Nat.left_eq_add] <;> omega_nc

/-- RESET_STREAM (§4.5, §19.4) on a stream not reset before, where the application has
read at most the data received (or everything up to a consumed FIN): mvfst agrees with
`receiveReset`, except that a Final Size different from a known final size is
STREAM_STATE_ERROR, where §4.5 says FINAL_SIZE_ERROR (SHOULD). -/
theorem onResetQuicStream_agrees_or (fro : Option Nat) (mo cs sa ca cro fs : Nat)
    (inv : RecvInv fro mo cs sa ca) (hfs : fs < 2 ^ 62)
    (hcro : cro ≤ mo ∨ (fro = some mo ∧ cro = mo + 1)) :
    AgreesRecv (onResetQuicStream ⟨fro, mo⟩ cro sa cs ca fs)
        (receiveReset ⟨mo, fro⟩ cs sa ca fs) ∨
      (onResetQuicStream ⟨fro, mo⟩ cro sa cs ca fs = .error .STREAM_STATE_ERROR ∧
        ∃ f allowed, fro = some f ∧ f ≠ fs ∧ receiveReset ⟨mo, fro⟩ cs sa ca fs = .error allowed ∧
          Code.FINAL_SIZE_ERROR ∈ allowed) := by
  obtain ⟨hmo, hsa, hcs, hca, hfin⟩ := inv
  unfold onResetQuicStream receiveReset
  simp only [updateFlowControlOnStreamData_eq (show cs + fs < 2 ^ 64 by omega_nc)]
  cases fro with
  | none =>
    left
    have hc : cro ≤ mo := by
      rcases hcro with h | ⟨h, _⟩
      · exact h
      · cases h
    by_cases c3 : mo > fs
    · simp [AgreesRecv, errorsOf, c3, -Nat.left_eq_add]
    rw [Nat.max_eq_right (by omega_nc : mo ≤ fs)]
    by_cases c1 : sa < fs <;>
    by_cases c2 : cs + (fs - mo) > ca <;>
    by_cases c4 : cro > fs <;>
    simp [AgreesRecv, errorsOf, c1, c2, c3, c4, -Nat.left_eq_add] <;> omega_nc
  | some f =>
    obtain ⟨hmf, hfsa⟩ := hfin f rfl
    have hc : cro ≤ mo ∨ (f = mo ∧ cro = mo + 1) := by
      rcases hcro with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨Option.some.inj h, h'⟩
    by_cases c0 : f = fs
    · subst c0
      left
      by_cases c3 : mo > f
      · simp [AgreesRecv, errorsOf, c3, -Nat.left_eq_add]
      rw [Nat.max_eq_right (by omega_nc : mo ≤ f)]
      by_cases c1 : sa < f <;>
      by_cases c2 : cs + (f - mo) > ca <;>
      by_cases c4 : cro > f <;>
      simp [AgreesRecv, errorsOf, c1, c2, c3, c4, -Nat.left_eq_add] <;> omega_nc
    · right
      refine ⟨by simp [c0], f, errorsOf true (decide (fs > sa) || decide (cs + (fs - mo) > ca)),
        rfl, c0, by simp [c0], by simp [errorsOf]⟩

private theorem not_of_ite_error_eq_ok {α ε : Type} {c : Prop} [Decidable c] {e : ε} {x v : α}
    (h : (if c then Except.error e else Except.ok x) = Except.ok v) : ¬c := by
  intro hc; rw [ite_eq_left hc] at h; cases h

/-- §19.8 end to end: an accepted STREAM frame with data or FIN ends at most at the
stream limit, so with limits that are variable-length integers it never delivers past
2^62 - 1 (FLOW_CONTROL_ERROR is one of the two codes §19.8 allows). These checks run on an
Open receive side; a Closed one drops STREAM frames (`terminal_absorbing`, F7a). -/
theorem streamData_bound {fro : Option Nat} {mo cs sa ca off len : Nat} {fin : Bool}
    {r : StreamRecv × Nat} (inv : RecvInv fro mo cs sa ca) (hoff : off < 2 ^ 62)
    (hlen : len < 2 ^ 62) (hdata : ¬(len = 0 ∧ fin = false))
    (h : appendStreamData ⟨fro, mo⟩ sa cs ca off len fin = .ok r) :
    off + len ≤ sa ∧ off + len ≤ maxStreamOffset := by
  have hsa := inv.sa_lt
  have hag := appendStreamData_agrees fro mo cs sa ca off len fin inv hoff hlen
  rw [h] at hag
  obtain ⟨m, sum⟩ := r
  cases hs : receiveStream ⟨mo, fro⟩ cs sa ca off len fin with
  | error a => rw [hs] at hag; exact absurd hag (by simp [AgreesRecv])
  | ok v =>
    unfold receiveStream at hs
    rw [ite_eq_right hdata] at hs
    have hC := not_of_ite_error_eq_ok hs
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hC
    unfold maxStreamOffset
    omega_nc

/-- The crypto buffer limit: an accepted CRYPTO frame ends within 256 KiB of the read
offset. -/
theorem cryptoBufferCheck_bound {cro off len : Nat} (h : cryptoBufferCheck cro off len = .ok ()) :
    off + len ≤ cro + kDefaultMaxCryptoStreamBufferSize := by
  unfold cryptoBufferCheck at h
  by_cases c : off + len > cro ∧ off + len - cro > kDefaultMaxCryptoStreamBufferSize
  · simp [c.1, c.2] at h
  · omega_nc

/-- §19.6 through the crypto buffer limit: an accepted CRYPTO frame ends at or below
2^62 - 1 whenever the read offset is at most 2^62 - 1 - 256 KiB. The read offset counts
handshake bytes already delivered; above that bound the check alone does not enforce
§19.6 (`QuicWireTest.FlowControl.crypto_bound_needs_read_offset`). -/
theorem cryptoBufferCheck_bound_abs {cro off len : Nat} (h : cryptoBufferCheck cro off len = .ok ())
    (hcro : cro + kDefaultMaxCryptoStreamBufferSize ≤ maxStreamOffset) :
    off + len ≤ maxStreamOffset :=
  Nat.le_trans (cryptoBufferCheck_bound h) hcro

/-- §4.1: a MAX_DATA value that does not increase the limit is ignored. -/
theorem handleConnWindowUpdate_eq (limit received : Nat) :
    handleConnWindowUpdate limit received = updateLimit limit received := by
  unfold handleConnWindowUpdate updateLimit
  by_cases h : limit ≤ received
  · rw [ite_eq_left h, Nat.max_eq_right h]
  · rw [ite_eq_right h, Nat.max_eq_left (by omega_nc)]

/-- §4.1 for MAX_STREAM_DATA while the stream can still send; after a reset or once
closed the value is ignored. -/
theorem handleStreamWindowUpdate_eq (st : StreamSendState) (limit received : Nat) :
    handleStreamWindowUpdate st limit received =
      if st = .Closed ∨ st = .ResetSent then limit else updateLimit limit received := by
  unfold handleStreamWindowUpdate
  split
  · rfl
  · exact handleConnWindowUpdate_eq limit received

/-- The limit mvfst advertises never decreases (§4.1: a receiver cannot renege) and is
a variable-length integer. -/
theorem generateMaxData_bounds (readOffset windowSize advertised : Nat)
    (h : advertised ≤ kMaxVarInt) :
    advertised ≤ generateMaxData readOffset windowSize advertised ∧
      generateMaxData readOffset windowSize advertised ≤ kMaxVarInt := by
  unfold generateMaxData
  constructor
  · rw [Nat.le_min]; exact ⟨h, Nat.le_max_right _ _⟩
  · exact Nat.min_le_left _ _

end Quic.Relation
