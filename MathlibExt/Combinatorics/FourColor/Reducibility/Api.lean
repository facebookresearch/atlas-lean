/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.NetOK

/-!
# Checkpointed reducibility checks

The reducibility check of a configuration can be split into segments: the packed state after
some Kempe rounds (`checkRounds`) can be stated as a literal and checked separately, then the
closure loop finished from it (`checkFrom`). This file gives the invariant that makes each
segment sound, and the reducibility theorems for ring sizes 6 to 14, where the conversion
networks are known to be correct (`Kempe.netOK`).

## Main definitions

* `MetaMathlibExt.FourColor.CheckInv`: every valid trace stored in a packed state is in the
  Kempe co-closure of the ring traces of the configuration.

## Main results

* `MetaMathlibExt.FourColor.cfreducible_of_check`: a passing check proves reducibility.
* `MetaMathlibExt.FourColor.checkInv_start`, `MetaMathlibExt.FourColor.checkInv_step`,
  `MetaMathlibExt.FourColor.cfreducible_of_fin`: the same for a check split into segments.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Trace3 ConvNet Kempe

/-- **The invariant of the check**: every valid trace stored in the packed state `r` (ring size
`n = cprsize cf.prog`) is in the Kempe co-closure of the ring traces of `cfmap cf`. -/
def CheckInv (cf : Config) (r : ℕ) : Prop :=
  ∀ o, r.testBit o = true → PValid (cprsize cf.prog) (netFor (cprsize cf.prog)) o →
    KempeCoclosure (Hypermap.RingTrace (cfring cf).reverse)
      (packedTrace (cprsize cf.prog) (netFor (cprsize cf.prog)) o)

/-- **A round preserves co-closure membership**: if every valid trace stored in `r` is in the
Kempe co-closure of `P`, so is every valid trace stored in `round n (netFor n) r`. -/
theorem round_inv {n : ℕ} (hn : NetOK n) {P : Colseq → Prop} {r : ℕ}
    (hr : ∀ o, r.testBit o = true → PValid n (netFor n) o →
      KempeCoclosure P (packedTrace n (netFor n) o)) :
    ∀ o, (round n (netFor n) r).testBit o = true → PValid n (netFor n) o →
      KempeCoclosure P (packedTrace n (netFor n) o) := by
  have hpass := pass_sound hn.group hn.prog (K := KempeCoclosure P)
    (fun c hc => kempeCoclosure_of_cover hc) hr
  intro o ho hv
  rw [round, testBit_apply hn.wf] at ho
  have het : packedTrace n (netFor n) o ∈
      tracesB n (orbit (n - 1) (applyInv (netFor n) (pass n r))) :=
    ⟨pos (netFor n) o, hv.1, ho, hv.2, rfl⟩
  obtain ⟨g, et', het', he⟩ := tracesB_orbit _ het
  obtain ⟨o', ho', hv', rfl⟩ := (tracesB_applyInv hn.wf _ et').mp het'
  rw [he]
  exact kempeCoclosure_permt (hpass o' ho' hv') g

/-- **Rounds preserve the invariant.** -/
theorem checkInv_checkRounds {cf : Config} (hn : NetOK (cprsize cf.prog)) :
    ∀ (j r : ℕ), CheckInv cf r → CheckInv cf (checkRounds cf j r) := by
  intro j
  induction j with
  | zero => intro r h; exact h
  | succ j ih =>
    intro r h
    exact ih _ (round_inv hn h)

/-- **The start of the check**: `checkStart cf = some (n, c, r₀)` exactly when the contract
program `cpc` exists and passes the structural tests, with `c` and `r₀` the shortened contract
set and the packed configuration set. -/
theorem checkStart_spec {cf : Config} {n c r₀ : ℕ} (h : checkStart cf = some (n, c, r₀)) :
    ∃ cpc, contractProg cf = some cpc ∧ n = cprsize cf.prog ∧
      (ofProg cf.prog).D = n ∧ (ofProg cpc).D = n ∧
      c = dropLast n (ofProg cpc).vec ∧
      r₀ = apply (netFor n) (dropLast n (ofProg cf.prog).vec) := by
  unfold checkStart at h
  split at h
  · simp at h
  rename_i cpc hcpc
  dsimp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨cpc, hcpc, rfl, hc.1.2, hc.2, rfl, rfl⟩

/-- **The start state satisfies the invariant.** -/
theorem checkInv_checkStartSet {cf : Config} (hn : NetOK (cprsize cf.prog)) :
    CheckInv cf (checkStartSet cf) := by
  unfold checkStartSet
  rcases hs : checkStart cf with _ | ⟨n, c, r₀⟩
  · intro o ho; simp at ho
  · obtain ⟨cpc, -, rfl, htD, -, -, rfl⟩ := checkStart_spec hs
    intro o ho hv
    simp only [Option.map_some, Option.getD_some] at ho
    rw [testBit_apply hn.wf] at ho
    apply kempeCoclosure_of_mem
    have : packedTrace (cprsize cf.prog) (netFor (cprsize cf.prog)) o ∈
        tracesB (cprsize cf.prog) (dropLast (cprsize cf.prog) (ofProg cf.prog).vec) :=
      ⟨pos _ o, hv.1, ho, hv.2, rfl⟩
    rw [tracesB_dropLast_ofProg (by have := hn.two_le; omega) htD] at this
    rw [cfring, List.reverse_reverse]
    exact ringTrace_of_mem_progTraces this

/-- **A finished segment proves reducibility**: if the invariant holds for the packed state `r`
and the closure loop succeeds from `r`, the configuration is reducible. -/
theorem cfreducible_of_checkFrom {cf : Config} {fuel r : ℕ} (hn : NetOK (cprsize cf.prog))
    (hr : CheckInv cf r) (h : checkFrom fuel cf r = true) : cfreducible cf := by
  unfold checkFrom at h
  rcases hs : checkStart cf with _ | ⟨n, c, r₀⟩
  · rw [hs] at h; simp at h
  rw [hs] at h
  obtain ⟨cpc, hcpc, rfl, -, hcD, rfl, -⟩ := checkStart_spec hs
  obtain ⟨hvalid, -, hcc⟩ := contractProg_spec hcpc
  refine ⟨hvalid, fun et het => ?_⟩
  have hmem := mem_progTraces_of_ringTrace (hcc et het)
  rw [← tracesB_dropLast_ofProg (by have := hn.two_le; omega) hcD] at hmem
  exact closure_sound hn.wf hn.group hn.prog _ _ h hr et hmem

/-- **The reducibility check proves reducibility**: if the ring size of `cf` is between 6 and
14 and `checkConfig fuel cf = true`, then `cf` is reducible. -/
theorem cfreducible_of_check {cf : Config} {fuel : ℕ} (h6 : 6 ≤ cprsize cf.prog)
    (h14 : cprsize cf.prog ≤ 14) (h : checkConfig fuel cf = true) : cfreducible cf :=
  checkConfig_sound_of h (netOK h6 h14)

/-- **The start of a segmented check satisfies the invariant**: if the ring size of `cf` is
between 6 and 14, then `CheckInv cf (checkStartSet cf)`. -/
theorem checkInv_start {cf : Config} (h6 : 6 ≤ cprsize cf.prog) (h14 : cprsize cf.prog ≤ 14) :
    CheckInv cf (checkStartSet cf) :=
  checkInv_checkStartSet (netOK h6 h14)

/-- **A checkpoint segment preserves the invariant**: if the ring size of `cf` is between 6 and
14, `CheckInv cf r` and `checkRounds cf j r = r'`, then `CheckInv cf r'`. -/
theorem checkInv_step {cf : Config} {j r r' : ℕ} (h6 : 6 ≤ cprsize cf.prog)
    (h14 : cprsize cf.prog ≤ 14) (hr : CheckInv cf r) (he : checkRounds cf j r = r') :
    CheckInv cf r' :=
  he ▸ checkInv_checkRounds (netOK h6 h14) j r hr

/-- **The last segment proves reducibility**: if the ring size of `cf` is between 6 and 14,
`CheckInv cf r` and `checkFrom fuel cf r = true`, then `cf` is reducible. -/
theorem cfreducible_of_fin {cf : Config} {fuel r : ℕ} (h6 : 6 ≤ cprsize cf.prog)
    (h14 : cprsize cf.prog ≤ 14) (hr : CheckInv cf r) (h : checkFrom fuel cf r = true) :
    cfreducible cf :=
  cfreducible_of_checkFrom (netOK h6 h14) hr h

end MetaMathlibExt.FourColor
