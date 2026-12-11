/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.ClosureSound
public import MathlibExt.Combinatorics.FourColor.Reducibility.Check
public import MathlibExt.Combinatorics.FourColor.Reducibility.Trace3Spec
public import MathlibExt.Combinatorics.FourColor.CfReducible
public import MathlibExt.Combinatorics.FourColor.CfColor
public import MathlibExt.Combinatorics.FourColor.CfContractSpec

/-!
# Soundness of the reducibility check

`checkConfig fuel cf = true` implies that `cf` is reducible, given the properties of the
conversion network for its ring size (`NetOK`). The ring traces of a configuration map are the
trace set of its program (`ringTraceSet_cpmap`), and the contract ring traces of a configuration
are ring traces of its contracted map (`contractProg_spec`).

## Main definitions

* `MetaMathlibExt.FourColor.Kempe.NetOK`: the conversion network for ring size `n` is
  well formed and gives every packed group the slot structure, and the matching programs pass
  their checks.

## Main results

* `MetaMathlibExt.FourColor.ringTrace_of_mem_progTraces`,
  `MetaMathlibExt.FourColor.mem_progTraces_of_ringTrace`: program traces are ring traces.
* `MetaMathlibExt.FourColor.checkConfig_sound_of`: soundness of `checkConfig`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Trace3 ConvNet Kempe

namespace Kempe

/-- **Correct networks for ring size `n`**: `netFor n` is well formed, every packed group
`2 (i + 1)` (`i < n / 2`) has the slot structure, the matching programs pass `progCheck`, and
`2 ≤ n`. -/
structure NetOK (n : ℕ) : Prop where
  two_le : 2 ≤ n
  wf : Wf (netFor n)
  group : ∀ i < n / 2, GroupOK n (netFor n) (2 * (i + 1))
  prog : ∀ i < n / 2, progCheck (2 * (i + 1)) = true

end Kempe

/-- **Program traces are ring traces** (from `ringTraceSet_cpmap`). -/
theorem ringTrace_of_mem_progTraces {cp : Cprog} {et : Colseq} (h : et ∈ progTraces cp) :
    Hypermap.RingTrace ((cpmap cp).map.cpring (cpmap cp).pt) et := by
  rw [← ringTraceSet_cpmap] at h
  exact h

/-- **Ring traces are program traces** (from `ringTraceSet_cpmap`). -/
theorem mem_progTraces_of_ringTrace {cp : Cprog} {et : Colseq}
    (h : Hypermap.RingTrace ((cpmap cp).map.cpring (cpmap cp).pt) et) : et ∈ progTraces cp := by
  rw [← ringTraceSet_cpmap]
  exact h

/-- **Shortened program trace sets**: if the canonical trace set of `cp` has `n > 0` digits,
the shortened bitset of `dropLast` represents `progTraces cp`. -/
theorem tracesB_dropLast_ofProg {n : ℕ} (hn : 0 < n) {cp : Cprog} (hD : (ofProg cp).D = n) :
    tracesB n (dropLast n (ofProg cp).vec) = progTraces cp := by
  rw [tracesB_dropLast hn (by rw [(ofProg_canonical _).1, hD]) hD
    (by rw [← hD]; exact (ofProg_canonical _).2), ofProg_traces]
  intro et het; rw [ofProg_traces] at het; exact progTraces_valid _ et het

/-- **Soundness of the reducibility check**: if `checkConfig fuel cf = true` and the network for
the ring size of `cf` is correct, then `cf` is reducible. -/
theorem checkConfig_sound_of {fuel : ℕ} {cf : Config} (h : checkConfig fuel cf = true)
    (hnet : NetOK (cprsize cf.prog)) : cfreducible cf := by
  unfold checkConfig at h
  split at h
  · simp at h
  rename_i cpc hcpc
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, htD⟩, hcD⟩, hcl⟩ := h
  set n := cprsize cf.prog with hn
  obtain ⟨hvalid, -, hcc⟩ := contractProg_spec hcpc
  have hn0 : 0 < n := by have := hnet.two_le; omega
  refine ⟨hvalid, fun et het => ?_⟩
  have hmem := mem_progTraces_of_ringTrace (hcc et het)
  rw [← tracesB_dropLast_ofProg hn0 hcD] at hmem
  refine closure_sound hnet.wf hnet.two_le hnet.group hnet.prog _ _ hcl ?_ et hmem
  intro o ho hv
  rw [testBit_apply hnet.wf] at ho
  apply kempeCoclosure_of_mem
  have : packedTrace n (netFor n) o ∈ tracesB n (dropLast n (ofProg cf.prog).vec) :=
    ⟨pos (netFor n) o, hv.1, ho, hv.2, rfl⟩
  rw [tracesB_dropLast_ofProg hn0 htD] at this
  rw [cfring, List.reverse_reverse]
  exact ringTrace_of_mem_progTraces this

end MetaMathlibExt.FourColor
