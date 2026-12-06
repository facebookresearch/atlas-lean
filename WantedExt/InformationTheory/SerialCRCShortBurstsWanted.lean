/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.UnreflectedSerialCRC

/-! # Bit-serial CRC detection of short bursts -/

@[expose] public section

namespace InformationTheory

open CSLibExt.Coding.UnreflectedSerialCRC
open Cslib.CodingTheory.CRC

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- A zero-initialized, unreflected bit-serial CRC check with a monic binary generator of
degree `r ≥ 1` and constant coefficient `1` accepts an encoded frame and rejects every nonzero
burst of length at most `r` within its `n` positions. Frames are read most significant bit first,
without appending zeros; acceptance means that the register state is zero.

Sources: W. W. Peterson and D. T. Brown, "Cyclic codes for error detection", Proceedings of the
IRE 49(1):228–235, 1961; S. Lin and D. J. Costello, Error Control Coding, 2nd edition,
Pearson Prentice Hall, 2004, Chapter 5. -/
theorem_wanted serialCRCDetectsShortBursts
    (g : Polynomial (ZMod 2)) (r n : ℕ) (hg : g.Monic) (hr : g.natDegree = r)
    (hr_pos : 1 ≤ r) (hg0 : g.coeff 0 = 1) (m : Polynomial (ZMod 2))
    (frame : List Bool) (hframe_length : frame.length = n)
    (hcode : messagePoly frame = encode g m) :
    runRegister r (g.toBitVec r) frame = 0 ∧
      ∀ (e : Polynomial (ZMod 2)) (he : e ≠ 0) (hburst : IsBurstLE e r)
        (hwithin : ∀ i ∈ e.support, i < n) (received : List Bool)
        (hreceived_length : received.length = n)
        (hreceived : messagePoly received = encode g m + e),
        runRegister r (g.toBitVec r) received ≠ 0

end InformationTheory
