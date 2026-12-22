/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.MaskedSquareChallenge
public meta import CSLibExt.Complexity.MaskedSquareChallenge

import Mathlib.Data.ZMod.Basic
open SquareChallenge Cslib.Crypto.PublicKey.GoldwasserMicali
private abbrev U := (ZMod 5)ˣ
example : hits (1 : U) (fun _ => true) = Fintype.card U := (challenge (1:U)).2 ⟨1,by simp⟩ _
example : encryptBit (Multiplicative.ofAdd (1 : ZMod 4)) true (Multiplicative.ofAdd 2) =
    Multiplicative.ofAdd 1 := by decide
