/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.BinaryParseContextOutsideMass
public meta import CSLibExt.Computability.Languages.BinaryParseContextOutsideMass

open ParseHole
private def term (q a : Bool) := (decide (q=a)).toNat
private def rule (q i j : Bool) := (decide (q=xor i j)).toNat
#guard inside term rule (.node (.leaf true) (.leaf false)) true == 1
#guard outside term rule (.left .hole (.leaf true)) (fun b => b.toNat) false == 1
