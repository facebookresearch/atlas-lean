/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseFanoutDeadlineCount
public meta import CSLibExt.Computability.Languages.ParseFanoutDeadlineCount

open ParseFanout FreeMagma
private def t : FreeMagma Unit := .mul (.mul (.of ()) (.of ())) (.of ())
#guard clock t == 3
#guard ways t 3 == 2
#guard ways t 4 == 4
private def spine : Nat → FreeMagma Unit | 0 => .of () | k+1 => .mul (spine k) (.of ())
#guard clock (.mul (spine 5) t) == 7
#guard ways (.mul (spine 5) t) 7 > ways (spine 5) 6 * ways t 3
