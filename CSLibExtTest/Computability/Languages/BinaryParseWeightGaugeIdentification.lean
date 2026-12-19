/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.BinaryParseWeightGaugeIdentification
public meta import CSLibExt.Computability.Languages.BinaryParseWeightGaugeIdentification

open ParseGauge FreeMagma
private def t : FreeMagma Bool := .mul (.of true) (.of false)
#guard (run id Bool.and (fun _ => 2) (fun _ _ => 3) t).2 == 12
#guard (run id Bool.and (fun _ => 2) (fun _ _ => 3) (plug [(true,t)] t)).2 == 432
private def factor (b : Bool) : Rat := if b then 2 else 1
private def weight (b c : Bool) := factor (b && c)/(factor b*factor c)
#guard (run id Bool.and factor weight t).2 == 1
#guard (run id Bool.and factor weight (.mul (.of true) (.of true))).2 == 2
#guard (run id Bool.and factor weight (plug [(false,.of false)] (.of true))).2 == 1
