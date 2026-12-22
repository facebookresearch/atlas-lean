/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ClockedSilenceTranscripts
public meta import MathlibExt.Complexity.ClockedSilenceTranscripts

open SlotTranscript
#guard (active (fun i : Fin 4 => if i=1 then some false else none)).card == 1
example : Fintype.card {w : Fin 4 → Option Bool // (active w).card=2} = 24 := (capacity 4 2).1
example : Fintype.card {w : Fin 2 → Option Bool // (active w).card=3} = 0 := (capacity 2 3).1
