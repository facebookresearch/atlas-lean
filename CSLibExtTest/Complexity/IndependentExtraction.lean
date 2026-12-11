/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.IndependentExtraction
meta import CSLibExt.Complexity.IndependentExtraction
import Mathlib.Data.List.Sublists
meta import Mathlib.Data.List.Sublists

/-! # Reindexing induced subgraphs must not turn a removed vertex into a new isolated choice -/
open Cslib.Complexity.IndependentExtraction
private def field (s : List Bool) := ((s.takeWhile id).length,(s.dropWhile id).drop 1)
private def dec (s : List Bool) :=
  let (n,r) := field s; let (k,m) := field r
  m.length == n*n && (List.range n).sublists.any fun xs => k ≤ xs.length &&
    xs.all fun i => xs.all fun j => !(m[i*n+j]?.getD true)
private def path (i j : Fin 4) := i.val+1 == j.val || j.val+1 == i.val
private def star (i j : Fin 5) := i != j && (i.val == 2 || j.val == 2)
private def complete (i j : Fin 3) := i != j
#guard !dec (packet path 3) && dec (packet path 2)
#guard (recover path dec).1.map Fin.val == [1,3]
#guard (recover star dec).1.map Fin.val == [0,1,3,4]
#guard (recover complete dec).1.map Fin.val == [2]
#guard (recover (n := 3) (fun _ _ => false) dec).1.map Fin.val == [0,1,2]
#guard (recover (n := 0) (fun _ _ => false) dec) == ([],[])
#guard ((recover path dec).2.take 3) == [packet path 4,packet path 3,packet path 2]
#guard !((recover path dec).2.any fun q => q.length > 26)
#guard (recover path dec).2.length ≤ 8
