/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PairedMinCut.Encoding

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open CSLibExt.Complexity.NPComplete.PairedMinCut
open Encoding

-- A valid mixed three-vertex graph has exactly its two true edges.
example : ((pairs 3).filter fun e => adjBits 3 [true, false, true] e.1 e.2) =
    [(0, 2), (1, 2)] := by decide

example : ((pairs 3).filter fun e => adjBits 3 [true, false, true] e.1 e.2).length = 2 := by
  have h := found_length 3 [true, false, true] (by decide)
  simpa using h

-- The reverse walk returns the base index and the canonical gadget encoding in original order.
example : Walk.emitPrefix 3 4 9 3 [true, false, true].reverse 6 [] =
    (4, bitEncode (gadgets 3 4 9 4 [(0, 2), (1, 2)])) := by
  have hfound : (pairs 3).filter (fun e => adjBits 3 [true, false, true] e.1 e.2) =
      [(0, 2), (1, 2)] := by decide
  have h := walk_bridge 3 4 9 6 [true, false, true] [] (by decide) (by decide)
  simpa [hfound] using h

-- No true edges yields no gadget frames and leaves the base index unchanged.
example : Walk.emitPrefix 0 1 1 0 [] 1 [] = (1, []) := by
  have h := walk_bridge_valid 0 1 1 [] [] (by decide)
  have hnil : bitEncode ([] : List WeightedEdge) = [] := rfl
  simpa [pairs, hnil] using h

-- The final tuple puts the framed edge list between its framed header and raw bound.
example (N B : ℕ) (E₁ E₂ : List WeightedEdge) :
    bitEncode ((N, E₁ ++ E₂, B) : Instance) =
      delimit (Computability.encodeNat N) ++
        (delimit (bitEncode E₁ ++ bitEncode E₂) ++ Computability.encodeNat B) :=
  bitEncode_instance_split N B E₁ E₂
