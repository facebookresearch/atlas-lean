/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding

/-! # Pure functions of the bit-level reduction pipeline

The functions here are the exact bit-level maps whose polynomial-time computability the
machine layer proves. Their correctness against the cube and CNF semantics is proved separately.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding

/-- The rows forcing a balanced center of pair structure; the number `n` of variables is the
length of the unary input `u`. -/
def forcingRowsFn (u : List Bool) : List (List Bool) :=
  let n := u.length
  let T := 4 * (n + 1)
  [List.replicate T false, List.replicate T true] ++
    (List.range (2 * (n + 1))).flatMap (fun P =>
      [(List.range T).map (fun q => decide (q / 2 = P)),
        (List.range T).map (fun q => !decide (q / 2 = P))]) ++
    (List.range n).map (fun j => (List.range T).map (fun q => decide (q = 4 * j + 2))) ++
    [(List.range T).map (fun q => decide (q = 4 * n + 1)),
      (List.range T).map (fun q => decide (q = 4 * n + 3))]

/-- The four bits of the variable block of a dense slot with the bit pair `(a, b)`:
`01` and `00` absent, `10` positive, `11` negative. -/
def slotBlock (a b : Bool) : List Bool :=
  if a then (if b then [false, true, true, false] else [true, false, true, false])
  else [false, false, false, false]

/-- The blocks of a clause given as `2n` bits. -/
def slotBlocks : List Bool → List Bool
  | a :: b :: rest => slotBlock a b ++ slotBlocks rest
  | _ => []

/-- The row of a dense clause: its variable blocks and the miss block. -/
def clauseRowBits (cl : List Bool) : List Bool := slotBlocks cl ++ [true, false, true, false]

/-- The clause rows of a dense uniform CNF. -/
def clauseRowsFn (φ : List (List Bool)) : List (List Bool) := φ.map clauseRowBits

/-- The word of a cube vertex: pair `j` carries the letters `2j+1, 2j+2`, exchanged if the bit is
set. -/
def cubeWord (r : List Bool) : List ℕ :=
  (List.range r.length).flatMap fun j =>
    if r.getD j false then [2 * j + 2, 2 * j + 1] else [2 * j + 1, 2 * j + 2]

/-- The permutation rows of binary rows. -/
def cubeRowsFn (rows : List (List Bool)) : List (List ℕ) := rows.map cubeWord

/-- Statements for the machine layer (to be proved). -/
def Specs : Prop :=
  IsPolyTime forcingRowsFn ∧ IsPolyTime clauseRowsFn ∧ IsPolyTime cubeRowsFn ∧
    IsPolyTime (fun p : List (List Bool) × List (List Bool) => p.1 ++ p.2)

end Cslib.Complexity.PermutationConsensus.Machine
