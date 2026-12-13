/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.PartitionMembership
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# A polynomial-time map from PARTITION to three-candidate weighted veto instances

This module builds the bit-level half of the reduction from PARTITION to constructive coalitional
weighted manipulation under the three-candidate veto rule (Conitzer, Sandholm and Lang, "When are
elections with few candidates hard to manipulate?", J. ACM 54(3), 2007, Definition 1 and
Corollary 1). It proves that the map is computed by a polynomial-time multi-stack machine and
what it outputs. It does not use the manipulation problem itself.

Instances are triples `(S, T, p) : List (List ℕ × ℕ) × List ℕ × ℕ`: the nonmanipulators' votes
`S`, each a ranking of the candidates `0, 1, 2` (most preferred first) with its weight, the
manipulators' weights `T`, and the preferred candidate `p`.

For PARTITION numbers `a₁, …, aₙ` with sum `s`, the instance has preferred candidate `p = 0`,
manipulator weights `2a₁, …, 2aₙ`, and three nonmanipulator votes: `([1, 2, 0], s)` (weight `s`,
ranking `0` last), `([0, 2, 1], 1)` and `([0, 1, 2], 1)`. This is the instance the numerical
reduction for the veto rule starts from; the theorems state it literally, so this module defines
no instance or problem names of its own.

`vetoMap` composes the base PARTITION-to-SUBSET-SUM map `reduceToSubsetSum`, which already
doubles the numbers and computes their sum in polynomial time, with `vetoFrame`, a finite-state
pass that rewrites the SUBSET-SUM framing into the canonical encoding of the veto instance. So
the only arithmetic is the base machine's, and the new pass is built from the base streaming
primitives `polyField`, `polyDelimit`, `polyAppend` and `polyScan`.

* `isPolyTime_vetoMap`: the map is polynomial-time for the canonical encodings.
* `vetoMap_bitEncode`, `vetoMap_of_bitDecode_some`: on a bit string that the canonical list
  decoder reads as `a₁, …, aₙ` (noncanonical number payloads included, with their decoded values),
  the output is the encoding of the veto instance above.
* `vetoMap_of_bitDecode_none`: on any other bit string, the output is the encoding of the
  instance with nonmanipulator votes `([1, 2, 0], 1)`, `([0, 2, 1], 1)`, `([0, 1, 2], 1)` and no
  manipulators.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.VetoManipulation

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.NPComplete.Partition

-- Each bit `c` written as `true, c`: a delimited block without its final `false`.
-- Public, without a page, for `CoalitionalManipulationBorda`.
@[nolint docBlame]
def dbl (l : List Bool) : List Bool := l.flatMap fun c => [true, c]

-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem delimit_eq (l : List Bool) : delimit l = dbl l ++ [false] := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [delimit, dbl, ih]

-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem dbl_append (a b : List Bool) : dbl (a ++ b) = dbl a ++ dbl b := by
  simp [dbl]

-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem dbl_dbl (l : List Bool) :
    dbl (dbl l) = l.flatMap fun c => [true, true, true, c] := by
  induction l with
  | nil => rfl
  | cons c l ih => simpa [dbl] using ih

/-- The fixed prefix of the encoded veto instance: everything before the bits of the sum. -/
def vetoHead : List Bool :=
  (delimit (bitEncode ([1, 2, 0] : List ℕ))).flatMap fun c => [true, true, true, c]

/-- The fixed bits between the sum and the manipulator weights: the end of the first vote and the
two votes of weight `1`, framed as the rest of the vote list. -/
def vetoMid : List Bool :=
  [true, false] ++ (delimit (bitEncode (([0, 2, 1], 1) : List ℕ × ℕ)) ++
    delimit (bitEncode (([0, 1, 2], 1) : List ℕ × ℕ))).flatMap (fun c => [true, c]) ++ [false]

/-- Write every bit `c` as `true, true, true, c`, then close the first vote and write the other
two votes. -/
def quadClose : List Bool → List Bool :=
  scan (fun (_ : Unit) c => ((), [true, true, true, c])) (fun _ => vetoMid) ()

private theorem quadClose_eq (l : List Bool) :
    quadClose l = (l.flatMap fun c => [true, true, true, c]) ++ vetoMid := by
  induction l with
  | nil => rfl
  | cons c l ih => simpa [quadClose, scan] using ih

/-- **Reframing pass.** Reads a bit string whose first frame holds the target of a SUBSET-SUM
instance and whose suffix holds its numbers, and writes the veto instance with that target as the
weight of the vote ranking $0$ last and those numbers as manipulator weights. -/
def vetoFrame (y : List Bool) : List Bool :=
  vetoHead ++ (quadClose (field true false y) ++ delimit (field false true y))

/-- On any bit string, first apply the total PARTITION-to-SUBSET-SUM map `reduceToSubsetSum`,
then apply `vetoFrame` to re-encode that output as a three-candidate veto election. -/
def vetoMap : List Bool → List Bool := vetoFrame ∘ reduceToSubsetSum

/-- A constant output is a finite-state scan. -/
private theorem polyConst (c : List Bool) : IsPolyTime fun _ : List Bool => c := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => c) () =
      fun _ => c := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  exact h ▸ polyScan _ _ _

/-- **The reframing pass is polynomial-time.** -/
theorem isPolyTime_vetoFrame : IsPolyTime vetoFrame :=
  polyAppend (polyConst vetoHead)
    (polyAppend ((polyField true false).comp (polyScan _ _ _))
      ((polyField false true).comp polyDelimit))

/-- **The PARTITION-to-veto map is polynomial-time.** -/
theorem isPolyTime_vetoMap : IsPolyTime vetoMap :=
  MembershipMachine.isPolyTime_reduceToSubsetSum.comp isPolyTime_vetoFrame

-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem bitEncode_triple (S : List (List ℕ × ℕ)) (T : List ℕ) (p : ℕ) :
    bitEncode ((S, T, p) : List (List ℕ × ℕ) × List ℕ × ℕ) =
      delimit (bitEncode S) ++ (delimit (bitEncode T) ++ encodeNat p) := rfl

-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem bitEncode_listNat (T : List ℕ) :
    bitEncode T = T.flatMap fun a => delimit (encodeNat a) := by
  change ((T.map bitEncode).map delimit).flatten = _
  simp [List.flatMap, Function.comp_def]

private theorem bitEncode_votes (s : ℕ) :
    bitEncode ([([1, 2, 0], s), ([0, 2, 1], 1), ([0, 1, 2], 1)] : List (List ℕ × ℕ)) =
      delimit (delimit (bitEncode ([1, 2, 0] : List ℕ)) ++ encodeNat s) ++
        (delimit (bitEncode (([0, 2, 1], 1) : List ℕ × ℕ)) ++
          delimit (bitEncode (([0, 1, 2], 1) : List ℕ × ℕ))) := by
  change ((([([1, 2, 0], s), ([0, 2, 1], 1), ([0, 1, 2], 1)] : List (List ℕ × ℕ)).map
    bitEncode).map delimit).flatten = _
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

/-- **Output of the reframing pass on a SUBSET-SUM encoding.** On the SUBSET-SUM instance with
numbers $d_1, \dots, d_n$ and target $s$, the pass outputs the encoded veto instance with
nonmanipulator votes $([1, 2, 0], s)$, $([0, 2, 1], 1)$, $([0, 1, 2], 1)$, manipulator weights
$d_1, \dots, d_n$ and preferred candidate $0$. -/
theorem vetoFrame_encodeSS (ds : List ℕ) (s : ℕ) :
    vetoFrame (Cslib.Complexity.Karp.encodeSS ds s) =
      bitEncode (([([1, 2, 0], s), ([0, 2, 1], 1), ([0, 1, 2], 1)], ds, 0) :
        List (List ℕ × ℕ) × List ℕ × ℕ) := by
  rw [vetoFrame, Cslib.Complexity.Karp.encodeSS, field_delimit, field_delimit,
    bitEncode_triple, bitEncode_votes, bitEncode_listNat ds]
  simp only [ite_true, quadClose_eq, vetoHead, vetoMid, ← dbl_dbl]
  simp only [delimit_eq, dbl_append, List.append_assoc]
  rfl

/-- **The map on bit strings that decode to PARTITION instances.** If $x$ decodes to the numbers
$a_1, \dots, a_n$ with sum $s$, the map sends $x$ to the encoded veto instance with
nonmanipulator votes $([1, 2, 0], s)$, $([0, 2, 1], 1)$, $([0, 1, 2], 1)$, manipulator weights
$2a_1, \dots, 2a_n$ and preferred candidate $0$. -/
theorem vetoMap_of_bitDecode_some {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) :
    vetoMap x = bitEncode (([([1, 2, 0], as.sum), ([0, 2, 1], 1), ([0, 1, 2], 1)],
      as.map (2 * ·), 0) : List (List ℕ × ℕ) × List ℕ × ℕ) := by
  rw [vetoMap, Function.comp_apply, reduceToSubsetSum, h, vetoFrame_encodeSS]
  simp only [Nat.mul_comm]

/-- For every list of PARTITION weights `as` with sum `s`, the map sends `bitEncode as` to the
encoded election with votes `([1, 2, 0], s)`, `([0, 2, 1], 1)` and `([0, 1, 2], 1)`,
manipulator weights `as.map (2 * ·)` in input order, and preferred candidate `0`. -/
theorem vetoMap_bitEncode (as : List ℕ) :
    vetoMap (bitEncode as) = bitEncode (([([1, 2, 0], as.sum), ([0, 2, 1], 1), ([0, 1, 2], 1)],
      as.map (2 * ·), 0) : List (List ℕ × ℕ) × List ℕ × ℕ) :=
  vetoMap_of_bitDecode_some (bitDecode_bitEncode as)

/-- **The map on bit strings that decode to no PARTITION instance.** Such a bit string is sent
to the encoded veto instance with nonmanipulator votes $([1, 2, 0], 1)$, $([0, 2, 1], 1)$,
$([0, 1, 2], 1)$, no manipulators and preferred candidate $0$. -/
theorem vetoMap_of_bitDecode_none {x : List Bool} (h : bitDecode (α := List ℕ) x = none) :
    vetoMap x = bitEncode (([([1, 2, 0], 1), ([0, 2, 1], 1), ([0, 1, 2], 1)], [], 0) :
      List (List ℕ × ℕ) × List ℕ × ℕ) := by
  rw [vetoMap, Function.comp_apply, reduceToSubsetSum, h, Cslib.Complexity.Karp.noSS,
    vetoFrame_encodeSS]

end Cslib.Complexity.Karp.VetoManipulation
