/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BinaryTreePartitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreePartition

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

/-- The binary-weight decision problem accepts exactly the well-formed feasible instances. -/
example (L : BinaryTreePartitionInstance) :
    binaryTreePartitionDec (bitEncode L) = true ↔
      WellFormed L ∧ BinaryTreePartitionFeasible L := by
  simp [binaryTreePartitionDec, bitDecode_bitEncode]

/-- The unary-weight decision problem has the same exact decoding contract. -/
example (i : UnaryBinaryTreePartitionInstance) :
    unaryBinaryTreePartitionDec (bitEncode i) = true ↔
      UnaryWellFormed i ∧ UnaryBinaryTreePartitionFeasible i := by
  simp [unaryBinaryTreePartitionDec, bitDecode_bitEncode]

/-- One matching pair produces one additive triangle: `9 + 19 = 28`. -/
example :
    numericalMatchingReduction
        (([1], [2], [3]) :
          NumericalMatchingWithTargetSums.NumericalMatchingWithTargetSumsInstance) =
      [9, 19, 28] := by
  simp [numericalMatchingReduction, numericalMatchingScale, nontrivialTargetPrefixSums,
    cumulativeTargets]

/-- The nontrivial two-pair reduction has two matching triangles below a cumulative-target root:
`13 + 51 = 64`, `25 + 39 = 64`, and `64 + 64 = 128`. The two equal `64` entries have distinct
indices. -/
example :
    numericalMatchingReduction
        (([1, 2], [3, 4], [5, 5]) :
          NumericalMatchingWithTargetSums.NumericalMatchingWithTargetSumsInstance) =
      [13, 25, 39, 51, 64, 64, 128] := by
  simp [numericalMatchingReduction, numericalMatchingScale, nontrivialTargetPrefixSums,
    cumulativeTargets]

private abbrev u (n : ℕ) : UnaryNat :=
  UnaryNat.encode n

private abbrev twoPairUnary : UnaryNumericalMatchingInstance :=
  ([u 1, u 2], [u 3, u 4], [u 5, u 5])

/-- On this well-formed nonempty input, the unary map is the source's concrete reduction, with every
output value represented by exactly that many `true` bits. -/
example :
    decodeUnaryBinaryTreePartition (unaryNumericalMatchingReduction twoPairUnary) =
      [13, 25, 39, 51, 64, 64, 128] := by
  simp [u, unaryNumericalMatchingReduction, unaryNumericalMatchingWellFormedB,
    UnaryNat.positiveCanonical, decodeUnaryNumericalMatching,
    decodeUnaryBinaryTreePartition, UnaryNat.encode, UnaryNat.value, numericalMatchingReduction,
    numericalMatchingScale, nontrivialTargetPrefixSums, cumulativeTargets]

/-- The example's structural input size is the three list lengths plus its six unary payloads. -/
example : unaryNumericalMatchingSize twoPairUnary = 26 := by
  simp [unaryNumericalMatchingSize, u, UnaryNat.total, UnaryNat.encode, UnaryNat.value]

private abbrev emptyUnaryMatching : UnaryNumericalMatchingInstance :=
  ([], [], [])

/-- The empty source instance is valid and feasible: its permutations and matching equations are
vacuous. -/
example : UnaryNumericalMatchingWellFormed emptyUnaryMatching ∧
    UnaryNumericalMatchingFeasible emptyUnaryMatching := by
  refine ⟨rfl, ?_⟩
  exact ⟨Equiv.refl _, Equiv.refl _, fun k => Fin.elim0 k⟩

/-- The total reduction preserves that boundary yes-instance by returning the singleton tree. -/
example : unaryNumericalMatchingReduction emptyUnaryMatching =
    unaryBinaryTreePartitionYes := by
  rfl

/-- The singleton output is both well formed and feasible in the actual BTP semantics. -/
example : UnaryWellFormed (unaryNumericalMatchingReduction emptyUnaryMatching) ∧
    UnaryBinaryTreePartitionFeasible (unaryNumericalMatchingReduction emptyUnaryMatching) := by
  exact ⟨unaryBinaryTreePartitionYes_wellFormed, unaryBinaryTreePartitionYes_feasible⟩

/-- The empty boundary output has structural size `2`, so the uniform cubic bound covers it. -/
example : unaryBinaryTreePartitionSize
    (unaryNumericalMatchingReduction emptyUnaryMatching) = 2 := by
  rfl

private abbrev unequalUnaryMatching : UnaryNumericalMatchingInstance :=
  ([u 1], [], [])

/-- Unequal source-list lengths are malformed and map to the canonical no-instance. -/
example : ¬ UnaryNumericalMatchingWellFormed unequalUnaryMatching ∧
    unaryNumericalMatchingReduction unequalUnaryMatching = unaryBinaryTreePartitionNo := by
  refine ⟨?_, rfl⟩
  simp [UnaryNumericalMatchingWellFormed, unaryNumericalMatchingWellFormedB,
    u, UnaryNat.positiveCanonical, UnaryNat.encode]

private abbrev noncanonicalUnaryMatching : UnaryNumericalMatchingInstance :=
  ([[false]], [[true]], [[true, true]])

/-- A noncanonical unary number is malformed even when the decoded lengths satisfy the numerical
matching equation; it too maps to the canonical no-instance. -/
example : ¬ UnaryNumericalMatchingWellFormed noncanonicalUnaryMatching ∧
    UnaryNumericalMatchingFeasible noncanonicalUnaryMatching ∧
    unaryNumericalMatchingReduction noncanonicalUnaryMatching = unaryBinaryTreePartitionNo := by
  refine ⟨?_, ⟨Equiv.refl _, Equiv.refl _, by decide⟩, rfl⟩
  simp [UnaryNumericalMatchingWellFormed, unaryNumericalMatchingWellFormedB,
    UnaryNat.positiveCanonical]

/-- The canonical no-instance is well formed but infeasible in the actual BTP semantics. -/
example : UnaryWellFormed unaryBinaryTreePartitionNo ∧
    ¬ UnaryBinaryTreePartitionFeasible unaryBinaryTreePartitionNo :=
  ⟨unaryBinaryTreePartitionNo_wellFormed, unaryBinaryTreePartitionNo_infeasible⟩

/-- A zero binary weight makes an encoded instance malformed and therefore a no-instance. -/
example : binaryTreePartitionDec (bitEncode [0]) = false := by
  simp [binaryTreePartitionDec, WellFormed]

/-- An empty unary weight represents zero and is rejected. -/
example : unaryBinaryTreePartitionDec
    (bitEncode ([[]] : UnaryBinaryTreePartitionInstance)) = false := by
  simp [unaryBinaryTreePartitionDec, UnaryWellFormed, WellFormed,
    decodeUnaryBinaryTreePartition, UnaryNat.value]

/-- A unary weight containing `false` is noncanonical and is rejected, even though its length is
positive. -/
example : unaryBinaryTreePartitionDec
    (bitEncode ([[false]] : UnaryBinaryTreePartitionInstance)) = false := by
  simp [unaryBinaryTreePartitionDec, UnaryWellFormed, UnaryNat.WellFormed]

/-- A lone continuation bit is not a complete list encoding in either formulation. -/
example : binaryTreePartitionDec [true] = false ∧
    unaryBinaryTreePartitionDec [true] = false := by
  constructor <;> rfl

end MetaMathlibExt.Complexity.NPComplete.BinaryTreePartition
