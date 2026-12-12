/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NumericalMatchingWithTargetSumsDefs
public import MathlibExt.Combinatorics.Tree.BinaryTreePartition
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# BINARY TREE PARTITION: definitions

A BINARY TREE PARTITION instance is a finite list of positive integer weights. It is accepted when
its indexed weights admit a rooted full binary tree in which every internal node is the sum of its
two children (`BinaryTreePartition.HasPartition`). Indices, rather than values, are vertices, so
repeated weights remain distinct entries.

`binaryTreePartitionDec` uses the repository's canonical binary encoding of natural numbers.
`unaryBinaryTreePartitionDec` is the strong-complexity formulation: every weight is a nonempty list
of `true`s, so the represented value and its input size agree. Undecodable bitstrings and malformed
instances are no-instances in both languages.

`numericalMatchingReduction` is the concrete reduction used by Hajirasouliha, Mahmoody and Raphael.
For an instance of NUMERICAL MATCHING WITH TARGET SUMS with `m` entries, put `c = 4(m + 1)`, replace
`x`, `y` and target entries `b` by `cx + 1`, `cy + 3` and `cb + 4`, and append the nontrivial prefix
sums of the transformed targets. On well-formed nonempty unary inputs,
`unaryNumericalMatchingReduction` applies exactly that map and emits unary target weights. It sends
the valid empty instance to the singleton yes-instance `[1]`, and malformed inputs to the empty
no-instance. The nonempty output has `4m - 1` entries, and every case has unary size polynomial in
the unary source size.

Source: I. Hajirasouliha, A. Mahmoody and B. J. Raphael, *A combinatorial approach for analyzing
intra-tumor heterogeneity from high-throughput sequencing data*, Bioinformatics 30 (2014),
Theorems 3--5, <https://doi.org/10.1093/bioinformatics/btu284>.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreePartition

/-- A BINARY TREE PARTITION instance: a finite list of integer weights. -/
abbrev BinaryTreePartitionInstance := List ℕ

/-- A well-formed instance has strictly positive weights. -/
def WellFormed (L : BinaryTreePartitionInstance) : Prop :=
  ∀ a ∈ L, 0 < a

/-- The indexed weights admit a rooted full binary tree whose parent weight is the sum of its two
children at every internal node. -/
def BinaryTreePartitionFeasible (L : BinaryTreePartitionInstance) : Prop :=
  _root_.BinaryTreePartition.HasPartition (fun i : Fin L.length => L.get i)

/-- The scale `4(m + 1)` in the numerical-matching reduction. -/
def numericalMatchingScale
    (i : NumericalMatchingWithTargetSums.NumericalMatchingWithTargetSumsInstance) : ℕ :=
  4 * (i.1.length + 1)

/-- Prefix sums after an already accumulated first target. -/
def cumulativeTargets (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => (acc + b) :: cumulativeTargets (acc + b) bs

/-- All prefix sums of a nonempty target list except the first target itself. -/
def nontrivialTargetPrefixSums : List ℕ → List ℕ
  | [] => []
  | b :: bs => cumulativeTargets b bs

/-- The explicit strong-NP-hardness reduction from NUMERICAL MATCHING WITH TARGET SUMS.

For transformed targets `b̂₁, ..., b̂ₘ`, the last block is
`b̂₁ + b̂₂, ..., b̂₁ + ... + b̂ₘ`; the first prefix sum `b̂₁` is already in the target block. -/
def numericalMatchingReduction
    (i : NumericalMatchingWithTargetSums.NumericalMatchingWithTargetSumsInstance) :
    BinaryTreePartitionInstance :=
  let c := numericalMatchingScale i
  let xs := i.1.map (fun x => c * x + 1)
  let ys := i.2.1.map (fun y => c * y + 3)
  let bs := i.2.2.map (fun b => c * b + 4)
  xs ++ ys ++ bs ++ nontrivialTargetPrefixSums bs

/-- A natural number written in unary. Canonical representatives contain only `true`. -/
abbrev UnaryNat := List Bool

namespace UnaryNat

/-- A unary natural-number representation contains no padding or alternate symbols. -/
def WellFormed (u : UnaryNat) : Prop :=
  ∀ b ∈ u, b = true

/-- The value represented by a unary natural number. -/
def value (u : UnaryNat) : ℕ :=
  u.length

/-- Whether a unary representation is canonical and denotes a positive number. -/
def positiveCanonical (u : UnaryNat) : Bool :=
  !u.isEmpty && u.all id

/-- The computable check recognizes exactly canonical representations of positive numbers. -/
theorem positiveCanonical_eq_true (u : UnaryNat) :
    positiveCanonical u = true ↔ WellFormed u ∧ 0 < value u := by
  cases u <;> simp [positiveCanonical, WellFormed, value]

/-- The canonical unary representation of a natural number. -/
def encode (n : ℕ) : UnaryNat :=
  List.replicate n true

/-- Total unary payload in a list of represented numbers. -/
def total (xs : List UnaryNat) : ℕ :=
  (xs.map value).sum

end UnaryNat

/-- A BINARY TREE PARTITION instance whose numeric weights are written in unary. -/
abbrev UnaryBinaryTreePartitionInstance := List UnaryNat

/-- Read the values of a unary BINARY TREE PARTITION instance. -/
def decodeUnaryBinaryTreePartition (i : UnaryBinaryTreePartitionInstance) :
    BinaryTreePartitionInstance :=
  i.map UnaryNat.value

/-- A unary instance uses canonical unary representations and denotes positive weights. -/
def UnaryWellFormed (i : UnaryBinaryTreePartitionInstance) : Prop :=
  (∀ u ∈ i, UnaryNat.WellFormed u) ∧ WellFormed (decodeUnaryBinaryTreePartition i)

/-- Feasibility of a unary instance is feasibility of the represented weights. -/
def UnaryBinaryTreePartitionFeasible (i : UnaryBinaryTreePartitionInstance) : Prop :=
  BinaryTreePartitionFeasible (decodeUnaryBinaryTreePartition i)

/-- A structural size measure for unary BINARY TREE PARTITION: one unit per represented number and
one unit per unary digit. -/
def unaryBinaryTreePartitionSize (i : UnaryBinaryTreePartitionInstance) : ℕ :=
  i.length + UnaryNat.total i

/-- The canonical unary BINARY TREE PARTITION yes-instance: one positive root and no edges. -/
def unaryBinaryTreePartitionYes : UnaryBinaryTreePartitionInstance :=
  [UnaryNat.encode 1]

/-- The canonical unary BINARY TREE PARTITION no-instance: no index can be its root. -/
def unaryBinaryTreePartitionNo : UnaryBinaryTreePartitionInstance :=
  []

/-- The canonical yes-instance is well formed. -/
theorem unaryBinaryTreePartitionYes_wellFormed :
    UnaryWellFormed unaryBinaryTreePartitionYes := by
  simp [unaryBinaryTreePartitionYes, UnaryWellFormed, decodeUnaryBinaryTreePartition,
    UnaryNat.WellFormed, UnaryNat.encode, UnaryNat.value, WellFormed]

/-- The canonical yes-instance admits the one-vertex rooted binary tree. -/
theorem unaryBinaryTreePartitionYes_feasible :
    UnaryBinaryTreePartitionFeasible unaryBinaryTreePartitionYes := by
  change BinaryTreePartitionFeasible [1]
  apply (_root_.BinaryTreePartition.hasPartition_iff_exists_conflictFree
    (w := fun i : Fin 1 => [1].get i) (by decide)).2
  refine ⟨∅, ?_, by decide⟩
  simp [_root_.BinaryTreePartition.ConflictFree]

/-- The canonical no-instance is well formed: it contains no nonpositive or noncanonical weight. -/
theorem unaryBinaryTreePartitionNo_wellFormed :
    UnaryWellFormed unaryBinaryTreePartitionNo := by
  simp [unaryBinaryTreePartitionNo, UnaryWellFormed, decodeUnaryBinaryTreePartition, WellFormed]

/-- The canonical no-instance has no root and hence no binary tree partition. -/
theorem unaryBinaryTreePartitionNo_infeasible :
    ¬ UnaryBinaryTreePartitionFeasible unaryBinaryTreePartitionNo := by
  rintro ⟨_, r, _⟩
  exact Fin.elim0 r

/-- A NUMERICAL MATCHING WITH TARGET SUMS instance whose three numeric lists are written in
unary. -/
abbrev UnaryNumericalMatchingInstance := List UnaryNat × List UnaryNat × List UnaryNat

/-- Read all three lists of a unary numerical-matching instance. -/
def decodeUnaryNumericalMatching (i : UnaryNumericalMatchingInstance) :
    NumericalMatchingWithTargetSums.NumericalMatchingWithTargetSumsInstance :=
  (i.1.map UnaryNat.value, i.2.1.map UnaryNat.value, i.2.2.map UnaryNat.value)

/-- Computable well-formedness check for a unary numerical-matching instance. -/
def unaryNumericalMatchingWellFormedB (i : UnaryNumericalMatchingInstance) : Bool :=
  i.2.1.length == i.1.length && i.2.2.length == i.1.length &&
    i.1.all UnaryNat.positiveCanonical && i.2.1.all UnaryNat.positiveCanonical &&
    i.2.2.all UnaryNat.positiveCanonical

/-- A unary numerical-matching instance uses canonical positive unary numbers and its three lists
have the same length. This is exactly well-formedness of the decoded ordinary instance together
with canonicality of its unary representations. -/
def UnaryNumericalMatchingWellFormed (i : UnaryNumericalMatchingInstance) : Prop :=
  unaryNumericalMatchingWellFormedB i = true

/-- The computable unary well-formedness predicate preserves the source model's full language,
including its valid empty instance. -/
theorem unaryNumericalMatchingWellFormed_iff (i : UnaryNumericalMatchingInstance) :
    UnaryNumericalMatchingWellFormed i ↔
      (∀ u ∈ i.1, UnaryNat.WellFormed u) ∧
      (∀ u ∈ i.2.1, UnaryNat.WellFormed u) ∧
      (∀ u ∈ i.2.2, UnaryNat.WellFormed u) ∧
      NumericalMatchingWithTargetSums.WellFormed (decodeUnaryNumericalMatching i) := by
  simp [UnaryNumericalMatchingWellFormed, unaryNumericalMatchingWellFormedB,
    UnaryNat.positiveCanonical_eq_true, decodeUnaryNumericalMatching,
    NumericalMatchingWithTargetSums.WellFormed, UnaryNat.value, Bool.and_eq_true]
  aesop

/-- Feasibility of a unary numerical-matching instance. -/
def UnaryNumericalMatchingFeasible (i : UnaryNumericalMatchingInstance) : Prop :=
  NumericalMatchingWithTargetSums.NumericalMatchingWithTargetSumsFeasible
    (decodeUnaryNumericalMatching i)

/-- A structural size measure for unary numerical matching: the list entries plus all unary
digits. -/
def unaryNumericalMatchingSize (i : UnaryNumericalMatchingInstance) : ℕ :=
  i.1.length + i.2.1.length + i.2.2.length +
    UnaryNat.total i.1 + UnaryNat.total i.2.1 + UnaryNat.total i.2.2

/-- The source's numerical-matching reduction with source and target numbers represented in unary.
A well-formed nonempty input uses the source construction. The valid empty instance maps to the
canonical yes-instance, while every malformed instance maps to the canonical no-instance, so this
function is a total reduction between the concrete decision languages. -/
def unaryNumericalMatchingReduction (i : UnaryNumericalMatchingInstance) :
    UnaryBinaryTreePartitionInstance :=
  if unaryNumericalMatchingWellFormedB i then
    match i.1 with
    | [] => unaryBinaryTreePartitionYes
    | _ :: _ =>
      (numericalMatchingReduction (decodeUnaryNumericalMatching i)).map UnaryNat.encode
  else
    unaryBinaryTreePartitionNo

open Classical in
/-- BINARY TREE PARTITION with binary-encoded weights, as a decision problem over bitstrings. -/
noncomputable def binaryTreePartitionDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := BinaryTreePartitionInstance) x with
    | some L => decide (WellFormed L ∧ BinaryTreePartitionFeasible L)
    | none => false

open Classical in
/-- BINARY TREE PARTITION with unary-encoded weights, as a decision problem over bitstrings. -/
noncomputable def unaryBinaryTreePartitionDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode
        (α := UnaryBinaryTreePartitionInstance) x with
    | some i => decide (UnaryWellFormed i ∧ UnaryBinaryTreePartitionFeasible i)
    | none => false

end MetaMathlibExt.Complexity.NPComplete.BinaryTreePartition
