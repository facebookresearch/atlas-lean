/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.ResolutionProof

/-!
# Resolution proof checker boundary tests

Boundary tests for the raw resolution proof checker: acceptance and
rejection of small hand-built proofs, proof sharing, and occurrence width
(stored clause list length, duplicates counted). Also exercised: the
tree-encoder forward metrics, checked tree-like readback, completeness,
tree-like classification with shared and repeated-parent data, and one valid
non-depth-first ordering.
-/

namespace CSLibExtTest.Logics.Propositional.CNF.ResolutionProof

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.CNF

-- SAMPLE
/-- The two-clause formula refuted by the sample proof. -/
def sampleF : CNF := [[(0, true)], [(0, false)]]

/-- Sample proof: two leaves joined by one empty resolve step. -/
def sampleP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true)], ResolutionStep.leaf [(0, false)],
    ResolutionStep.resolve 0 0 1 []]

/-- The sample proof checks against its formula and the empty goal. -/
theorem sample_check : sampleP.check sampleF [] = true := by
  decide

/-- The sample proof is tree-like. -/
theorem sample_treeLike : sampleP.TreeLike := by
  decide

/-- The sample proof has three steps. -/
theorem sample_size : sampleP.size = 3 := by
  decide

/-- The sample proof has occurrence width one. -/
theorem sample_width : sampleP.width = 1 := by
  decide

/-- The checked sample proof derives the empty clause. -/
theorem sample_empty_derivable : sampleF.ResolutionDerivable [] :=
  Cslib.Logic.LegacyPL.CNF.ResolutionProof.checker_sound sample_check

/-- The sample proof reads back as a tree derivation of matching size and width. -/
theorem sample_treeDerivation :
    ∃ d : TreeDerivation sampleF [], d.size = 3 ∧ d.width = 1 := by
  obtain ⟨d, hdsize, hdwidth⟩ :=
    Cslib.Logic.LegacyPL.CNF.ResolutionProof.exists_treeDerivation
      sample_check sample_treeLike
  exact ⟨d, hdsize.trans sample_size, hdwidth.trans sample_width⟩

-- ENCODER
/-- The encoded two-variable derivation checks. -/
theorem encoder_check :
    exTwoVarDerivation.toProof.check exTwoVar [] = true :=
  TreeDerivation.check_toProof exTwoVarDerivation

/-- The encoded two-variable derivation is tree-like. -/
theorem encoder_treeLike : exTwoVarDerivation.toProof.TreeLike :=
  TreeDerivation.toProof_treeLike exTwoVarDerivation

/-- The encoding preserves the seven-node size. -/
theorem encoder_size : exTwoVarDerivation.toProof.size = 7 :=
  (TreeDerivation.toProof_size exTwoVarDerivation).trans exTwoVar_size

/-- The encoding preserves occurrence width two. -/
theorem encoder_width : exTwoVarDerivation.toProof.width = 2 :=
  (TreeDerivation.toProof_width exTwoVarDerivation).trans exTwoVar_width

/-- The encoded proof reads back with matching size and width. -/
theorem encoder_roundtrip :
    ∃ d : TreeDerivation exTwoVar [], d.size = 7 ∧ d.width = 2 := by
  obtain ⟨d, hdsize, hdwidth⟩ :=
    Cslib.Logic.LegacyPL.CNF.ResolutionProof.exists_treeDerivation
      encoder_check encoder_treeLike
  exact ⟨d, hdsize.trans encoder_size, hdwidth.trans encoder_width⟩

example : ∃ p : Cslib.Logic.LegacyPL.CNF.ResolutionProof,
    p.check exTwoVar [] = true :=
  Cslib.Logic.LegacyPL.CNF.ResolutionProof.completeness
    (TreeDerivation.toDerivable exTwoVarDerivation)

-- INTERLEAVED
/-- A valid non-depth-first ordering of the two-variable refutation. -/
def interleavedP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true), (1, true)],
    ResolutionStep.leaf [(0, false), (1, true)],
    ResolutionStep.leaf [(0, true), (1, false)],
    ResolutionStep.leaf [(0, false), (1, false)],
    ResolutionStep.resolve 1 0 2 [(0, true), (0, true)],
    ResolutionStep.resolve 1 1 3 [(0, false), (0, false)],
    ResolutionStep.resolve 0 4 5 []]

/-- The interleaved proof checks. -/
theorem interleaved_check : interleavedP.check exTwoVar [] = true := by
  decide

/-- The interleaved proof is tree-like. -/
theorem interleaved_treeLike : interleavedP.TreeLike := by
  decide

/-- The interleaved proof has seven steps. -/
theorem interleaved_size : interleavedP.size = 7 := by
  decide

/-- The interleaved proof has occurrence width two. -/
theorem interleaved_width : interleavedP.width = 2 := by
  decide

/-- The interleaved proof differs from the encoder output. -/
theorem interleaved_ne_toProof :
    interleavedP ≠ exTwoVarDerivation.toProof := by
  decide +kernel

/-- The interleaved proof reads back as a tree derivation. -/
theorem interleaved_treeDerivation :
    ∃ d : TreeDerivation exTwoVar [], d.size = 7 ∧ d.width = 2 := by
  obtain ⟨d, hdsize, hdwidth⟩ :=
    Cslib.Logic.LegacyPL.CNF.ResolutionProof.exists_treeDerivation
      interleaved_check interleaved_treeLike
  exact ⟨d, hdsize.trans interleaved_size, hdwidth.trans interleaved_width⟩

-- SHARING
/-- Formula for the proof-sharing exhibit. -/
def sharingF : CNF :=
  [[(0, true), (1, true)], [(0, true), (1, false)],
    [(0, false), (2, true)], [(0, false), (2, false)]]

/-- Proof reusing step two in two resolve steps. -/
def sharingP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true), (1, true)],
    ResolutionStep.leaf [(0, true), (1, false)],
    ResolutionStep.resolve 1 0 1 [(0, true), (0, true)],
    ResolutionStep.leaf [(0, false), (2, true)],
    ResolutionStep.resolve 0 2 3 [(2, true)],
    ResolutionStep.leaf [(0, false), (2, false)],
    ResolutionStep.resolve 0 2 5 [(2, false)],
    ResolutionStep.resolve 2 4 6 []]

/-- The sharing proof checks. -/
theorem sharing_check : sharingP.check sharingF [] = true := by
  decide

/-- The sharing proof has eight steps. -/
theorem sharing_size : sharingP.size = 8 := by
  decide

/-- The sharing proof has occurrence width two. -/
theorem sharing_width : sharingP.width = 2 := by
  decide

/-- The shared step is used twice. -/
theorem sharing_useCount_two : sharingP.useCount 2 = 2 := by
  decide

/-- Sharing breaks the tree-like property. -/
theorem sharing_notTreeLike : ¬ sharingP.TreeLike := by
  intro h
  have h2 := h 2 (by decide)
  rw [sharing_useCount_two] at h2
  exact absurd h2 (by decide)

/-- Single-clause formula for the repeated-parent exhibit. -/
def repeatF : CNF := [[(0, true), (0, false)]]

/-- Proof resolving a leaf with itself on pivot zero. -/
def repeatP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true), (0, false)],
    ResolutionStep.resolve 0 0 0 [(0, false), (0, true)]]

/-- The repeated-parent proof checks. -/
theorem repeat_check :
    repeatP.check repeatF [(0, false), (0, true)] = true := by
  decide

/-- The twice-read leaf is used twice. -/
theorem repeat_useCount_zero : repeatP.useCount 0 = 2 := by
  decide

/-- A repeated parent breaks the tree-like property. -/
theorem repeat_notTreeLike : ¬ repeatP.TreeLike := by
  intro h
  have h0 := h 0 (by decide)
  rw [repeat_useCount_zero] at h0
  exact absurd h0 (by decide)

-- WIDTH
/-- Formula for the occurrence-width exhibit. -/
def widthF : CNF :=
  [[(0, true), (2, true), (1, true)], [(0, true), (2, true), (1, false)]]

/-- Proof whose resolvent keeps duplicate literals. -/
def widthP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true), (2, true), (1, true)],
    ResolutionStep.leaf [(0, true), (2, true), (1, false)],
    ResolutionStep.resolve 1 0 1
      [(0, true), (2, true), (0, true), (2, true)]]

/-- Four-literal goal with duplicate pairs. -/
def widthGoal : CNFClause := [(0, true), (2, true), (0, true), (2, true)]

/-- The width proof checks against the duplicated goal. -/
theorem width_check : widthP.check widthF widthGoal = true := by
  decide

/-- The width proof has occurrence width four. -/
theorem width_width : widthP.width = 4 := by
  decide

/-- Proof storing the deduplicated resolvent label. -/
def widthDedupP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true), (2, true), (1, true)],
    ResolutionStep.leaf [(0, true), (2, true), (1, false)],
    ResolutionStep.resolve 1 0 1 [(0, true), (2, true)]]

/-- A deduplicated label fails exact resolvent equality. -/
theorem width_dedup_reject :
    widthDedupP.check widthF [(0, true), (2, true)] = false := by
  decide

/-- The empty proof has occurrence width zero. -/
theorem width_empty :
    Cslib.Logic.LegacyPL.CNF.ResolutionProof.width #[] = 0 := by
  decide

-- REJECTIONS
/-- The empty proof is rejected. -/
theorem reject_emptyProof :
    Cslib.Logic.LegacyPL.CNF.ResolutionProof.check sampleF #[] [] = false := by
  decide

/-- A mismatched goal is rejected. -/
theorem reject_wrongGoal : sampleP.check sampleF [(0, true)] = false := by
  decide

/-- Proof storing a wrong resolvent label. -/
def wrongResP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true)], ResolutionStep.leaf [(0, false)],
    ResolutionStep.resolve 0 0 1 [(0, true)]]

/-- A wrong resolvent label is rejected. -/
theorem reject_wrongResolvent :
    wrongResP.check sampleF [(0, true)] = false := by
  decide

/-- Proof with a leaf outside the formula. -/
def nonMemberP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(1, true)]]

/-- A non-member leaf is rejected. -/
theorem reject_nonMemberLeaf :
    nonMemberP.check sampleF [(1, true)] = false := by
  decide

/-- Single resolve step reading itself as both parents. -/
def selfLoopP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.resolve 0 0 0 [(0, false), (0, true)]]

/-- A self-parent step fails the strictly-earlier parent bounds. -/
theorem reject_selfLoop :
    selfLoopP.check [] [(0, false), (0, true)] = false := by
  decide

/-- First step reading the later step as its parents. -/
def forwardP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.resolve 0 1 1 [(0, false), (0, true)],
    ResolutionStep.resolve 0 0 0 [(0, false), (0, true)]]

/-- A forward parent reference fails the parent bounds. -/
theorem reject_forwardParent :
    forwardP.check [] [(0, false), (0, true)] = false := by
  decide

/-- Tautological single-clause formula for the parent-bound exhibits. -/
def boundF : CNF := [[(0, false), (0, true)]]

/-- Resolve step whose left parent index equals the step itself. -/
def boundLeftP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, false), (0, true)],
    ResolutionStep.resolve 0 1 0 [(0, false), (0, true)]]

/-- A self left-parent index fails only the left-parent bound. -/
theorem reject_boundLeft :
    boundLeftP.check boundF [(0, false), (0, true)] = false := by
  decide

/-- Resolve step whose right parent index equals the step itself. -/
def boundRightP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, false), (0, true)],
    ResolutionStep.resolve 0 0 1 [(0, false), (0, true)]]

/-- A self right-parent index fails only the right-parent bound. -/
theorem reject_boundRight :
    boundRightP.check boundF [(0, false), (0, true)] = false := by
  decide

/-- Formula whose left clause lacks the positive pivot literal. -/
def pivotPosF : CNF := [[(1, true)], [(0, false), (2, true)]]

/-- Resolve step missing the positive pivot in the left parent. -/
def pivotPosP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(1, true)],
    ResolutionStep.leaf [(0, false), (2, true)],
    ResolutionStep.resolve 0 0 1 [(1, true), (2, true)]]

/-- A missing positive pivot fails only that membership guard. -/
theorem reject_pivotPos :
    pivotPosP.check pivotPosF [(1, true), (2, true)] = false := by
  decide

/-- Formula whose right clause lacks the negative pivot literal. -/
def pivotNegF : CNF := [[(0, true), (1, true)], [(2, true)]]

/-- Resolve step missing the negative pivot in the right parent. -/
def pivotNegP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true), (1, true)],
    ResolutionStep.leaf [(2, true)],
    ResolutionStep.resolve 0 0 1 [(1, true), (2, true)]]

/-- A missing negative pivot fails only that membership guard. -/
theorem reject_pivotNeg :
    pivotNegP.check pivotNegF [(1, true), (2, true)] = false := by
  decide

/-- Formula for the resolvent-order exhibit. -/
def orderF : CNF :=
  [[(0, true), (1, true)], [(0, false), (2, true)]]

/-- Proof storing the resolvent literals permuted. -/
def orderP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true), (1, true)],
    ResolutionStep.leaf [(0, false), (2, true)],
    ResolutionStep.resolve 0 0 1 [(2, true), (1, true)]]

/-- A permuted label fails exact list-order equality. -/
theorem reject_order :
    orderP.check orderF [(2, true), (1, true)] = false := by
  decide

/-- Proof with an extra step no resolve step reads. -/
def paddedP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true)], ResolutionStep.leaf [(0, false)],
    ResolutionStep.leaf [(0, true)], ResolutionStep.resolve 0 0 1 []]

/-- An unsupported step is rejected. -/
theorem reject_padded : paddedP.check sampleF [] = false := by
  decide

/-- Formula for the absent-pivot exhibit. -/
def absentPivotF : CNF := [[(0, true)], [(1, true)]]

/-- Resolve step on a pivot absent from both parents. -/
def absentPivotP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf [(0, true)], ResolutionStep.leaf [(1, true)],
    ResolutionStep.resolve 2 0 1 [(0, true), (1, true)]]

/-- An absent pivot is rejected. -/
theorem reject_absentPivot :
    absentPivotP.check absentPivotF [(0, true), (1, true)] = false := by
  decide

-- EMPTYCLAUSE
/-- Formula containing just the empty clause. -/
def emptyClauseF : CNF := [[]]

/-- Single-leaf proof of the empty clause. -/
def emptyClauseP : Cslib.Logic.LegacyPL.CNF.ResolutionProof :=
  #[ResolutionStep.leaf []]

/-- The empty-clause proof checks. -/
theorem emptyClause_check : emptyClauseP.check emptyClauseF [] = true := by
  decide

/-- The empty-clause proof has one step. -/
theorem emptyClause_size : emptyClauseP.size = 1 := by
  decide

/-- The empty-clause proof has occurrence width zero. -/
theorem emptyClause_width : emptyClauseP.width = 0 := by
  decide

#print axioms sample_empty_derivable
#print axioms sample_treeDerivation
#print axioms encoder_roundtrip
#print axioms interleaved_treeDerivation
#print axioms reject_boundLeft
#print axioms reject_boundRight
#print axioms reject_pivotPos
#print axioms reject_pivotNeg

end CSLibExtTest.Logics.Propositional.CNF.ResolutionProof
