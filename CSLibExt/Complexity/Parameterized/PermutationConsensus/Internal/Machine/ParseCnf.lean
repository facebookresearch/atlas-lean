/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.LadderRows
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.OrCompose

/-! # Splitting a dense CNF code into clause blocks by a finite-state scan -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.DenseSAT

/-- The step of the clause block scan. -/
def blkStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some a, b => (none, if a || b then [true, a, true, b] else [false])

/-- The block sequence of the clauses of a dense CNF code, followed by the frames of an
unterminated last clause. -/
def toBlocks : List Bool → List Bool := scan blkStep (fun _ => []) none

theorem polyToBlocks : IsPolyTime toBlocks := polyScan _ _ _

/-- The reference parse of a dense code by pairs of bits. -/
def pb : List Bool → List Bool
  | a :: b :: r => (if a || b then [true, a, true, b] else [false]) ++ pb r
  | _ => []

theorem toBlocks_eq (x : List Bool) : toBlocks x = pb x := by
  induction x using pb.induct with
  | case1 a b r ih =>
    simp only [toBlocks, scan, blkStep, pb] at ih ⊢
    rw [ih]; rfl
  | case2 l h =>
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · rfl
    · simp [toBlocks, scan, blkStep, pb]
    · exact absurd rfl (h a b r)

/-- The clause payloads and the pending payload of the dense parse. -/
def dec2 : List Bool → List Bool → List (List Bool) × List Bool
  | false :: false :: r, cur => (cur :: (dec2 r []).1, (dec2 r []).2)
  | false :: true :: r, cur => dec2 r (cur ++ [false, true])
  | true :: s :: r, cur => dec2 r (cur ++ [true, s])
  | _, cur => ([], cur)

theorem delimit_eq_framesOf (p : List Bool) : delimit p = framesOf p ++ [false] := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    have := congrArg (fun l => true :: b :: l) ih
    simpa [delimit, framesOf] using this

theorem framesOf_append (a b : List Bool) : framesOf (a ++ b) = framesOf a ++ framesOf b := by
  simp [framesOf, List.flatMap_append]

theorem dec2_spec (w : List Bool) : ∀ cur : List Bool,
    framesOf cur ++ pb w = blocksOf (dec2 w cur).1 ++ framesOf (dec2 w cur).2 := by
  induction w using pb.induct with
  | case1 a b r ih =>
    intro cur
    cases a <;> cases b
    · simp only [pb, dec2, Bool.or_false, blocksOf_cons]
      have := ih []
      simp only [framesOf, List.flatMap_nil, List.nil_append] at this
      rw [delimit_eq_framesOf]
      simp only [List.append_assoc, List.cons_append, List.nil_append, this]
      rfl
    · simp only [pb, dec2, Bool.false_or, ite_true]
      have := ih (cur ++ [false, true])
      rw [framesOf_append] at this
      simp only [framesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.append_assoc] at this ⊢
      exact this
    · simp only [pb, dec2, Bool.true_or, ite_true]
      have := ih (cur ++ [true, false])
      rw [framesOf_append] at this
      simp only [framesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.append_assoc] at this ⊢
      exact this
    · simp only [pb, dec2, Bool.true_or, ite_true]
      have := ih (cur ++ [true, true])
      rw [framesOf_append] at this
      simp only [framesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.append_assoc] at this ⊢
      exact this
  | case2 l h =>
    intro cur
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp [pb, dec2]
    · simp [pb, dec2]
    · exact absurd rfl (h a b r)

theorem dec2_decodeAux (w : List Bool) (cur : Clause) :
    (decodeAux w cur).map (fun c => c.flatMap encodeSlot) =
      (dec2 w (cur.reverse.flatMap encodeSlot)).1 := by
  induction w, cur using decodeAux.induct with
  | case1 r cur ih =>
    simp only [decodeAux, dec2, List.map_cons]
    rw [ih]
    simp
  | case2 r cur ih =>
    simp only [decodeAux, dec2]
    rw [ih]
    simp [encodeSlot, List.flatMap_append]
  | case3 s r cur ih =>
    simp only [decodeAux, dec2]
    rw [ih]
    simp [encodeSlot, List.flatMap_append]
  | case4 l cur h1 h2 h3 =>
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp [decodeAux, dec2]
    · simp [decodeAux, dec2]
    · cases a <;> cases b
      · exact absurd rfl (h1 r)
      · exact absurd rfl (h2 r)
      · exact absurd rfl (h3 false r)
      · exact absurd rfl (h3 true r)

/-- The clause blocks of a dense code are the payloads of the decoded clauses, followed by an
unterminated tail. -/
theorem toBlocks_cnf (x : List Bool) :
    toBlocks x = blocksOf ((decodeCNF x).map fun c => c.flatMap encodeSlot) ++
      framesOf (dec2 x []).2 := by
  rw [toBlocks_eq, decodeCNF, dec2_decodeAux x []]
  have := dec2_spec x []
  simpa [framesOf] using this

end Cslib.Complexity.PermutationConsensus.Machine
