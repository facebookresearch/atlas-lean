/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeMultiwayCut
meta import CSLibExt.Algorithms.Lean.Graph.TreeMultiwayCut
import CSLibExt.Complexity.NPComplete.MultiwayCutDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Sublists

/-! A branching tree, a cheap dispensable leaf, adjacent terminals, ties, and no terminals. -/

namespace Cslib.Algorithms.Lean.TreeMultiwayCut.Tests

open Finset SimpleGraph

-- 0 -- 1 -- 2 -- 3. Also 2 -- 4 and 1 -- 5. Leaf 5 is unmarked.
private def parent : Fin 6 → Fin 6 := ![0,0,1,2,2,1]
private def G : SimpleGraph (Fin 6) := fromRel (fun x y => parent x = y)
private instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs
  (Decidable (_ ≠ _ ∧ (parent _ = _ ∨ parent _ = _)))
private def es : List (Sym2 (Fin 6)) := [s(1, 5),s(2, 3),s(1, 2),s(2, 4),s(0, 1)]
private def T : Finset (Fin 6) := {0,3,4}
private def w (e : Sym2 (Fin 6)) : ℕ :=
  if e = s(1, 5) then 1 else if e = s(2, 3) then 2 else if e = s(2, 4) then 3
  else if e = s(1, 2) then 7 else 8
private theorem complete : ∀ e, e ∈ G.edgeFinset ↔ e ∈ es := by decide
private theorem tree : G.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  constructor
  · have a : G.Adj 0 1 := by decide
    have b : G.Adj 1 2 := by decide
    have c : G.Adj 2 3 := by decide
    have d : G.Adj 2 4 := by decide
    have e : G.Adj 1 5 := by decide
    have reach (i : Fin 6) : G.Reachable 0 i := by
      fin_cases i
      · exact Reachable.rfl
      · exact a.reachable
      · exact a.reachable.trans b.reachable
      · exact a.reachable.trans (b.reachable.trans c.reachable)
      · exact a.reachable.trans (b.reachable.trans d.reachable)
      · exact a.reachable.trans e.reachable
    exact ⟨fun x y => (reach x).symm.trans (reach y)⟩
  · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card]; decide

-- The minimum cardinality is two, but the two globally cheapest edges do not separate 0 and 4.
example : (∃ C : Finset (Sym2 (Fin 6)), IsCut G T C ∧ C.card ≤ 2) ∧
    ¬ ∃ C : Finset (Sym2 (Fin 6)), IsCut G T C ∧ C.card ≤ 1 := by
  simp only [exists_cut_card_le_iff G tree]; decide

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def check : IO Unit := do
  let cut := solve G T w es
  require (cut == {s(2, 3),s(2, 4)} && (∑ e ∈ cut, w e) == 5) "nonlocal terminal path"
  require (oracle G T (G.edgeFinset \ cut)) "retained edges really separate all terminals"
  require (!oracle G T (G.edgeFinset \ {s(1, 5),s(2, 3)})) "two cheapest would fail"
  require (solve G ({1,2,3} : Finset (Fin 6)) w es == {s(1, 2),s(2, 3)}) "forced terminal edges"
  require (solve G ∅ w es == ∅ && solve G {3} w es == ∅) "zero or one terminal"
  require (solve G univ w es == G.edgeFinset) "all terminals"
  let tied := fun _ : Sym2 (Fin 6) => (0 : ℕ)
  let f := solve G T tied es
  let g := solve G T tied es.reverse
  require (f != g && f.card == 2 && g.card == 2 && oracle G T (G.edgeFinset \ f) &&
    oracle G T (G.edgeFinset \ g)) "different tied-optimal cuts"
  require (oracle G T ∅ && G.edgeFinset.card > f.card) "larger zero-price cut can also be optimal"
  let two : Finset (Fin 6) := {3,4}
  let a : Sym2 (Fin 6) := s(2, 3)
  let b : Sym2 (Fin 6) := s(2, 4)
  require (oracle G two {a} && oracle G two {b} && !oracle G two {a,b})
    "parallel images after identifying terminals remain distinct edges"
  require (!oracle G {1,2} {s(1, 2)}) "terminal-terminal quotient loop"

#eval check

-- Same six-vertex unit-cost example in C14's separate label-based decision predicate.
open MetaMathlibExt.Complexity.NPComplete.MultiwayCut
private def input : MultiwayCutInstance := (6,[(0,1),(1,2),(2,3),(2,4),(1,5)],[0,3,4],2)
example : WellFormed input := by unfold WellFormed; decide
example : MultiwayCutFeasible input := by
  refine ⟨[0,0,0,1,2,0],rfl,?_,?_,?_⟩
  · intro v hv; change v < 6 at hv
    exact (by decide : ∀ i : Fin 6, ([0,0,0,1,2,0] : List ℕ).getD i 0 < 3) ⟨v,hv⟩
  · intro j hj; change j < 3 at hj
    exact (by decide : ∀ i : Fin 3, ([0,0,0,1,2,0] : List ℕ).getD ([0,3,4].getD i 0) 0 = i) ⟨j,hj⟩
  · intro ⟨q,hq,hsize,all⟩
    have sized : ∀ L ∈ input.2.1.sublists, L.length = 3 →
        ¬ ∀ e ∈ L, ([0,0,0,1,2,0] : List ℕ).getD e.1 0 ≠ [0,0,0,1,2,0].getD e.2 0 := by decide
    exact sized q (List.mem_sublists.mpr hq) hsize all

end Cslib.Algorithms.Lean.TreeMultiwayCut.Tests
