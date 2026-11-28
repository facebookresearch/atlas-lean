/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.StrongConsistency
public import CSLibExtTest.Algorithms.Lean.CSP.TreeCSPWidthTests

/-!
# Tests for strong k-consistency and Freuder's theorem

Closed checks, by `decide` unless noted, reusing the tree-CSP fixtures:

* width two: the triangle with three colors has width two in every ordering, is strongly
  3-consistent, and every ordering is backtrack-free, both evaluated directly and through the
  theorem; a chosen first value extends to a solution;
* the same triangle with two colors is strongly 2-consistent (directly and from arc consistency)
  but not 3-consistent, and no ordering is backtrack-free, so `w < k` cannot be weakened;
* Freuder's binary tree, a root with two children: with two colors the preorder (width one) is
  backtrack-free and the postorder (width two) is not; with three colors the tree is strongly
  3-consistent and the postorder is backtrack-free;
* Freuder's path that is 3-consistent but not 2-consistent: an ordering of width one is not
  backtrack-free, so strong consistency cannot be weakened to `k`-consistency;
* a self-arc is a unary constraint: an edge with a unary constraint is strongly 2-consistent
  without node consistency, and 1-consistency fails when a self-arc allows no value;
* countermodels for each hypothesis of the arc-consistency characterization: an asymmetric
  constraint, an arc listed in one orientation, two node-inconsistent self-arcs, and an empty
  domain;
* arc consistency on an ordering of width one gives a backtrack-free ordering (also after AC-3).
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.CSP.StrongConsistency

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.ArcConsistency
open CSLibExtTest.Algorithms.Lean.CSP.TreeCSP CSLibExtTest.Algorithms.Lean.CSP.TreeCSPWidth

/-! ## Width two: the triangle with three colors -/

/-- Three pairwise-different variables with three colors. -/
def triangle3 : BinaryCSP (Fin 3) (Fin 3) := edgeCSP [(0, 1), (1, 2), (0, 2)] fun a b => a ≠ b

theorem triangle3_orderWidth (d : Fin 3 ≃ Fin (Fintype.card (Fin 3))) :
    triangle3.orderWidth d = 2 := by
  have hall : ∀ e : Equiv.Perm (Fin 3), triangle3.orderWidth (e.trans ord3) = 2 := by
    decide
  have hex : d = (d.trans ord3.symm).trans ord3 := by
    rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  rw [hex]
  exact hall _

theorem triangle3_constraintWidth : triangle3.constraintWidth = 2 := by
  obtain ⟨d, hd⟩ := BinaryCSP.exists_orderWidth_eq_constraintWidth triangle3
  rw [← hd]
  exact triangle3_orderWidth d

theorem triangle3_stronglyKConsistent :
    StronglyKConsistent triangle3 (fun _ => Finset.univ) 3 := by
  decide

/-- Freuder's theorem along every ordering. -/
example (d : Fin 3 ≃ Fin (Fintype.card (Fin 3))) :
    BacktrackFree triangle3 (fun _ => Finset.univ) d := by
  have hw : triangle3.orderWidth d < 3 := by
    calc triangle3.orderWidth d = 2 := triangle3_orderWidth d
      _ < 3 := by decide
  exact backtrackFree_of_stronglyKConsistent (k := 3) hw triangle3_stronglyKConsistent

/-- The same, evaluated directly over every partial solution on earlier variables. -/
example : BacktrackFree triangle3 (fun _ => Finset.univ) ord3 := by
  decide

/-- The existential form, and a solution. -/
example : ∃ d : Fin 3 ≃ Fin (Fintype.card (Fin 3)),
    BacktrackFree triangle3 (fun _ => Finset.univ) d := by
  have hk : triangle3.constraintWidth < 3 := by
    calc triangle3.constraintWidth = 2 := triangle3_constraintWidth
      _ < 3 := by decide
  exact exists_backtrackFree_of_stronglyKConsistent (k := 3) hk triangle3_stronglyKConsistent
example : ∃ σ, IsSolution triangle3 (fun _ => Finset.univ) σ := by
  have hk : triangle3.constraintWidth < 3 := by
    calc triangle3.constraintWidth = 2 := triangle3_constraintWidth
      _ < 3 := by decide
  exact exists_isSolution_of_stronglyKConsistent (k := 3) hk triangle3_stronglyKConsistent

/-- A first choice `x₀ = 2` is never undone: it extends to a solution. -/
example : ∃ σ, IsSolution triangle3 (fun _ => Finset.univ) σ ∧ σ 0 = 2 := by
  obtain ⟨σ, hσ, hagree⟩ := BacktrackFree.exists_isSolution_extend (P := triangle3)
    (dom := fun _ => Finset.univ) (d := ord3) (m := 1)
    (τ := Function.update (fun _ => none) 0 (some 2)) (by decide) (by decide) (by decide)
  refine ⟨σ, hσ, ?_⟩
  exact hagree 0 2 (by decide)

/-- `k`-consistency beyond the number of variables is vacuous; `0`-consistency always holds. -/
example : KConsistent triangle3 (fun _ => Finset.univ) 4 := by
  decide
example : KConsistent triangle (fun _ => ∅) 0 := by
  decide

/-! ## Two colors: strong 2-consistency is not enough at width two -/

example : StronglyKConsistent triangle (fun _ => Finset.univ) 2 := by
  decide
/-- The same from arc consistency, through the characterization. -/
example : StronglyKConsistent triangle (fun _ => Finset.univ) 2 := by
  have hsym : ArcConsistency.Symmetric triangle := by
    unfold ArcConsistency.Symmetric
    decide
  have hac : ∀ e ∈ triangle.arcs, ArcConsistent triangle (fun _ => Finset.univ) e := by
    unfold ArcConsistent
    decide
  refine (arcConsistent_iff_stronglyKConsistent_two (P := triangle)
    (dom := fun _ => Finset.univ) hsym (by decide) (by decide) (by decide)).mp hac
example : ¬KConsistent triangle (fun _ => Finset.univ) 3 := by
  decide
example : ¬BacktrackFree triangle (fun _ => Finset.univ) ord3 := by
  decide
/-- No ordering is backtrack-free, since there is no solution. -/
example (d : Fin 3 ≃ Fin (Fintype.card (Fin 3))) :
    ¬BacktrackFree triangle (fun _ => Finset.univ) d := by
  intro h
  obtain ⟨σ, hσ⟩ := h.exists_isSolution
  have hall : ∀ σ : Fin 3 → Fin 2, ¬IsSolution triangle (fun _ => Finset.univ) σ := by
    unfold IsSolution
    decide
  exact hall σ hσ

/-! ## Freuder's binary tree: preorder and postorder -/

/-- A root `0` with children `1` and `2`, `≠` constraints, two colors. -/
def tree2 : BinaryCSP (Fin 3) (Fin 2) := edgeCSP [(0, 1), (0, 2)] fun a b => a ≠ b
/-- The same tree with three colors. -/
def tree3 : BinaryCSP (Fin 3) (Fin 3) := edgeCSP [(0, 1), (0, 2)] fun a b => a ≠ b

/-- Postorder: the children `1` and `2`, then the root. -/
def postorder : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
  (Equiv.swap 0 2).trans ((Equiv.swap 0 1).trans ord3)

example : List.ofFn postorder.symm = [1, 2, 0] := by
  decide
example : tree2.orderWidth ord3 = 1 := by
  decide
example : tree2.orderWidth postorder = 2 := by
  decide
example : StronglyKConsistent tree2 (fun _ => Finset.univ) 2 := by
  decide
example : ¬KConsistent tree2 (fun _ => Finset.univ) 3 := by
  decide
/-- Preorder, width one, is backtrack-free by the theorem. -/
example : BacktrackFree tree2 (fun _ => Finset.univ) ord3 := by
  have hw : tree2.orderWidth ord3 < 2 := by decide
  have hs : StronglyKConsistent tree2 (fun _ => Finset.univ) 2 := by decide
  exact backtrackFree_of_stronglyKConsistent (k := 2) hw hs
/-- Postorder, width two, is not: the children may get different colors. -/
example : ¬BacktrackFree tree2 (fun _ => Finset.univ) postorder := by
  decide
/-- With three colors the tree is strongly 3-consistent and postorder is backtrack-free. -/
example : StronglyKConsistent tree3 (fun _ => Finset.univ) 3 := by
  decide
example : BacktrackFree tree3 (fun _ => Finset.univ) postorder := by
  have hw : tree3.orderWidth postorder < 3 := by decide
  have hs : StronglyKConsistent tree3 (fun _ => Finset.univ) 3 := by decide
  exact backtrackFree_of_stronglyKConsistent (k := 3) hw hs

/-! ## Freuder's path: 3-consistent but not 2-consistent -/

/-- The path `0 - 1 - 2` with `≠` over two colors; the ends can only take color `0`. -/
def pathEnds : BinaryCSP (Fin 3) (Fin 2) := edgeCSP [(0, 1), (1, 2)] fun a b => a ≠ b
/-- Domains `{0}`, `{0, 1}`, `{0}`. -/
def pathEndsDom : Fin 3 → Finset (Fin 2) := ![{0}, Finset.univ, {0}]

example : KConsistent pathEnds pathEndsDom 3 := by
  decide
example : ¬KConsistent pathEnds pathEndsDom 2 := by
  decide
/-- The middle variable first: width one, a solution exists, yet the ordering is not
backtrack-free, so `k`-consistency alone is not enough. -/
def middleFirst : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := (Equiv.swap 0 1).trans ord3
example : pathEnds.orderWidth middleFirst = 1 := by
  decide
example : IsSolution pathEnds pathEndsDom ![0, 1, 0] := by
  unfold IsSolution
  decide
example : ¬BacktrackFree pathEnds pathEndsDom middleFirst := by
  decide

/-! ## Self-arcs are unary constraints -/

/-- An edge `0 - 1` with `≠` over three colors and a self-arc at `0` forbidding color `0`. -/
def unaryEdge : BinaryCSP (Fin 2) (Fin 3) where
  arcs := [(0, 0), (0, 1), (1, 0)]
  allowed x y a b := if x = y then decide (a ≠ 0) else decide (a ≠ b)

example : StronglyKConsistent unaryEdge (fun _ => Finset.univ) 2 := by
  decide
example : ¬NodeConsistent unaryEdge (fun _ => Finset.univ) := by
  decide
/-- Freuder's theorem needs no node consistency: the self-arc is checked like any constraint. -/
example : ∃ σ, IsSolution unaryEdge (fun _ => Finset.univ) σ := by
  have hw : unaryEdge.orderWidth ord2 < 2 := by decide
  have hs : StronglyKConsistent unaryEdge (fun _ => Finset.univ) 2 := by decide
  have hk : unaryEdge.constraintWidth < 2 :=
    calc unaryEdge.constraintWidth ≤ unaryEdge.orderWidth ord2 :=
          BinaryCSP.constraintWidth_le_orderWidth unaryEdge ord2
      _ < 2 := hw
  exact exists_isSolution_of_stronglyKConsistent (k := 2) hk hs
/-- A self-arc allowing nothing: a nonempty domain, yet not 1-consistent. -/
def deadLoop : BinaryCSP (Fin 1) (Fin 2) := ⟨[(0, 0)], fun _ _ _ _ => false⟩
example : ¬KConsistent deadLoop (fun _ => Finset.univ) 1 := by
  decide

/-! ## Each hypothesis of the arc-consistency characterization is needed -/

/-- Symmetry: equality from `0` to `1`, disequality back. -/
example : ∀ e ∈ eqNeCSP.arcs, ArcConsistent eqNeCSP (fun _ => Finset.univ) e := by
  unfold ArcConsistent
  decide
example : ∀ e ∈ eqNeCSP.arcs, e.swap ∈ eqNeCSP.arcs := by
  decide
example : NodeConsistent eqNeCSP (fun _ => Finset.univ) := by
  decide
example : ¬StronglyKConsistent eqNeCSP (fun _ => Finset.univ) 2 := by
  decide

/-- Both orientations: only `(0, 1)` is listed, and `x₁ = 1` has no support at `0`. -/
def oneArc : BinaryCSP (Fin 2) (Fin 2) where
  arcs := [(0, 1)]
  allowed x y a b :=
    if x = 0 ∧ y = 1 then decide (b = 0) else if x = 1 ∧ y = 0 then decide (a = 0) else true

example : ArcConsistency.Symmetric oneArc := by
  unfold ArcConsistency.Symmetric
  decide
example : ∀ e ∈ oneArc.arcs, ArcConsistent oneArc (fun _ => Finset.univ) e := by
  unfold ArcConsistent
  decide
example : ¬StronglyKConsistent oneArc (fun _ => Finset.univ) 2 := by
  decide

/-- Node consistency, first direction: one variable whose self-arc allows only `0`. It is
strongly 2-consistent, but its arc is not consistent. -/
def loopZero : BinaryCSP (Fin 1) (Fin 2) := ⟨[(0, 0)], fun _ _ a b => decide (a = 0 ∧ b = 0)⟩

example : StronglyKConsistent loopZero (fun _ => Finset.univ) 2 := by
  decide
example : ¬∀ e ∈ loopZero.arcs, ArcConsistent loopZero (fun _ => Finset.univ) e := by
  unfold ArcConsistent
  decide

/-- Node consistency, second direction: every arc is consistent, but the self-arc at `1`
forbids the only support of `x₀ = 0`. -/
def loopOne : BinaryCSP (Fin 2) (Fin 2) where
  arcs := [(0, 1), (1, 0), (1, 1)]
  allowed x y a b :=
    if x = 0 ∧ y = 1 then !(a == 0 && b == 1)
    else if x = 1 ∧ y = 0 then !(b == 0 && a == 1)
    else if x = 1 ∧ y = 1 then (a == 1 || b == 1) else true

example : ArcConsistency.Symmetric loopOne := by
  unfold ArcConsistency.Symmetric
  decide
example : ∀ e ∈ loopOne.arcs, e.swap ∈ loopOne.arcs := by
  decide
example : ∀ e ∈ loopOne.arcs, ArcConsistent loopOne (fun _ => Finset.univ) e := by
  unfold ArcConsistent
  decide
example : ¬StronglyKConsistent loopOne (fun _ => Finset.univ) 2 := by
  decide

/-- Nonempty domains: an isolated variable with an empty domain is vacuously arc consistent
but not 1-consistent. -/
def isolated : BinaryCSP (Fin 1) (Fin 2) := ⟨[], fun _ _ _ _ => true⟩

example : ∀ e ∈ isolated.arcs, ArcConsistent isolated (fun _ => ∅) e := by
  unfold ArcConsistent
  decide
example : ¬KConsistent isolated (fun _ => ∅) 1 := by
  decide

/-! ## Arc consistency on an ordering of width one -/

/-- The two-color tree in preorder: arc consistency gives strong 2-consistency, and width one
makes the ordering backtrack-free. -/
example : BacktrackFree tree2 (fun _ => Finset.univ) ord3 := by
  have hsym : ArcConsistency.Symmetric tree2 := by
    unfold ArcConsistency.Symmetric
    decide
  have hac : ∀ e ∈ tree2.arcs, ArcConsistent tree2 (fun _ => Finset.univ) e := by
    unfold ArcConsistent
    decide
  have hs : StronglyKConsistent tree2 (fun _ => Finset.univ) 2 :=
    (arcConsistent_iff_stronglyKConsistent_two (P := tree2) (dom := fun _ => Finset.univ)
      hsym (by decide) (by decide) (by decide)).mp hac
  have hw : tree2.orderWidth ord3 < 2 := by decide
  exact backtrackFree_of_stronglyKConsistent (k := 2) hw hs

/-- After AC-3, an ordering of width at most one is backtrack-free when no domain is emptied,
for symmetric constraints listed in both orientations and no self-arcs. -/
example {X D : Type*} [DecidableEq X] [Fintype X] [DecidableEq D] (P : BinaryCSP X D)
    (hsym : ArcConsistency.Symmetric P) (hdist : ∀ e ∈ P.arcs, e.1 ≠ e.2)
    (hrev : ∀ e ∈ P.arcs, e.swap ∈ P.arcs) (dom : X → Finset D)
    (hne : ∀ x, ((ac3All P dom).ret x).Nonempty) {d : X ≃ Fin (Fintype.card X)}
    (hw : P.orderWidth d ≤ 1) : BacktrackFree P (ac3All P dom).ret d := by
  have hac : ∀ e ∈ P.arcs, ArcConsistent P (ac3All P dom).ret e :=
    arcConsistent_ac3 P hsym hdist dom
  have hnode : NodeConsistent P (ac3All P dom).ret :=
    fun x _ _ hmem => ((hdist (x, x) hmem) rfl).elim
  have hs : StronglyKConsistent P (ac3All P dom).ret 2 :=
    (arcConsistent_iff_stronglyKConsistent_two hsym hrev hnode hne).mp hac
  have hk2 : P.orderWidth d < 2 :=
    calc P.orderWidth d ≤ 1 := hw
      _ < 2 := by decide
  exact backtrackFree_of_stronglyKConsistent (k := 2) hk2 hs

#print axioms isPartialSolution_update_iff
#print axioms kConsistent_one_iff
#print axioms stronglyKConsistent_two_iff
#print axioms arcConsistent_iff_stronglyKConsistent_two
#print axioms exists_extend_of_kConsistent
#print axioms backtrackFree_of_stronglyKConsistent
#print axioms exists_backtrackFree_of_stronglyKConsistent
#print axioms BacktrackFree.exists_isSolution_extend
#print axioms BacktrackFree.exists_isSolution
#print axioms exists_isSolution_of_stronglyKConsistent
#print axioms triangle3_constraintWidth
#print axioms triangle3_stronglyKConsistent

end CSLibExtTest.Algorithms.Lean.CSP.StrongConsistency
