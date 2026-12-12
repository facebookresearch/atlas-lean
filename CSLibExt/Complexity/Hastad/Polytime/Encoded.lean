/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Pipeline
public import CSLibExt.Complexity.Hastad.Polytime.Edges

/-!
# Håstad's system and the constraint–variable game on edge lists

Concrete counterparts, on the edge lists of `CSLibExt.Complexity.Hastad.Polytime.Edges`, of
Håstad's system of equations (`hastadSys`) and of the constraint–variable game (`cspGame`) of an
encoded constraint system, with the equations relating them to the abstract constructions.

The local equations on an edge are a function of the projection's table (`testsOfTable`), which
makes no assumption on the body of `localTests`.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open Cslib.Complexity.PCPTheorem
open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF

/-! ### Håstad's system on edge lists -/

/-- **Equation tuple as an XOR constraint.** The tuple `(x₁, x₂, x₃, b)` stands for the equation
`x₁ ⊕ x₂ ⊕ x₃ = b`. -/
def toXor (c : ℕ × ℕ × ℕ × Bool) : XorConstraint :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

/-- **Håstad's system on an edge list.** For a map `T` from tables to local equations and numbers
`offA`, `bB`, `bA`, the list of tuples `(offA + v * bA + j, u * bB + i₁, u * bB + i₂, b)` over the
edges `(u, v, t)` of `es` (outer) and the local equations `(j, i₁, i₂, b)` of `T t` (inner). -/
def sysEnc (T : List ℕ → List (ℕ × ℕ × ℕ × Bool)) (offA bB bA : ℕ)
    (es : List (ℕ × ℕ × List ℕ)) : List (ℕ × ℕ × ℕ × Bool) :=
  es.flatMap fun e => (T e.2.2).map fun t =>
    (offA + e.2.1 * bA + t.1, e.1 * bB + t.2.1, e.1 * bB + t.2.2.1, t.2.2.2)

/-- **Håstad's system on the edge list.** If `T (projTable π) = localTests p q G.LA G.LB π` for
every projection `π : Fin G.LA → Fin G.LB`, then `hastadSys p q G` is the list of `toXor c` over
`c ∈ sysEnc T (G.nU * blkB G) (blkB G) (blkA G) G.encEdges`. -/
theorem hastadSys_eq_map_sysEnc (p q : ℕ) (G : IGame) (T : List ℕ → List (ℕ × ℕ × ℕ × Bool))
    (hT : ∀ π : Fin G.LA → Fin G.LB, T (projTable π) = localTests p q G.LA G.LB π) :
    hastadSys p q G = (sysEnc T (G.nU * blkB G) (blkB G) (blkA G) G.encEdges).map toXor := by
  simp only [hastadSys, sysEnc, IGame.encEdges, List.flatMap_map, List.map_flatMap, List.map_map]
  congr 1
  funext e
  rw [hT]
  rfl

/-- **Four-clause gadget of an equation tuple.** For `(x₁, x₂, x₃, b)`, the clauses
`(x₁ ∨ x₂ ∨ x₃ᵇ)`, `(x₁ ∨ ¬x₂ ∨ ¬x₃ᵇ)`, `(¬x₁ ∨ x₂ ∨ ¬x₃ᵇ)`, `(¬x₁ ∨ ¬x₂ ∨ x₃ᵇ)`, where `x₃ᵇ`
is the literal `(x₃, b)`; it is `xorGadget (toXor c)`. -/
def gadgetEnc (c : ℕ × ℕ × ℕ × Bool) : Cslib.Logic.LegacyPL.CNF :=
  [[(c.1, true), (c.2.1, true), (c.2.2.1, c.2.2.2)],
   [(c.1, true), (c.2.1, false), (c.2.2.1, !c.2.2.2)],
   [(c.1, false), (c.2.1, true), (c.2.2.1, !c.2.2.2)],
   [(c.1, false), (c.2.1, false), (c.2.2.1, c.2.2.2)]]

/-- **Gadgets of equation tuples.** For a list `S` of tuples,
`xorSysCNF (S.map toXor) = S.flatMap gadgetEnc`. -/
theorem xorSysCNF_map_toXor (S : List (ℕ × ℕ × ℕ × Bool)) :
    xorSysCNF (S.map toXor) = S.flatMap gadgetEnc := by
  simp only [xorSysCNF, List.flatMap_map]
  rfl

open Classical in
/-- **Local equations of a table.** If `t` is the table of a projection `π : Fin LA → Fin LB`, the
list `localTests p q LA LB π`; otherwise the empty list. -/
noncomputable def testsOfTable (p q LA LB : ℕ) (t : List ℕ) : List (ℕ × ℕ × ℕ × Bool) :=
  if h : ∃ π : Fin LA → Fin LB, projTable π = t then localTests p q LA LB h.choose else []

/-- **Local equations of a projection's table.** If `a = LA` and `b = LB`, then for every
`π : Fin a → Fin b`, `testsOfTable p q LA LB (projTable π) = localTests p q a b π`. -/
theorem testsOfTable_projTable {p q LA LB a b : ℕ} (ha : a = LA) (hb : b = LB)
    (π : Fin a → Fin b) : testsOfTable p q LA LB (projTable π) = localTests p q a b π := by
  subst ha hb
  unfold testsOfTable
  split
  · next h => rw [projTable_injective h.choose_spec]
  · next h => exact absurd ⟨π, rfl⟩ h

/-! ### The constraint–variable game on edge lists -/

/-- **Satisfiable predicate.** `predSat pred` holds when `pred a b = true` for some
`a b : Fin 16`. -/
def predSat (pred : Fin 16 → Fin 16 → Bool) : Bool :=
  (List.finRange 16).any fun a => (List.finRange 16).any fun b => pred a b

/-- **Repaired predicate.** `pred` itself if it is satisfiable, and `a ≠ b` otherwise. -/
def fixPred (pred : Fin 16 → Fin 16 → Bool) : Fin 16 → Fin 16 → Bool :=
  if predSat pred then pred else fun a b => decide (a ≠ b)

/-- **First endpoint of a repaired constraint.** `(fixEdge e).u = e.u`. -/
theorem fixEdge_u (e : Edge16) : (fixEdge e).u = e.u := by
  unfold fixEdge; split <;> rfl

/-- **Second endpoint of a repaired constraint.** `(fixEdge e).v` is `e.v` if `e.pred` is
satisfiable and `e.u` otherwise. -/
theorem fixEdge_v (e : Edge16) : (fixEdge e).v = if predSat e.pred then e.v else e.u := by
  unfold fixEdge predSat; split <;> simp_all

/-- **Predicate of a repaired constraint.** `(fixEdge e).pred = fixPred e.pred`. -/
theorem fixEdge_pred (e : Edge16) : (fixEdge e).pred = fixPred e.pred := by
  unfold fixEdge fixPred predSat; split <;> simp_all

/-- **Data of a constraint table.** For a truth table `tbl` with predicate `P = decodePred16 tbl`,
the triple of `predSat P` and the tables of `l ↦ (normLabel (fixPred P) l).1` and
`l ↦ (normLabel (fixPred P) l).2`. -/
def tblInfo (tbl : List Bool) : Bool × List ℕ × List ℕ :=
  (predSat (decodePred16 tbl), projTable fun l => (normLabel (fixPred (decodePred16 tbl)) l).1,
    projTable fun l => (normLabel (fixPred (decodePred16 tbl)) l).2)

/-- **Only the first 256 entries of a truth table matter.**
`decodePred16 (tbl.take 256) = decodePred16 tbl`. -/
theorem decodePred16_take (tbl : List Bool) : decodePred16 (tbl.take 256) = decodePred16 tbl := by
  funext a b
  have h : 16 * a.val + b.val < 256 := by omega
  simp only [decodePred16, List.getD_eq_getElem?_getD, List.getElem?_take, h, ↓reduceIte]

/-- **Only the first 256 entries of a truth table matter.**
`tblInfo (tbl.take 256) = tblInfo tbl`. -/
theorem tblInfo_take (tbl : List Bool) : tblInfo (tbl.take 256) = tblInfo tbl := by
  simp only [tblInfo, decodePred16_take]

/-- **Edges of one encoded constraint.** For the `i`-th encoded constraint `((u, v), tbl)`, the
two edges `(i, u, t₁)` and `(i, v', t₂)` where `(s, t₁, t₂) = tblInfo tbl` and `v' = v` if `s`
holds and `v' = u` otherwise. -/
def cspEdgeEnc (ei : Edge16Enc × ℕ) : List (ℕ × ℕ × List ℕ) :=
  [(ei.2, ei.1.1.1, (tblInfo ei.1.2).2.1),
   (ei.2, if (tblInfo ei.1.2).1 then ei.1.1.2 else ei.1.1.1, (tblInfo ei.1.2).2.2)]

/-- **Edge list of the constraint–variable game.** For an encoded constraint system
`C = (n, es)`, the edge list of `cspGame (decodeCSP16 C)` is the concatenation of
`cspEdgeEnc (e, i)` over the pairs `(e, i)` of an encoded constraint and its position. -/
theorem encEdges_cspGame (C : CSP16Enc) :
    (cspGame (decodeCSP16 C)).encEdges = C.2.zipIdx.flatMap cspEdgeEnc := by
  simp only [IGame.encEdges, cspGame, decodeCSP16, List.zipIdx_map, List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext ei
  simp only [cspEdgeEnc, tblInfo, fixEdge_u, fixEdge_v, fixEdge_pred]
  congr

end Cslib.Complexity.Hastad
