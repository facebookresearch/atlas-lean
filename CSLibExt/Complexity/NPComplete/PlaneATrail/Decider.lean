/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlaneATrail.Optimum
public import MathlibExt.Data.List.ReachClosure

/-!
# An explicit decider for the plane A-trail turning-cost problem

`decider i` decides whether a plane instance `i` is a yes-instance by explicit computation on its
lists: it checks well-formedness, the rotation system, four-regularity, connectivity (by repeated
relaxation) and Euler's relation (by counting least darts of face orbits), computes a face
two-colouring as the corner-and-black-pair class of the dart `0` (by repeated relaxation),
computes the Kruskal tree in increasing order of weight (each vertex by one relaxation), and
compares the state cost of the Kruskal tree with the cost bound, in exact rational arithmetic on
numerator–denominator pairs. Darts `(v, j)` are numbered `4 v + j`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

namespace PlaneTurningCostInstance

open MetaMathlibExt.ReachClosure

variable (i : PlaneTurningCostInstance)

/-! ### Fractions -/

/- Sum of fractions given as numerator–denominator pairs. -/
def addF (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)

/- Strict comparison of fractions given as numerator–denominator pairs. -/
def ltF (x y : ℕ × ℕ) : Bool := decide (x.1 * y.2 < y.1 * x.2)

/-! ### Darts as numbers -/

/- The vertices `0, …, min n r - 1`, where `r` is the number of rotations. -/
def verts : List ℕ := List.range (min i.1.1 i.2.length)

/- The darts `0, …, 4 min n r - 1`. -/
def dartsN : List ℕ := List.range (4 * min i.1.1 i.2.length)

/- The edge of the dart numbered `d`. -/
def edgeOf (d : ℕ) : ℕ := (i.rotation (d / 4)).getD (d % 4) 0

/- The opposite dart of the dart numbered `d`. -/
def alphaN (d : ℕ) : ℕ :=
  4 * i.other (d / 4) (i.edgeOf d) + (i.rotation (i.other (d / 4) (i.edgeOf d))).idxOf (i.edgeOf d)

/- The dart numbered `d` turned by `t` positions around its vertex. -/
def turnN (t d : ℕ) : ℕ := 4 * (d / 4) + (d % 4 + t) % 4

/- The preimage of a dart under the corner permutation `ψ = α ∘ rot`: `rot⁻¹ (α d)`. -/
def psiInvN (d : ℕ) : ℕ := turnN 3 (i.alphaN d)

/-! ### The colouring -/

/- The predecessors for the corner-and-opposite-pair relation of all low darts. -/
def predsH (e : ℕ) : List ℕ := [i.psiInvN e, turnN 2 e]

/- The darts in the class of the dart `0` for the corners and all low opposite pairs. -/
def colourFlags : List Bool := closure (4 * min i.1.1 i.2.length) i.predsH 0

/- The colour of the dart numbered `d`. -/
def colN (d : ℕ) : Bool := i.colourFlags.getD d false

/- The black dart among `(v, 0)` and `(v, 1)`, numbered. -/
def blackLowN (v : ℕ) : ℕ := if i.colN (4 * v) then 4 * v else 4 * v + 1

/- The position of the white dart among `(v, 0)` and `(v, 1)`. -/
def wlN (v : ℕ) : ℕ := if i.colN (4 * v) then 1 else 0

/-! ### Costs -/

/- The turning cost of the pairing of edges `e` and `f` at `v`, as a fraction. -/
def pairCostF (v e f : ℕ) : ℕ × ℕ :=
  match i.1.2.2.1.find? (fun c => c.1 = v ∧ ((c.2.1 = e ∧ c.2.2.1 = f) ∨
      (c.2.1 = f ∧ c.2.2.1 = e))) with
  | some c => (c.2.2.2.1, c.2.2.2.2)
  | none => (0, 1)

/- The `j`-th edge around `v`, with `j` taken modulo four. -/
def rotE (v j : ℕ) : ℕ := (i.rotation v).getD (j % 4) 0

/- The cost of the "in" transitions at `v`, as a fraction. -/
def costInF (v : ℕ) : ℕ × ℕ :=
  addF (i.pairCostF v (i.rotE v (i.wlN v)) (i.rotE v (i.wlN v + 1)))
    (i.pairCostF v (i.rotE v (i.wlN v + 2)) (i.rotE v (i.wlN v + 3)))

/- The cost of the "out" transitions at `v`, as a fraction. -/
def costOutF (v : ℕ) : ℕ × ℕ :=
  addF (i.pairCostF v (i.rotE v (i.wlN v)) (i.rotE v (i.wlN v + 3)))
    (i.pairCostF v (i.rotE v (i.wlN v + 2)) (i.rotE v (i.wlN v + 1)))

/- The order of vertices by weight, ties broken by index. -/
def keyLt (u v : ℕ) : Bool :=
  ltF (addF (i.costInF u) (i.costOutF v)) (addF (i.costInF v) (i.costOutF u)) ||
    (!ltF (addF (i.costInF v) (i.costOutF u)) (addF (i.costInF u) (i.costOutF v)) && decide (u < v))

/-! ### The Kruskal tree -/

/- The dart `d` is the black low dart of a vertex lighter than `v`. -/
def inTB (v d : ℕ) : Bool := decide (d = i.blackLowN (d / 4)) && i.keyLt (d / 4) v

/- The predecessors for the corner-and-black-pair relation of the vertices lighter than `v`. -/
def predsT (v e : ℕ) : List ℕ :=
  [i.psiInvN e] ++ if i.inTB v e || i.inTB v (turnN 2 e) then [turnN 2 e] else []

/- The vertex `v` is in the Kruskal tree: its black pair is not joined through lighter vertices. -/
def inKruskal (v : ℕ) : Bool :=
  !(closure (4 * min i.1.1 i.2.length) (i.predsT v) (i.blackLowN v)).getD
    (turnN 2 (i.blackLowN v)) false

/- The state cost of the Kruskal tree, as a fraction. -/
def treeCostF : ℕ × ℕ :=
  i.verts.foldl (fun s v => addF s (if i.inKruskal v then i.costInF v else i.costOutF v)) (0, 1)

/- The cost check: the state cost of the Kruskal tree is at most the cost bound. -/
def costCheck : Bool := decide (i.treeCostF.1 * i.1.2.2.2.2 ≤ i.1.2.2.2.1 * i.treeCostF.2)

/-! ### The structural checks -/

/- The vertices adjacent to `w` through some edge, as predecessors. -/
def predsV (w : ℕ) : List ℕ :=
  (i.1.2.1.map fun p => if p.1 = w then [p.2] else if p.2 = w then [p.1] else []).flatten

/- Connectivity: every vertex is reached from `0`. -/
def connCheck : Bool := (closure i.1.1 i.predsV 0).all id && decide (0 < i.1.1)

/- The number of faces, computed from its definition. -/
def facesCount : ℕ :=
  ((List.range (2 * i.1.2.1.length)).filter fun d =>
    (List.range (2 * i.1.2.1.length)).all fun n => d ≤ (i.faceStep)^[n] d).length

/- The rotation-system check at one vertex. -/
def rotCheckAt (v : ℕ) : Bool :=
  decide ((i.rotation v).Nodup) &&
    (i.rotation v).all (fun k =>
        decide (k < i.1.2.1.length ∧ ((i.edge k).1 = v ∨ (i.edge k).2 = v))) &&
    (List.range i.1.2.1.length).all fun k =>
      !decide ((i.edge k).1 = v ∨ (i.edge k).2 = v) || decide (k ∈ i.rotation v)

/- Well-formedness of the turning-cost instance. -/
def wfCheck : Bool :=
  i.1.2.1.all (fun p => decide (p.1 < i.1.1 ∧ p.2 < i.1.1 ∧ p.1 ≠ p.2)) &&
    decide ((i.1.2.2.1.map fun c => (c.1, min c.2.1 c.2.2.1, max c.2.1 c.2.2.1)).Nodup) &&
    i.1.2.2.1.all (fun c => decide (0 < c.2.2.2.2)) && decide (0 < i.1.2.2.2.2)

/- All structural checks: well-formedness, four-regularity, the rotation system, at least one
edge, connectivity and Euler's relation. -/
def structCheck : Bool :=
  i.wfCheck && decide (i.1.1 ≤ i.2.length) &&
    i.verts.all (fun v => decide ((i.rotation v).length = 4) && i.rotCheckAt v) &&
    decide (0 < i.1.2.1.length) && i.connCheck && decide (i.1.1 + i.facesCount = i.1.2.1.length + 2)

/-- **The decider.** The Boolean decision procedure for the plane A-trail turning-cost problem: the
structural check of the instance (well-formedness, a four-regular rotation system, at least one
edge, connectivity and Euler's relation), followed by the comparison of the cost of the Kruskal
tree with the bound.

Source: introduced here. -/
def decider : Bool := i.structCheck && i.costCheck

end PlaneTurningCostInstance

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
