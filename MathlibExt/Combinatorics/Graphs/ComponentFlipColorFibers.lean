/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # All proper two-colorings relative to one reference coloring -/

@[expose] public section
namespace PaletteFlips
open SimpleGraph

/-- **Two proper Boolean colorings differ by a constant bit along each walk.**
Across an edge both colors flip, so their XOR stays fixed from one endpoint to the other.
The walk may repeat vertices or consist of no edges.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.2.1, the two-coloring problem and Figure 6.2, pp. 200–203,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The cited pages give
the 2-coloring problem and a componentwise coloring algorithm; this invariance is derived here.
-/
theorem sameAlong {V : Type*} {G : SimpleGraph V} (a b : G.Coloring Bool) {u v : V}
    (p : G.Walk u v) : (a u ^^ b u)=(a v ^^ b v) := by
  induction p with
  | nil => rfl
  | @cons x y z e tail ih =>
    have left := a.valid e; have right := b.valid e
    have h : (a x ^^ b x)=(a y ^^ b y) := by
      cases e₁ : a x <;> cases e₂ : b x <;> cases e₃ : a y <;> cases e₄ : b y <;> simp_all
    exact h.trans ih

/-- **A Boolean flag on each connected component parametrizes every proper two-coloring.**
Fix a reference coloring and exchange its two color names on exactly the flagged
components. The inverse map compares an arbitrary proper coloring with the reference;
their pointwise XOR cannot change across an edge, and hence descends to the component.
No connectedness assumption or choice of one representative per component is necessary.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.2.1, the two-coloring problem and Figure 6.2, pp. 200–203,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The cited pages give
the 2-coloring problem and a componentwise coloring algorithm; this equivalence is derived
here. -/
def coordinates {V : Type*} (G : SimpleGraph V) (ref : G.Coloring Bool) :
    (G.ConnectedComponent → Bool) ≃ G.Coloring Bool where
  toFun f := Coloring.mk (fun v => ref v ^^ f (G.connectedComponentMk v)) (by
    intro u v edge; have r := ref.valid edge
    rw [ConnectedComponent.connectedComponentMk_eq_of_adj edge]
    cases f (G.connectedComponentMk v) <;> simp_all)
  invFun b := ConnectedComponent.lift (fun v => ref v ^^ b v) (fun _ _ p _ => sameAlong ref b p)
  left_inv f := by
    funext c; refine ConnectedComponent.ind (fun x => ?_) c
    change (ref x ^^ (ref x ^^ f (G.connectedComponentMk x)))=_; simp
  right_inv b := by
    ext v; change (ref v ^^ (ref v ^^ b v))=b v; simp

/-- **The coloring produced by a flag function uses the flag at the vertex's component.**
This pointwise equation applies whether the reference puts true or false at the vertex.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.2.1, the two-coloring problem and Figure 6.2, pp. 200–203,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The cited pages give
the 2-coloring problem and a componentwise coloring algorithm; this formula is derived here. -/
theorem apply_flag {V : Type*} (G : SimpleGraph V) (ref : G.Coloring Bool)
    (f : G.ConnectedComponent → Bool) (v : V) :
    coordinates G ref f v=(ref v ^^ f (G.connectedComponentMk v)) := rfl

/-- **With named Boolean colors a finite colorable graph has two choices per component.**
For a finite vertex type and one supplied proper reference, the number of proper
assignments is $2^c$, where $c$ counts the connected components. Each isolated vertex
contributes its own factor two; the graph on no vertices has one empty assignment.
Colorings that differ by a global exchange are counted separately unless they coincide.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.2.1, the two-coloring problem and Figure 6.2, pp. 200–203,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The counting
statement is derived here from independent component flips in the two-coloring setting; the
referenced algorithm is a decision procedure. -/
theorem count {V : Type*} [Finite V] (G : SimpleGraph V) (ref : G.Coloring Bool) :
    Nat.card (G.Coloring Bool)=2^Nat.card G.ConnectedComponent := by
  simpa [Nat.card_fun] using Nat.card_congr (coordinates G ref).symm

end PaletteFlips
