/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Boundary weights of the signed four-vertex exclusive-or gadget

In the vertex order left, right, top, bottom, the first two vertices are attachment points.
A cycle cover already chosen outside the gadget may have filled the incoming or outgoing edge
at either attachment. The remaining internal rows must be matched bijectively to the remaining
columns. It is their *signed sum*, not their number, that enforces exclusivity.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
author web draft, Figure 9.3 and the discussion of the exclusive-or gadget in the proof of
Theorem 9.8, pp. 176–178, <https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

public section

namespace ComplexityTheory.CycleCoverPorts

/-- **Internal directed weights of the exclusive-or gadget.**
Rows give the source and columns the destination of an edge; indices in order are left port,
right port, top and bottom. Missing edges have weight zero. The top loop has weight $-1$ and
the bottom loop has weight $1$. The two outside channels go in at one port and out at the other.

Source: Arora and Barak, 8 January 2007 draft, Figure 9.3, p. 177,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is its signed four-vertex adjacency
matrix, with the exterior half-edges kept separate rather than included as matrix entries. -/
@[expose] def weights : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, -1, 1, -1; 0, 0, 1, 3; 1, 1, -1, 1; 0, 2, 1, 1]

private def matchSum : List (Fin 4) → List (Fin 4) → ℤ
  | [], cs => if cs.isEmpty then 1 else 0
  | r :: rs, cs => (cs.map fun c ↦ weights r c * matchSum rs (cs.erase c)).sum

/-- **Signed mass of the remaining internal matchings.**
Given four Boolean flags for externally filled incoming slots at the left and right ports and
externally filled outgoing slots at the same ports, sum the weights of all internal bijections
from unused rows to unused columns. Each weight multiplies the four-vertex matrix entries on
the chosen directed edges. An imbalance leaves no bijection, and hence gives zero mass.

Source: Arora and Barak, 8 January 2007 draft, Figure 9.3 and its analysis, pp. 177–178,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This defines the boundary sum explicitly,
including crossed, unmatched and unused exterior slots. -/
def boundary (inL inR outL outR : Bool) : ℤ :=
  let available (left right : Bool) (i : Fin 4) :=
    if i = 0 then !left else if i = 1 then !right else true
  let rows := (List.finRange 4).filter (available outL outR)
  let cols := (List.finRange 4).filter (available inL inR)
  matchSum rows cols

/-- **Only the two single through-channels survive signed cancellation.**
Of all sixteen Boolean boundary patterns, exactly two have nonzero total internal weight:
enter left and exit right only, or enter right and exit left only. Each has weight $4$. In
particular the case of two simultaneous traversals has weight zero, as do the empty boundary
and returning to the same attachment point.

Source: Arora and Barak, 8 January 2007 draft, Figure 9.3 and the proof of Theorem 9.8,
pp. 177–178, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives factor four
for exactly one channel and zero contribution otherwise. This evaluates all boundary minors. -/
theorem boundary_eq (a b c d : Bool) : boundary a b c d =
    if (a && !b && !c && d) || (!a && b && c && !d) then 4 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Permanent with four symbolic closure edges.**
Add arbitrary weights $a,b,c,d$ on the left/right by left/right port submatrix, keeping all
internal edge weights of the signed gadget. Over any commutative ring its permanent becomes
$4(b+c)$, independent of $a,d$. The two opposite traversals contribute linearly; even the
terms quadratic in the added weights cancel. In characteristic two the two coefficients vanish.

Source: Arora and Barak, 8 January 2007 draft, Figure 9.3 and its boundary analysis,
pp. 177–178, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source states the
integer single-channel factor. This polynomial identity over a commutative ring is derived here. -/
theorem closed_permanent {R : Type*} [CommRing R] (a b c d : R) :
    (!![a, b-1, 1, -1; c, d, 1, 3; 1, 1, -1, 1; 0, 2, 1, 1] : Matrix (Fin 4) (Fin 4) R).permanent =
      4 * (b + c) := by
  let term (i j k l : Fin 4) :=
    let A : Matrix (Fin 4) (Fin 4) R := !![a, b-1, 1, -1; c, d, 1, 3; 1, 1, -1, 1; 0, 2, 1, 1]
    A i 0 * A j 1 * A k 2 * A l 3
  let indices (p : Equiv.Perm (Fin 4)) := (p 0,p 1,p 2,p 3)
  let ts : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
     (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
     (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
     (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]
  have hi : Function.Injective indices := by
    intro p q he; apply Equiv.ext; intro v; fin_cases v
    · exact congrArg Prod.fst he
    · exact congrArg (fun s ↦ s.2.1) he
    · exact congrArg (fun s ↦ s.2.2.1) he
    · exact congrArg (fun s ↦ s.2.2.2) he
  have hset : Finset.univ.image indices = ts.toFinset := by decide +revert
  let f (s : Fin 4 × Fin 4 × Fin 4 × Fin 4) := term s.1 s.2.1 s.2.2.1 s.2.2.2
  calc _ = ∑ p, f (indices p) := by
          unfold Matrix.permanent; apply Finset.sum_congr rfl; intro p _
          simp [f,indices,term,Fin.prod_univ_four]
    _ = ∑ s ∈ ts.toFinset, f s := by rw [← hset, Finset.sum_image hi.injOn]
    _ = (ts.map f).sum := by rw [List.sum_toFinset _ (by decide : ts.Nodup)]
    _ = _ := by norm_num [ts, f, term, List.map_cons, List.sum_cons, Matrix.cons_val]; ring

/-- **Composing independent exclusive-or constraints in a cycle-cover sum.**
Fix any finite set of exterior configurations with integer weights. Each configuration fixes
four port-occupancy bits for each of $m$ disjoint copies of the signed gadget. Summing the
exterior weight times all the corresponding internal boundary sums gives $4^m$ times the total
exterior weight of configurations satisfying every exclusive-or constraint. No probabilistic
independence is assumed: the exterior may correlate any of the occupancies.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 9.8, pp. 177–178,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source multiplies by four per
traversed gadget. This identity isolates that local counting step without a hardness reduction. -/
theorem compose {E : Type*} (outside : Finset E) (w : E → ℤ) (m : ℕ)
    (a b c d : E → Fin m → Bool) :
    ∑ e ∈ outside, w e * ∏ i, boundary (a e i) (b e i) (c e i) (d e i) =
      4 ^ m * ∑ e ∈ outside with ∀ i, (a e i && !b e i && !c e i && d e i) ||
        (!a e i && b e i && c e i && !d e i), w e := by
  rw [Finset.mul_sum, Finset.sum_filter]; apply Finset.sum_congr rfl; intro e _
  simp_rw [boundary_eq]
  split_ifs with h
  · simp [h, mul_comm]
  · push Not at h; obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

end ComplexityTheory.CycleCoverPorts
