/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.LineBundleForests
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.NormNum

open MetaMathlibExt MetaMathlibExt.LabeledDigraph.LineBundle Finset Matrix

-- Two distinct arcs 0 → 1, a return arc 1 → 0, a loop at 1, and a branch 2 → 1.
private abbrev G : LabeledDigraph (Fin 3) (Fin 5) Unit :=
  ⟨![0, 0, 1, 1, 2], ![1, 1, 0, 1, 1], fun _ => ()⟩
private abbrev c : Fin 5 → ℤ := ![2, 5, 7, 11, 13]
private abbrev t : Fin 5 → ℤ := ![3, -1, 2, -1, 17]
example : Fintype.card (Choice G) = 4 := by decide +kernel
example : laplacian G c t = !![7, -1, 0; -14, 29, 0; 0, -221, 13] := by decide +kernel
example : (univ.image (term G c t)) = {-910, 1365, 572, 1430} := by decide +kernel
example : (∑ q : Choice G, term G c t q) = 2457 := by decide +kernel
example : (laplacian G c t).det = 2457 := (directed G c t).trans (by decide +kernel)
-- The matrix changes when the transport on the branch changes, but its determinant does not.
private abbrev t' : Fin 5 → ℤ := ![3, -1, 2, -1, 0]
example : (laplacian G c t') 2 1 = 0 ∧ (laplacian G c t') 1 1 = 29 := by decide +kernel
example : (laplacian G c t').det = (laplacian G c t).det := by
  apply det_congr_cycle_products; decide +kernel
-- A branch in only one choice need not be invisible to the determinant. The arc 0→1
-- feeds the loop if 1 chooses itself, but lies on a 2-cycle if 1 chooses 0.
private abbrev forkG : LabeledDigraph (Fin 2) (Fin 3) Unit :=
  ⟨![0, 1, 1], ![1, 1, 0], fun _ => ()⟩
example : (laplacian forkG (fun _ => (1 : ℤ)) ![1, 0, 1]).det = 1 ∧
    (laplacian forkG (fun _ => (1 : ℤ)) ![2, 0, 1]).det = 0 := by
  rw [directed, directed]; decide +kernel
-- Removing vertex 0 leaves a branch to the boundary as well as the possible internal loop.
private abbrev I : Finset (Fin 3) := {1, 2}
example : ((laplacian G c t).submatrix (fun i : I => i.val) (fun i : I => i.val)).det = 377 := by
  rw [dirichlet]; decide +kernel
example : ((laplacian G c (fun _ => 1)).submatrix (fun i : I => i.val) (fun i : I => i.val)).det =
    91 := by
  rw [trivial_dirichlet]; decide +kernel

-- Each of the two orientations of the triangle gives factor two; the six choices containing
-- an immediately reversed edge have unit holonomy and contribute zero.
private abbrev tri : LabeledDigraph (Fin 3) (Fin 6) Unit :=
  ⟨![0, 1, 2, 1, 2, 0], ![1, 2, 0, 0, 1, 2], fun _ => ()⟩
private abbrev sign (e : Fin 6) : Bool := decide (e = 0 ∨ e = 3)
example : (laplacian tri (fun _ => (1 : ℤ)) (fun e => if sign e then -1 else 1)).det = 4 := by
  rw [signed]; decide +kernel
example : (univ.filter (fun q : Choice tri => term tri (fun _ => (1 : ℤ))
    (fun e => if sign e then -1 else 1) q ≠ 0)).card = 2 := by decide +kernel
-- The cycle sets contain the fixed point at 0 and the 2-cycle 2 ↔ 3, but neither
-- transient vertex (1 and 4 both flow into the latter cycle).
private abbrev f : Fin 5 → Fin 5 := ![0, 2, 3, 2, 1]
example : cycles f = {{0}, {2, 3}} := by decide +kernel
-- A sink forces a zero row and zero forest count, but the empty graph has the empty choice.
private abbrev sinkG : LabeledDigraph (Fin 1) (Fin 0) Unit := ⟨Fin.elim0, Fin.elim0, fun _ => ()⟩
private abbrev emptyG : LabeledDigraph (Fin 0) (Fin 0) Unit := ⟨Fin.elim0, Fin.elim0, fun _ => ()⟩
example : (laplacian sinkG (fun _ => (1 : ℤ)) (fun _ => 1)).det = 0 := by
  rw [directed]; decide +kernel
example : (laplacian emptyG (fun _ => (1 : ℤ)) (fun _ => 1)).det = 1 := by
  rw [directed]; decide +kernel

-- The clockwise conductance product is 30 and the counterclockwise one is 1001. With
-- reciprocal monodromies 2 and 1/2 their oriented sum is -30 + 1001/2, not a common
-- conductance product times an unoriented factor.
private abbrev p := finRotate 3
private abbrev fw : Fin 3 → ℚ := ![2, 3, 5]
private abbrev bw : Fin 3 → ℚ := ![7, 11, 13]
private def z (i : Fin 3) : ℚˣ := if i = 0 then Units.mk0 2 (by norm_num) else 1
example : (of fun i j : Fin 3 => fw i * ((if i = j then (1 : ℚ) else 0) -
    if p i = j then (z i : ℚ) else 0) + bw i * ((if i = j then 1 else 0) -
    if p.symm i = j then (↑(z (p.symm i))⁻¹ : ℚ) else 0)).det = 941 / 2 := by
  have walk : ∀ i j : Fin 3, ∃ k : Fin 3, (p : Fin 3 → Fin 3)^[k.val] i = j := by decide +kernel
  rw [reciprocal_cycle p (fun i j => (walk i j).elim (fun k hk => ⟨k.val, hk⟩)) fw bw z]
  decide +kernel
