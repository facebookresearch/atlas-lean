/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.EdgeUnique
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCellBridge
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.Orientation
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.RingNF

/-!
# Corner weight at a left turn into direction east

At a left turn of a simple closed walk consisting of a south step followed by an east step, the
vertex of the turn has corner weight `+1` for the interior when the cell to the left of the walk is
inside, and `-1` when it is outside. The other three directions are handled in the sibling files
`LeftCornerN`, `LeftCornerE`, `LeftCornerS`, `LeftCornerW`.

## Main results

* `StatMech.Onsager.LeftCornerE.cornerWeight_leftTurn_E`.
-/

@[expose] public section

namespace StatMech.Onsager.LeftCornerE

open Finset StatMech.Onsager.BaseCase StatMech.Onsager.NoDoubleWind StatMech.Onsager.WalkCrossing
  StatMech.Onsager.JordanParity StatMech.Onsager.RayFlipV StatMech.Onsager.RayFlipH
  StatMech.Onsager.EdgeUnique StatMech.Onsager.CellCount StatMech.Onsager.CellEuler
  StatMech.Onsager.InteriorCells StatMech.Onsager.WalkCellBridge StatMech.Onsager.Orientation

variable {n : ℕ} [NeZero n]

/-- If the corner count `c` at a vertex is the number of the four parities `o, p, q, r` of its
  surrounding cells that equal `1`, and `p`, `q`, `r` all equal `o + 1`, then `cornerWeight c` is
  `1` when `o = 1` and `-1` otherwise. -/
private lemma cornerWeight_of_odd_one_out {c : ℕ} (o p q r : ZMod 2) (hp : p = o + 1)
    (hq : q = o + 1) (hr : r = o + 1)
    (hcc : (c : ℤ) = (if o = 1 then 1 else 0) + (if p = 1 then 1 else 0)
      + (if q = 1 then 1 else 0) + (if r = 1 then 1 else 0)) :
    cornerWeight c = if o = 1 then 1 else -1 := by
  subst hp hq hr
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) o with rfl | rfl <;>
  · norm_num at hcc
    norm_cast at hcc
    rw [hcc]; decide

/-- At a left turn made of a south step followed by an east step, the corner weight of the interior
  is `1` if the cell to the left of the walk is inside and `-1` otherwise. -/
theorem cornerWeight_leftTurn_E (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) (hn : 3 ≤ n) (i : Fin n)
    (hei : d i = 3) (he : d (i + 1) = 0) :
    cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1)))
      = if rayParity d (leftCell (d (i + 1)) (pos d (i + 1))).1
              (leftCell (d (i + 1)) (pos d (i + 1))).2 = 1 then (1 : ℤ) else -1 := by
  set vx := (pos d (i + 1)).1 with hvx
  set vy := (pos d (i + 1)).2 with hvy
  have hposi : pos d i = (vx, vy + 1) := by
    have hs := pos_succ d hclosed i
    rw [hei] at hs
    rw [hvx, hvy, hs]; ext <;> simp [stepOf]
  have hposi2 : pos d (i + 1 + 1) = (vx + 1, vy) := by
    have := pos_succ d hclosed (i + 1)
    rw [he] at this
    rw [Prod.ext_iff]; constructor <;> simp only [this, hvx, hvy, stepOf, Prod.fst_add,
      Prod.snd_add]; omega
  have hedgei_str : i ∈ straddleSet d (vx - 1) vy := by
    simp only [straddleSet, mem_filter, mem_univ, true_and]
    refine ⟨Or.inr hei, ?_, ?_, ?_⟩
    · rw [hposi]; simp
    · rw [hposi, show (pos d (i + 1)).2 = vy from hvy.symm]; simp
    · rw [hposi, show (pos d (i + 1)).2 = vy from hvy.symm]; simp
  have hNE : rayParity d (vx - 1) vy = rayParity d vx vy + 1 := by
    have h := rayParity_hflip d hclosed (vx - 1) vy
      (straddleSet_card_odd_of_mem d hclosed hsimple hn (vx - 1) vy i hedgei_str)
    rwa [show vx - 1 + 1 = vx from by ring] at h
  have hedgei1_mid : i + 1 ∈ midSet d vx vy := by
    simp only [midSet, mem_filter, mem_univ, true_and]
    refine ⟨Or.inl he, ?_, ?_⟩
    · rw [hposi2, show (pos d (i + 1)).1 = vx from hvx.symm]; omega
    · rw [show (pos d (i + 1)).2 = vy from hvy.symm]
  have hSE : rayParity d vx (vy - 1) = rayParity d vx vy + 1 := by
    have h := rayParity_vflip d vx (vy - 1)
      (by rw [show vy - 1 + 1 = vy from by ring]
          exact midSet_card_odd_of_mem d hclosed hsimple hn vx vy (i + 1) hedgei1_mid)
    rwa [show vy - 1 + 1 = vy from by ring] at h
  have hSW : rayParity d (vx - 1) (vy - 1) = rayParity d (vx - 1) vy := by
    have hstr : ∀ k : Fin n, isHorizEdge (d k) →
        min ((pos d k).1) ((pos d (k + 1)).1) = vx - 1 → (pos d k).2 ≠ (vy - 1) + 1 := by
      intro k hhk hmk hyk
      rw [show (vy - 1) + 1 = vy from by ring] at hyk
      have hyc := horiz_y_const d hclosed k hhk
      rcases horiz_x_step d hclosed k hhk with hx | hx
      · have hk1 : pos d (k + 1) = pos d (i + 1) := by
          rw [Prod.ext_iff]; refine ⟨?_, ?_⟩
          · rw [show (pos d (i + 1)).1 = vx from hvx.symm]; omega
          · rw [show (pos d (i + 1)).2 = vy from hvy.symm]; rw [hyc]; exact hyk
        have hki : k = i := add_right_cancel (hsimple hk1)
        rw [hki, hei] at hhk; exact absurd hhk (by decide)
      · have hk0 : pos d k = pos d (i + 1) := by
          rw [Prod.ext_iff]; refine ⟨?_, ?_⟩
          · rw [show (pos d (i + 1)).1 = vx from hvx.symm]; omega
          · rw [show (pos d (i + 1)).2 = vy from hvy.symm]; exact hyk
        have hki : k = i + 1 := hsimple hk0
        have hx2 : (pos d (i + 1 + 1)).1 = vx + 1 := by rw [hposi2]
        rw [hki] at hmk
        rw [hx2, show (pos d (i + 1)).1 = vx from hvx.symm] at hmk
        omega
    have h := rayParity_vstep d (vx - 1) (vy - 1) hstr
    rwa [show vy - 1 + 1 = vy from by ring] at h
  have hpe : pos d (i + 1) = (vx, vy) := Prod.ext hvx.symm hvy.symm
  have hNW : leftCell (d (i + 1)) (pos d (i + 1)) = (vx, vy) := by
    rw [he]; simp only [leftCell]; exact hpe
  have hcc : (cornerCount (interiorCells d hclosed) (pos d (i + 1)) : ℤ)
      = (if rayParity d vx vy = 1 then (1 : ℤ) else 0)
        + (if rayParity d (vx - 1) vy = 1 then 1 else 0)
        + (if rayParity d vx (vy - 1) = 1 then 1 else 0)
        + (if rayParity d (vx - 1) (vy - 1) = 1 then 1 else 0) := by
    rw [hpe]; exact cornerCount_interior_eq d hclosed vx vy
  rw [hNW]
  change cornerWeight (cornerCount (interiorCells d hclosed) (pos d (i + 1)))
      = if rayParity d vx vy = 1 then (1 : ℤ) else -1
  exact cornerWeight_of_odd_one_out (rayParity d vx vy) (rayParity d (vx - 1) vy)
    (rayParity d vx (vy - 1)) (rayParity d (vx - 1) (vy - 1)) hNE hSE (hSW.trans hNE) hcc

end StatMech.Onsager.LeftCornerE
