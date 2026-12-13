/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.CrosscapSigns.Middle
import Mathlib.Tactic

/-!
# Mixed and trivial sign characters
-/

public noncomputable section
namespace CellularHomology.CrosscapSigns
variable {g : ℕ} (e : Fin g → Bool)
local notation "K" => complex e

abbrev preserved (i : Fin g) : ℤ := if e i then 0 else 1

lemma upper_mask (t : ℤ) (i : Fin g) : upper e t i = 2 * t * preserved e i := by
  rw [upper_apply]; cases h : e i <;> simp [preserved, h]

private def allCycles (h : ∀ i, e i = false) : Cycles e ≃+ (Fin g → ℤ) where
  toFun x := x.val
  invFun x := ⟨x, (cycle_total e x).mpr (by simp [negTotal, h])⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def trivialMiddle (b : Fin g) (h : ∀ i, e i = false) :
    (K).homology 1 ≃+ ({i // i ≠ b} → ℤ) × ZMod 2 :=
  middleChart e (allCycles e h) (fun _ => 1) b rfl fun t i => by
    change upper e t i = 2 * t * 1; simp [upper_apply, h]

lemma trivial_read (b : Fin g) (h : ∀ i, e i = false) (x : Cycles e) :
    trivialMiddle e b h (middleClass e x) =
      (fun i : {i // i ≠ b} => x.val i.val - x.val b, (x.val b : ZMod 2)) := by
  unfold trivialMiddle; rw [chart_read]; apply Prod.ext
  · exact funext fun _ => by change _ - _ * (1 : ℤ) = _; rw [mul_one]; rfl
  · rfl

abbrev other (a b : Fin g) (ha : e a = true) (hb : e b = false) : {i // i ≠ a} :=
  ⟨b, fun h => by subst b; simp [ha] at hb⟩

/-- **Mixed sign characters give a parity class and two fewer free edge coordinates.**
Choose a reversing crosscap $a$ and a preserving crosscap $b$. The first cellular homology
is freely generated in $g-2$ coordinates together with one copy of $\mathbb Z/2$. Its value
on a cycle $x$ is $x_b\bmod2$ together with $x_i$ for the other reversing edges and
$x_i-x_b$ for the other preserving edges, omitting $a,b$.

Source: Derived here for the polygon model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 2, printed p. 336, for the orientation-system groups. -/
def mixedMiddle (a b : Fin g) (ha : e a = true) (hb : e b = false) :
    (K).homology 1 ≃+ ({i // i ≠ other e a b ha hb} → ℤ) × ZMod 2 :=
  middleChart e (cycleCoordinates e a ha) (fun i => preserved e i.val) (other e a b ha hb)
    (by change preserved e b = 1; simp [preserved, hb]) (fun t i => by
      rw [cycleCoordinates_apply]; exact upper_mask e t i)

lemma mixed_read (a b : Fin g) (ha : e a = true) (hb : e b = false) (x : Cycles e) :
    mixedMiddle e a b ha hb (middleClass e x) =
      (fun i => x.val i.val.val - x.val b * preserved e i.val.val, (x.val b : ZMod 2)) := by
  unfold mixedMiddle; rw [chart_read, cycleCoordinates_apply]; rfl

lemma preservingSum_closed : (preserved e) ∈ Cycles e := by
  rw [cycle_total]; apply Finset.sum_eq_zero; intro i _; cases h : e i <;> simp [preserved, h]

lemma mixed_torsion (a b : Fin g) (ha : e a = true) (hb : e b = false) :
    mixedMiddle e a b ha hb (middleClass e ⟨preserved e, preservingSum_closed e⟩) = (0, 1) := by
  rw [mixed_read]; apply Prod.ext
  · funext i; change preserved e _ - preserved e b * preserved e _ = 0
    simp [preserved, hb]
  · change (preserved e b : ZMod 2) = 1; simp [preserved, hb]

end CellularHomology.CrosscapSigns
