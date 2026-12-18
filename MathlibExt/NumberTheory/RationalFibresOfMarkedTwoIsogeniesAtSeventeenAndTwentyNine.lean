/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SchoofTwoIsogeny
open Finset
public def p (i : Bool) := if i then 29 else 17
public instance primeFact (i : Bool) : Fact (p i).Prime := ⟨by cases i <;> decide⟩
public abbrev K (i : Bool) := ZMod (p i)
public abbrev V (i : Bool) := Option (K i × K i)
public def d (i : Bool) (a b : K i) := a ^ 2 - 4 * b
public def good (i : Bool) (a b : K i) : Bool := decide (b ≠ 0 ∧ d i a b ≠ 0)
public def rhs (i : Bool) (a b x : K i) := x * (x ^ 2 + a * x + b)
public def onE (i : Bool) (a b : K i) : V i → Bool
  | none => true
  | some (x, y) => decide (y ^ 2 = rhs i a b x)
public def phi (i : Bool) (b : K i) : V i → V i
  | none => none
  | some (x, y) => if x = 0 then none else some (y ^ 2 / x ^ 2, y * (b - x ^ 2) / x ^ 2)
public def points (i : Bool) (a b : K i) := univ.filter (onE i a b ·)
public def fiber (i : Bool) (a b : K i) (q : V i) :=
  (points i a b).filter (fun z => phi i b z = q)
private def rt17 : Array ℕ :=
  #[0,16,11,0,15,0,0,0,12,14,0,0,0,9,0,10,13]
private def rt29 : Array ℕ :=
  #[0,28,0,0,27,18,21,23,0,26,0,0,0,19,0,0,25,0,0,0,22,0,15,20,16,24,0,0,17]
private def rt (i : Bool) (v : K i) : K i := ((if i then rt29 else rt17).getD v.val 0 : ℕ)
public def square (i : Bool) (v : K i) : Bool := decide (rt i v ^ 2 = v)
private def yvals (i : Bool) (w : K i) : Finset (K i) :=
  if square i w then {rt i w, -rt i w} else ∅
private lemma ymem (i : Bool) (w y : K i) : y ∈ yvals i w ↔ y ^ 2 = w :=
  (by decide +kernel : ∀ (i : Bool) (w y : K i), y ∈ yvals i w ↔ y ^ 2 = w) i w y
public def occurs (i : Bool) (a b : K i) : V i → Bool
  | none => true
  | some (x, _) => square i (if x = 0 then d i a b else x)
private def liftPt (i : Bool) (a X Y r : K i) : V i :=
  let x := (X - a - Y / r) / 2
  some (x, r * x)
private def lifts (i : Bool) (a b : K i) : V i → Finset (V i)
  | none => {none, some (0, 0)}
  | some (X, Y) => if X = 0 then
      if square i (d i a b) then
        {some ((-a + rt i (d i a b)) / 2, 0), some ((-a - rt i (d i a b)) / 2, 0)} else ∅
    else if square i X then {liftPt i a X Y (rt i X), liftPt i a X Y (-rt i X)} else ∅
private def num (i : Bool) (a b : K i) := 1 + ∑ x : K i, (yvals i (rhs i a b x)).card
private def sizes17 : Array ℕ :=
  #[18,16,20,26,16,26,10,10,20,20,10,10,26,16,26,20,16,17,16,20,14,20,12,18,18,12,20,14,
    20,16,17,24,24,24,17,17,20,12,16,24,14,18,20,24,20,18,14,24,16,12,20,19,16,16,18,24,
    22,20,12,12,20,22,24,18,16,16,19,12,17,24,24,24,17,16,20,14,20,12,18,18,12,20,14,20,
    16,19,12,19,16,16,18,24,22,20,12,12,20,22,24,18,16,16,19,16,20,22,16,16,22,20,16,19,
    24,12,18,12,18,12,24,19,24,12,18,12,18,12,24,19,16,20,22,16,16,22,20,16,17,20,12,16,
    24,14,18,20,24,20,18,14,24,16,12,20,17,17,20,12,16,24,14,18,20,24,20,18,14,24,16,12,
    20,17,19,24,12,18,12,18,12,24,19,16,20,22,16,16,22,20,16,19,16,20,22,16,16,22,20,16,
    19,24,12,18,12,18,12,24,19,12,19,16,16,18,24,22,20,12,12,20,22,24,18,16,16,17,24,24,
    24,17,16,20,14,20,12,18,18,12,20,14,20,16,19,16,16,18,24,22,20,12,12,20,22,24,18,16,
    16,19,12,17,17,20,12,16,24,14,18,20,24,20,18,14,24,16,12,20,17,16,20,14,20,12,18,18,
    12,20,14,20,16,17,24,24,24]
private def sizes29 : Array ℕ :=
  #[30,20,26,26,40,40,40,20,34,40,34,26,34,40,26,34,20,26,34,26,20,26,40,20,20,20,34,34,
    40,29,24,28,38,36,36,28,24,34,32,30,30,30,28,26,36,32,24,24,22,32,36,31,36,32,40,20,
    28,24,31,29,24,26,36,24,28,28,32,28,36,30,22,20,36,30,24,40,38,30,24,32,28,32,32,36,
    24,34,36,31,32,40,30,24,36,28,24,36,36,34,32,30,28,26,24,24,36,32,24,36,30,20,28,29,
    32,38,22,28,29,32,30,28,31,28,36,32,36,28,20,24,34,24,22,30,24,36,30,38,36,26,36,40,
    32,24,28,24,32,29,24,26,36,24,28,28,32,28,36,30,22,20,36,30,24,40,38,30,24,32,28,32,
    32,36,24,34,36,31,29,40,36,24,28,32,36,24,20,31,24,26,30,28,28,28,36,22,36,30,24,38,
    24,32,32,32,30,34,36,29,32,38,22,28,31,32,40,30,24,36,28,24,36,36,34,32,30,28,26,24,
    24,36,32,24,36,30,20,28,31,24,30,24,28,20,36,32,30,28,24,40,32,36,30,36,29,32,22,26,
    32,36,24,36,24,28,34,38,28,29,32,22,26,32,36,24,36,24,28,34,38,28,31,24,30,24,28,20,
    36,32,30,28,24,40,32,36,30,36,31,28,36,32,36,28,20,24,34,24,22,30,24,36,30,38,36,26,
    36,40,32,24,28,24,32,29,32,30,28,31,32,30,36,28,36,36,32,38,20,32,26,34,28,40,22,28,
    24,24,32,24,30,28,29,36,24,30,36,24,31,36,32,40,20,28,24,29,24,28,38,36,36,28,24,34,
    32,30,30,30,28,26,36,32,24,24,22,32,36,29,36,24,30,36,24,31,32,30,36,28,36,36,32,38,
    20,32,26,34,28,40,22,28,24,24,32,24,30,28,31,24,26,30,28,28,28,36,22,36,30,24,38,24,
    32,32,32,30,34,36,29,40,36,24,28,32,36,24,20,31,24,26,30,28,28,28,36,22,36,30,24,38,
    24,32,32,32,30,34,36,29,40,36,24,28,32,36,24,20,29,36,24,30,36,24,31,32,30,36,28,36,
    36,32,38,20,32,26,34,28,40,22,28,24,24,32,24,30,28,31,36,32,40,20,28,24,29,24,28,38,
    36,36,28,24,34,32,30,30,30,28,26,36,32,24,24,22,32,36,31,32,30,36,28,36,36,32,38,20,
    32,26,34,28,40,22,28,24,24,32,24,30,28,29,36,24,30,36,24,31,28,36,32,36,28,20,24,34,
    24,22,30,24,36,30,38,36,26,36,40,32,24,28,24,32,29,32,30,28,29,32,22,26,32,36,24,36,
    24,28,34,38,28,31,24,30,24,28,20,36,32,30,28,24,40,32,36,30,36,31,24,30,24,28,20,36,
    32,30,28,24,40,32,36,30,36,29,32,22,26,32,36,24,36,24,28,34,38,28,29,32,38,22,28,31,
    32,40,30,24,36,28,24,36,36,34,32,30,28,26,24,24,36,32,24,36,30,20,28,29,40,36,24,28,
    32,36,24,20,31,24,26,30,28,28,28,36,22,36,30,24,38,24,32,32,32,30,34,36,29,24,26,36,
    24,28,28,32,28,36,30,22,20,36,30,24,40,38,30,24,32,28,32,32,36,24,34,36,31,29,32,30,
    28,31,28,36,32,36,28,20,24,34,24,22,30,24,36,30,38,36,26,36,40,32,24,28,24,32,31,32,
    40,30,24,36,28,24,36,36,34,32,30,28,26,24,24,36,32,24,36,30,20,28,29,32,38,22,28,31,
    29,24,26,36,24,28,28,32,28,36,30,22,20,36,30,24,40,38,30,24,32,28,32,32,36,24,34,36,
    29,24,28,38,36,36,28,24,34,32,30,30,30,28,26,36,32,24,24,22,32,36,31,36,32,40,20,28,24]
private def table (i : Bool) (a b : K i) :=
  (if i then sizes29 else sizes17).getD (a.val * p i + b.val) 0
private lemma tableEq : ∀ (i : Bool) (a b : K i), num i a b = table i a b := by decide +kernel
private def sourceLaw (i : Bool) (a b : K i) : Prop := ∀ x : K i,
  ∀ y ∈ yvals i (rhs i a b x), let z : V i := some (x, y)
                               let q := phi i b z
                               onE i (-2*a) (d i a b) q ∧ z ∈ lifts i a b q
private def targetLaw (i : Bool) (a b : K i) : Prop := ∀ x : K i,
  ∀ y ∈ yvals i (rhs i (-2*a) (d i a b) x), let q : V i := some (x, y)
      (lifts i a b q).card = (if occurs i a b q then 2 else 0) ∧
      ∀ z ∈ lifts i a b q, onE i a b z ∧ phi i b z = q
private lemma square_iff (i : Bool) (x : K i) : square i x ↔ ∃ r : K i, r ^ 2 = x :=
  (by decide +kernel : ∀ (i : Bool) (x : K i), square i x = true ↔ ∃ r : K i, r ^ 2 = x) i x
private lemma zero_rhs (i : Bool) (a b x : K i) (hx : x ≠ 0) (h : rhs i a b x = 0) :
    x ^ 2 + a*x + b = 0 := (mul_eq_zero.mp h).resolve_left hx
private lemma two (i : Bool) : (2 : K i) ≠ 0 := by cases i <;> decide +kernel
private lemma fromSource (i : Bool) (a b : K i) : sourceLaw i a b := by
  intro x y hy; have E := (ymem ..).mp hy
  by_cases hx : x = 0
  · subst x; simp [rhs] at E; subst y; simp [onE, phi, lifts]
  by_cases hy0 : y = 0
  · subst y; have R := zero_rhs i a b x hx (by simpa using E.symm)
    have D : (2*x+a)^2 = d i a b := by unfold d; linear_combination 4*R
    have sqD := (square_iff ..).mpr ⟨_,D⟩
    have rD := of_decide_eq_true sqD
    have signs := sq_eq_sq_iff_eq_or_eq_neg.mp (D.trans rD.symm)
    simp only [phi, hx, ite_false, zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul,
      lifts, sqD, ite_true, onE, rhs, mul_zero, true_and, mem_insert, mem_singleton,
      Option.some.injEq, Prod.mk.injEq, and_true, decide_true]
    rcases signs with sp | sm
    · left; apply (eq_div_iff (two i)).mpr; linear_combination sp
    · right; apply (eq_div_iff (two i)).mpr; linear_combination sm
  · let X := y ^ 2 / x ^ 2; let Y := y * (b - x ^ 2) / x ^ 2; let r := y/x
    have xnz : X ≠ 0 := div_ne_zero (pow_ne_zero _ hy0) (pow_ne_zero _ hx)
    have r2 : r ^ 2 = X := div_pow ..
    have sqX := (square_iff ..).mpr ⟨r,r2⟩; have rr := of_decide_eq_true sqX
    have signs := sq_eq_sq_iff_eq_or_eq_neg.mp (r2.trans rr.symm)
    have Es : y^2 = x*(x^2+a*x+b) := E
    have back : (X - a - Y/r)/2 = x := by
      dsimp [X,Y,r]; field_simp [hx,hy0,two i]; linear_combination Es
    have image : Y^2 = rhs i (-2*a) (d i a b) X := by
      dsimp [Y,X,rhs,d]; field_simp [hx]
      linear_combination -(x*(x^2+a*x+b)+y^2-2*a*x^2)*Es
    have lift : liftPt i a X Y r = some (x,y) := by
      dsimp [liftPt]; rw [back]; simp [r,hx]
    change onE i (-2*a) (d i a b) (phi i b (some (x,y))) ∧ _
    simp only [phi, hx, ite_false]; change decide (Y^2 = rhs i (-2*a) (d i a b) X) = true ∧ _
    refine ⟨decide_eq_true image, ?_⟩; change some (x,y) ∈ lifts i a b (some (X,Y))
    simp only [lifts, xnz, ite_false, sqX, ite_true, mem_insert, mem_singleton]
    rcases signs with h | h
    · left; rw [← h, lift]
    · right; rw [← h, lift]
private lemma inverseRoot (i : Bool) (a b X Y r : K i) (b0 : b ≠ 0) (xn : X ≠ 0)
    (r2 : r ^ 2 = X) (E : Y ^ 2 = rhs i (-2 * a) (d i a b) X) :
    let z := (X-a-Y/r)/2
    z ≠ 0 ∧ (r*z)^2 = rhs i a b z ∧ phi i b (some (z,r*z)) = some (X,Y) := by
  let z := (X-a-Y/r)/2; change z ≠ 0 ∧ _
  have rn : r ≠ 0 := by intro h; subst r; simp_all
  have e : r^2 * ((X-a)^2-4*b) = Y^2 := by rw [r2,E]; dsimp [rhs,d]; ring
  have quad : z^2+(a-X)*z+b = 0 := by
    dsimp [z]; field_simp [rn,two i]; linear_combination -e
  have zn : z ≠ 0 := by intro h; rw [h] at quad; simp [b0] at quad
  have rr : (r*z)^2 / z^2 = X := by rw [mul_pow]; field_simp [zn]; rw [r2]
  have yy : r*z*(b-z^2)/z^2 = Y := by
    have zlin : 2*z = X-a-Y/r := by dsimp [z]; field_simp [two i]
    apply (div_eq_iff (pow_ne_zero _ zn)).mpr
    have ze : r*(X-a-2*z) = Y := by rw [zlin]; field_simp [rn]; ring
    linear_combination r*z*quad + z^2*ze
  refine ⟨zn,?_,?_⟩
  · dsimp [rhs]; rw [mul_pow,r2]; linear_combination -z*quad
  · change phi i b (some (z,r*z)) = _
    simp only [phi, zn, ite_false, rr, yy]
private lemma toTarget (i : Bool) (a b : K i) (g : good i a b) : targetLaw i a b := by
  intro X Y hy; have E := (ymem ..).mp hy; have gd := of_decide_eq_true g
  by_cases x0 : X = 0
  · subst X; have yn : Y = 0 := by simpa [rhs] using E
    subst Y
    by_cases sd : square i (d i a b)
    · have r := of_decide_eq_true sd
      have nz : rt i (d i a b) ≠ 0 := by
        intro h; rw [h] at r; exact gd.2 (r.symm.trans (zero_pow (by decide : 2 ≠ 0)))
      have test (t : K i) (ht : t^2 = d i a b) :
          onE i a b (some ((-a+t)/2,0)) ∧ phi i b (some ((-a+t)/2,0)) = some (0,0) := by
        have q : ((-a+t)/2)^2+a*((-a+t)/2)+b = 0 := by
          field_simp [two i]; dsimp [d] at ht; linear_combination ht
        have zn : (-a+t)/2 ≠ 0 := by intro h; rw [h] at q; simp [gd.1] at q
        simp [onE, rhs, phi, zn, q]
      have dis : (-a+rt i (d i a b))/2 ≠ (-a-rt i (d i a b))/2 := by
        intro h; field_simp [two i] at h; apply nz; exact (mul_eq_zero.mp
          (show 2 * rt i (d i a b) = 0 by linear_combination h)).resolve_left (two i)
      have v := test _ r; have w := test (-rt i (d i a b)) (by simpa using r)
      simp only [lifts, occurs, ite_true, sd]
      constructor
      · apply card_pair; simpa only [ne_eq, Option.some.injEq, Prod.mk.injEq, and_true] using dis
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact v
        · simpa only [sub_eq_add_neg] using w
    · simp [lifts, occurs, sd]
  · by_cases sx : square i X
    · have r := of_decide_eq_true sx
      have v := inverseRoot i a b X Y _ gd.1 x0 r E
      have w := inverseRoot i a b X Y (-rt i X) gd.1 x0 (by simpa using r) E
      have nz : rt i X ≠ 0 := by
        intro h; rw [h] at r; exact x0 (r.symm.trans (zero_pow (by decide : 2 ≠ 0)))
      have dis : liftPt i a X Y (rt i X) ≠ liftPt i a X Y (-rt i X) := by
        intro h; simp only [liftPt, Option.some.injEq, Prod.mk.injEq] at h
        rw [←h.1] at h; have z := (mul_right_cancel₀ v.1 h.2)
        exact (mul_eq_zero.mp (show 2*(rt i X) = 0 by linear_combination z)).elim (two i) nz
      simp only [lifts, occurs, x0, ite_false, sx, ite_true]
      refine ⟨card_pair dis, ?_⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨decide_eq_true v.2.1, v.2.2⟩
      · exact ⟨decide_eq_true w.2.1, w.2.2⟩
    · simp [lifts, occurs, x0, sx]
private lemma same17 : ∀ a b : K false, good false a b →
    table false a b = table false (-2*a) (d false a b) := by decide +kernel
private lemma same29 : ∀ a b : K true, good true a b →
    table true a b = table true (-2*a) (d true a b) := by decide +kernel
private lemma both (i : Bool) (a b : K i) (h : good i a b) :
    sourceLaw i a b ∧ targetLaw i a b ∧ num i a b = num i (-2*a) (d i a b) := by
  refine ⟨fromSource i a b, toTarget i a b h, ?_⟩; simp_rw [tableEq]
  cases i
  · exact same17 a b h
  · exact same29 a b h
private lemma count (i : Bool) (a b : K i) : (points i a b).card = num i a b := by
  have e (x : K i) : (univ.filter (fun y : K i => y ^ 2 = rhs i a b x)) =
      yvals i (rhs i a b x) := by ext y; simp [ymem]
  unfold points; rw [card_filter]; simp only [Fintype.sum_option, onE, ite_true,
    decide_eq_true_eq, Fintype.sum_prod_type]; unfold num; simp_rw [← e, card_filter]
private lemma forward (i : Bool) (a b : K i) (h : good i a b) (z : V i) (hz : onE i a b z) :
    onE i (-2*a) (d i a b) (phi i b z) ∧ z ∈ lifts i a b (phi i b z) := by
  cases z with
  | none => simp [phi, onE, lifts]
  | some v =>
    rcases v with ⟨x, y⟩
    exact (both i a b h).1 x y ((ymem ..).mpr (of_decide_eq_true hz))
private lemma fibers (i : Bool) (a b : K i) (h : good i a b) (q : V i)
    (hq : onE i (-2 * a) (d i a b) q) :
    (fiber i a b q).card = if occurs i a b q then 2 else 0 := by
  have l : (lifts i a b q).card = (if occurs i a b q then 2 else 0) ∧
      ∀ z ∈ lifts i a b q, onE i a b z ∧ phi i b z = q := by
    cases q with
    | none => simp [lifts, occurs, onE, phi, rhs]
    | some v => rcases v with ⟨x, y⟩; exact (both i a b h).2.1 x y
                  ((ymem ..).mpr (of_decide_eq_true hq))
  rw [← l.1]; congr 1; ext z
  simp only [fiber, points, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hz, eq⟩ => eq ▸ (forward i a b h z hz).2, l.2 z⟩
public def freq (i : Bool) (k : ℕ) := ((univ : Finset (K i × K i)).filter
  (fun v => good i v.1 v.2 ∧ (points i v.1 v.2).card = k)).card
public def signs (i s t : Bool) := ((univ : Finset (K i × K i)).filter
  (fun v => good i v.1 v.2 ∧ square i v.2 = s ∧ square i (d i v.1 v.2) = t)).card
private def hist17 : Array ℕ :=
  #[0,0,0,0,0,0,0,0,0,0,4,0,40,0,16,0,52,0,32,0,52,0,16,0,40,0,4,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0]
private def hist29 : Array ℕ :=
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,0,28,0,140,0,35,0,112,0,84,0,112,0,35,0,
    140,0,28,0,35,0]
public def hist (i : Bool) (k : ℕ) :=
  if k < 42 then (if i then hist29 else hist17).getD k 0 else 0
private def classes17 : Array ℕ :=
  #[99,16,20,26,16,26,10,10,20,20,10,10,26,16,26,20,16,99,16,20,14,20,12,18,18,12,20,14,
    20,16,99,24,24,24,99,99,20,12,16,24,14,18,20,24,20,18,14,24,16,12,20,99,16,16,18,24,
    22,20,12,12,20,22,24,18,16,16,99,12,99,24,24,24,99,16,20,14,20,12,18,18,12,20,14,20,
    16,99,12,99,16,16,18,24,22,20,12,12,20,22,24,18,16,16,99,16,20,22,16,16,22,20,16,99,
    24,12,18,12,18,12,24,99,24,12,18,12,18,12,24,99,16,20,22,16,16,22,20,16,99,20,12,16,
    24,14,18,20,24,20,18,14,24,16,12,20,99,99,20,12,16,24,14,18,20,24,20,18,14,24,16,12,
    20,99,99,24,12,18,12,18,12,24,99,16,20,22,16,16,22,20,16,99,16,20,22,16,16,22,20,16,
    99,24,12,18,12,18,12,24,99,12,99,16,16,18,24,22,20,12,12,20,22,24,18,16,16,99,24,24,
    24,99,16,20,14,20,12,18,18,12,20,14,20,16,99,16,16,18,24,22,20,12,12,20,22,24,18,16,
    16,99,12,99,99,20,12,16,24,14,18,20,24,20,18,14,24,16,12,20,99,16,20,14,20,12,18,18,
    12,20,14,20,16,99,24,24,24]
private def classes29 : Array ℕ :=
  #[99,20,26,26,40,40,40,20,34,40,34,26,34,40,26,34,20,26,34,26,20,26,40,20,20,20,34,34,
    40,99,24,28,38,36,36,28,24,34,32,30,30,30,28,26,36,32,24,24,22,32,36,99,36,32,40,20,
    28,24,99,99,24,26,36,24,28,28,32,28,36,30,22,20,36,30,24,40,38,30,24,32,28,32,32,36,
    24,34,36,99,32,40,30,24,36,28,24,36,36,34,32,30,28,26,24,24,36,32,24,36,30,20,28,99,
    32,38,22,28,99,32,30,28,99,28,36,32,36,28,20,24,34,24,22,30,24,36,30,38,36,26,36,40,
    32,24,28,24,32,99,24,26,36,24,28,28,32,28,36,30,22,20,36,30,24,40,38,30,24,32,28,32,
    32,36,24,34,36,99,99,40,36,24,28,32,36,24,20,99,24,26,30,28,28,28,36,22,36,30,24,38,
    24,32,32,32,30,34,36,99,32,38,22,28,99,32,40,30,24,36,28,24,36,36,34,32,30,28,26,24,
    24,36,32,24,36,30,20,28,99,24,30,24,28,20,36,32,30,28,24,40,32,36,30,36,99,32,22,26,
    32,36,24,36,24,28,34,38,28,99,32,22,26,32,36,24,36,24,28,34,38,28,99,24,30,24,28,20,
    36,32,30,28,24,40,32,36,30,36,99,28,36,32,36,28,20,24,34,24,22,30,24,36,30,38,36,26,
    36,40,32,24,28,24,32,99,32,30,28,99,32,30,36,28,36,36,32,38,20,32,26,34,28,40,22,28,
    24,24,32,24,30,28,99,36,24,30,36,24,99,36,32,40,20,28,24,99,24,28,38,36,36,28,24,34,
    32,30,30,30,28,26,36,32,24,24,22,32,36,99,36,24,30,36,24,99,32,30,36,28,36,36,32,38,
    20,32,26,34,28,40,22,28,24,24,32,24,30,28,99,24,26,30,28,28,28,36,22,36,30,24,38,24,
    32,32,32,30,34,36,99,40,36,24,28,32,36,24,20,99,24,26,30,28,28,28,36,22,36,30,24,38,
    24,32,32,32,30,34,36,99,40,36,24,28,32,36,24,20,99,36,24,30,36,24,99,32,30,36,28,36,
    36,32,38,20,32,26,34,28,40,22,28,24,24,32,24,30,28,99,36,32,40,20,28,24,99,24,28,38,
    36,36,28,24,34,32,30,30,30,28,26,36,32,24,24,22,32,36,99,32,30,36,28,36,36,32,38,20,
    32,26,34,28,40,22,28,24,24,32,24,30,28,99,36,24,30,36,24,99,28,36,32,36,28,20,24,34,
    24,22,30,24,36,30,38,36,26,36,40,32,24,28,24,32,99,32,30,28,99,32,22,26,32,36,24,36,
    24,28,34,38,28,99,24,30,24,28,20,36,32,30,28,24,40,32,36,30,36,99,24,30,24,28,20,36,
    32,30,28,24,40,32,36,30,36,99,32,22,26,32,36,24,36,24,28,34,38,28,99,32,38,22,28,99,
    32,40,30,24,36,28,24,36,36,34,32,30,28,26,24,24,36,32,24,36,30,20,28,99,40,36,24,28,
    32,36,24,20,99,24,26,30,28,28,28,36,22,36,30,24,38,24,32,32,32,30,34,36,99,24,26,36,
    24,28,28,32,28,36,30,22,20,36,30,24,40,38,30,24,32,28,32,32,36,24,34,36,99,99,32,30,
    28,99,28,36,32,36,28,20,24,34,24,22,30,24,36,30,38,36,26,36,40,32,24,28,24,32,99,32,
    40,30,24,36,28,24,36,36,34,32,30,28,26,24,24,36,32,24,36,30,20,28,99,32,38,22,28,99,
    99,24,26,36,24,28,28,32,28,36,30,22,20,36,30,24,40,38,30,24,32,28,32,32,36,24,34,36,
    99,24,28,38,36,36,28,24,34,32,30,30,30,28,26,36,32,24,24,22,32,36,99,36,32,40,20,28,24]
private def cat (i : Bool) (a b : K i) :=
  (if i then classes29 else classes17).getD (a.val * p i + b.val) 99
private lemma describe : ∀ (i : Bool) (a b : K i),
    cat i a b = (if good i a b then table i a b else 99) ∧ (good i a b → table i a b < 42) :=
  by decide +kernel
private def fastFreq (i : Bool) (k : ℕ) := ((univ : Finset (K i × K i)).filter
  (fun v => cat i v.1 v.2 = k)).card
private lemma f17at0 : ∀ k : Fin 7,
    fastFreq false (0+k.val) = hist false (0+k.val) := by decide +kernel
private lemma f17at7 : ∀ k : Fin 7,
    fastFreq false (7+k.val) = hist false (7+k.val) := by decide +kernel
private lemma f17at14 : ∀ k : Fin 7,
    fastFreq false (14+k.val) = hist false (14+k.val) := by decide +kernel
private lemma f17at21 : ∀ k : Fin 7,
    fastFreq false (21+k.val) = hist false (21+k.val) := by decide +kernel
private lemma f17at28 : ∀ k : Fin 7,
    fastFreq false (28+k.val) = hist false (28+k.val) := by decide +kernel
private lemma f17at35 : ∀ k : Fin 7,
    fastFreq false (35+k.val) = hist false (35+k.val) := by decide +kernel
private lemma f17 (k : ℕ) (hk : k < 42) : fastFreq false k = hist false k := by
  by_cases h0 : k < 7
  · let v : Fin 7 := ⟨k - 0, by omega⟩
    have e : 0 + v.val = k := by dsimp [v]; omega
    exact e ▸ f17at0 v
  by_cases h7 : k < 14
  · let v : Fin 7 := ⟨k - 7, by omega⟩
    have e : 7 + v.val = k := by dsimp [v]; omega
    exact e ▸ f17at7 v
  by_cases h14 : k < 21
  · let v : Fin 7 := ⟨k - 14, by omega⟩
    have e : 14 + v.val = k := by dsimp [v]; omega
    exact e ▸ f17at14 v
  by_cases h21 : k < 28
  · let v : Fin 7 := ⟨k - 21, by omega⟩
    have e : 21 + v.val = k := by dsimp [v]; omega
    exact e ▸ f17at21 v
  by_cases h28 : k < 35
  · let v : Fin 7 := ⟨k - 28, by omega⟩
    have e : 28 + v.val = k := by dsimp [v]; omega
    exact e ▸ f17at28 v
  let v : Fin 7 := ⟨k - 35, by omega⟩
  have e : 35 + v.val = k := by dsimp [v]; omega
  exact e ▸ f17at35 v
private lemma f29at0 : ∀ k : Fin 7,
    fastFreq true (0+k.val) = hist true (0+k.val) := by decide +kernel
private lemma f29at7 : ∀ k : Fin 7,
    fastFreq true (7+k.val) = hist true (7+k.val) := by decide +kernel
private lemma f29at14 : ∀ k : Fin 7,
    fastFreq true (14+k.val) = hist true (14+k.val) := by decide +kernel
private lemma f29at21 : ∀ k : Fin 7,
    fastFreq true (21+k.val) = hist true (21+k.val) := by decide +kernel
private lemma f29at28 : ∀ k : Fin 7,
    fastFreq true (28+k.val) = hist true (28+k.val) := by decide +kernel
private lemma f29at35 : ∀ k : Fin 7,
    fastFreq true (35+k.val) = hist true (35+k.val) := by decide +kernel
private lemma f29 (k : ℕ) (hk : k < 42) : fastFreq true k = hist true k := by
  by_cases h0 : k < 7
  · let v : Fin 7 := ⟨k - 0, by omega⟩
    have e : 0 + v.val = k := by dsimp [v]; omega
    exact e ▸ f29at0 v
  by_cases h7 : k < 14
  · let v : Fin 7 := ⟨k - 7, by omega⟩
    have e : 7 + v.val = k := by dsimp [v]; omega
    exact e ▸ f29at7 v
  by_cases h14 : k < 21
  · let v : Fin 7 := ⟨k - 14, by omega⟩
    have e : 14 + v.val = k := by dsimp [v]; omega
    exact e ▸ f29at14 v
  by_cases h21 : k < 28
  · let v : Fin 7 := ⟨k - 21, by omega⟩
    have e : 21 + v.val = k := by dsimp [v]; omega
    exact e ▸ f29at21 v
  by_cases h28 : k < 35
  · let v : Fin 7 := ⟨k - 28, by omega⟩
    have e : 28 + v.val = k := by dsimp [v]; omega
    exact e ▸ f29at28 v
  let v : Fin 7 := ⟨k - 35, by omega⟩
  have e : 35 + v.val = k := by dsimp [v]; omega
  exact e ▸ f29at35 v
private lemma freqLaw (i : Bool) (k : ℕ) : freq i k = hist i k := by
  unfold freq; simp_rw [count, tableEq]
  by_cases h : k < 42
  · have qual (v : K i × K i) : (good i v.1 v.2 ∧ table i v.1 v.2 = k) ↔ cat i v.1 v.2 = k := by
      rw [(describe ..).1]; by_cases g : good i v.1 v.2
      · simp [g]
      · simp [g]; omega
    simp_rw [qual]; change fastFreq i k = hist i k; cases i
    · exact f17 k h
    · exact f29 k h
  · have e : ((univ : Finset (K i × K i)).filter
        (fun v => good i v.1 v.2 ∧ table i v.1 v.2 = k)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro v hv
      obtain ⟨g, r⟩ := (mem_filter.mp hv).2; have := (describe i v.1 v.2).2 g; omega
    rw [e, card_empty]; simp [hist, h]
end SchoofTwoIsogeny
open SchoofTwoIsogeny Finset

/-- **Rational fibers of two-isogenies at 17 and 29.**
Over $\mathbb F_{17}$ and $\mathbb F_{29}$ let $b(a^2-4b)\ne0$ and put $d=a^2-4b$.
From $y^2=x(x^2+ax+b)$ to $Y^2=X(X^2-2aX+d)$ use $(X,Y)=(y^2/x^2,y(b-x^2)/x^2)$;
infinity and $(0,0)$ map to infinity. The curves have equal rational point counts. Every
nonempty rational fiber has two points. Infinity is in the image, $(0,0)$ is in it exactly
when $d$ is a square, and a target with $X\ne0$ is in it exactly when $X$ is a square.
In order neither square, only $d$, only $b$, both, the numbers of equations are $72,64,64,56$
and $210,196,196,182$. At 17 the equations with $10,12,\dots,26$ points number
$4,40,16,52,32,52,16,40,4$, and at 29 those with $20,22,\dots,40$ points number
$35,28,140,35,112,84,112,35,140,28,35$; no other count occurs.

Source: René Schoof, *Counting points on elliptic curves over finite fields*,
[§§6–7, pp. 235–238, 242–243](https://reneschoof.github.io/ctg.pdf#page=18). Schoof discusses
rational kernels and quotient curves; the explicit map, its fibers, the equal point counts, the
image criterion and these finite counts are derived here. -/
public theorem rational_fibers_of_marked_two_isogenies_at_17_and_29 :
    (∀ (i : Bool) (x : K i), square i x = true ↔ ∃ r : K i, r ^ 2 = x) ∧
    (∀ (i : Bool) (a b : K i), good i a b →
      (points i a b).card = (points i (-2*a) (d i a b)).card ∧
      (∀ z : V i, onE i a b z → onE i (-2*a) (d i a b) (phi i b z)) ∧
      ∀ q : V i, onE i (-2*a) (d i a b) q →
        (fiber i a b q).card = if occurs i a b q then 2 else 0) ∧
    (∀ i s t : Bool, signs i s t = if i then
      (if s then (if t then 182 else 196) else (if t then 196 else 210))
      else (if s then (if t then 56 else 64) else (if t then 64 else 72))) ∧
    (∀ (i : Bool) (k : ℕ), freq i k = hist i k) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_⟩
  · intro i a b h; rw [count, count]
    exact ⟨(both i a b h).2.2, fun z hz => (forward i a b h z hz).1, fibers i a b h⟩
  · exact freqLaw
end MetaMathlibExt
