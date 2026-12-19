/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Infinity on the intersection-of-quadrics model of an Edwards curve

Use homogeneous coordinates $(X,Y,T,W)$, with $T$ the affine denominator. On the open
chart $T=1$ the first quadric eliminates $W$. On $T=0$ it is $W$, rather than $X$ or $Y$,
that gives a common normalization for the four geometric points.
-/

namespace MetaMathlibExt

/-- The homogeneous equations for the Edwards model in projective three-space. -/
public def EdwardsQuadrics {k : Type*} [Field k] (d X Y T W : k) : Prop :=
  X*Y = T*W ∧ X^2+Y^2 = T^2+d*W^2

private lemma rankTwo {k : Type*} [Field k] {d X Y T W : k} (two : (2 : k) ≠ 0)
    (hd : d ≠ 0) (h1 : d ≠ 1) (h : EdwardsQuadrics d X Y T W)
    (nz : X ≠ 0 ∨ Y ≠ 0 ∨ T ≠ 0 ∨ W ≠ 0) {a b : k}
    (hX : a * Y + 2 * b * X = 0) (hY : a * X + 2 * b * Y = 0)
    (hT : a * W + 2 * b * T = 0) (hW : a * T + 2 * b * d * W = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨f,g⟩ := h
  have xy : X≠0 ∨ Y≠0 := by
    by_contra! e; rw [e.1,e.2] at f g
    simp only [zero_mul,zero_pow (by decide : 2≠0),zero_add] at f g
    rcases mul_eq_zero.mp f.symm with ht|hw
    · simp [ht,hd] at g; tauto
    · have ht : T=0 := by exact (sq_eq_zero_iff.mp (by simpa [hw] using g.symm))
      tauto
  have tw : T≠0 ∨ W≠0 := by
    by_contra! e; rw [e.1,e.2] at f g
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero] at f g
    rcases mul_eq_zero.mp f with hx|hy
    · simp [hx] at g; tauto
    · simp [hy] at g; tauto
  have e1 : a^2-4*b^2=0 := by
    rcases xy with hx|hy
    · apply (mul_eq_zero.mp
        (show (a^2-4*b^2)*X=0 by linear_combination a*hY-2*b*hX)).resolve_right hx
    · apply (mul_eq_zero.mp
        (show (a^2-4*b^2)*Y=0 by linear_combination a*hX-2*b*hY)).resolve_right hy
  have e2 : a^2-4*b^2*d=0 := by
    rcases tw with ht|hw
    · apply (mul_eq_zero.mp
        (show (a^2-4*b^2*d)*T=0 by linear_combination a*hW-2*b*d*hT)).resolve_right ht
    · apply (mul_eq_zero.mp
        (show (a^2-4*b^2*d)*W=0 by linear_combination a*hT-2*b*hW)).resolve_right hw
  have eq : 2^2*b^2*(d-1)=0 := by linear_combination e1-e2
  have bz : b=0 := by simpa [two,sub_ne_zero.mpr h1] using eq
  exact ⟨by simpa [bz] using e1,bz⟩

/-- **The two points at infinity of the Edwards quartic each split over a square root.**
Let $d$ be a nonsquare in a field $k$ of characteristic not $2$, and let $E_d\subset\mathbb P^3$ be
the model of $x^2+y^2=1+dx^2y^2$ given by the quadrics with affine chart $T=1$, $W=xy$. It is
smooth, has no rational points with $T=0$, and its points at infinity are defined over $k(\sqrt d)$.
For each field extension, the two Jacobian rows of the model are independent at every nonzero
homogeneous solution. At infinity normalization by the nonzero $W$ separates the fibers over the two
plane nodes. For a nonsquare parameter neither fiber is rational.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 2,
Remark 2.3, p. 5, <https://math.mit.edu/classes/18.783/2019/LectureNotes2.pdf#page=5>.
The quadrics, the smoothness check, and the individual fibers are derived here. -/
public theorem edwards_quartic_infinity_fibers_split_over_square_root {k : Type*} [Field k]
    (d : k) (two : (2 : k) ≠ 0) (ns : ¬ IsSquare d) :
    (∀ X Y W : k, ¬ (W ≠ 0 ∧ EdwardsQuadrics d X Y 0 W)) ∧
    ∀ (F : Type*) [Field F] (ι : k →+* F),
    (∀ x y w : F, EdwardsQuadrics (ι d) x y 1 w ↔ w = x * y ∧
      x ^ 2 + y ^ 2 = 1 + ι d * x ^ 2 * y ^ 2) ∧
    (∀ X Y T W a b : F, EdwardsQuadrics (ι d) X Y T W → (X ≠ 0 ∨ Y ≠ 0 ∨ T ≠ 0 ∨ W ≠ 0) →
      a * Y + 2 * b * X = 0 → a * X + 2 * b * Y = 0 →
      a * W + 2 * b * T = 0 → a * T + 2 * b * ι d * W = 0 → a = 0 ∧ b = 0) ∧
    (∀ X Y W : F, EdwardsQuadrics (ι d) X Y 0 W → (X ≠ 0 ∨ Y ≠ 0 ∨ W ≠ 0) → W ≠ 0) ∧
    ∀ s : F, s ^ 2 = ι d → ∀ X Y W : F, W ≠ 0 →
      (EdwardsQuadrics (ι d) X Y 0 W ↔
        (X / W = s ∨ X / W = -s) ∧ Y = 0 ∨ X = 0 ∧ (Y / W = s ∨ Y / W = -s)) := by
  have dn : d ≠ 0 := fun e ↦ ns ⟨0,by simp [e]⟩
  have d1 : d ≠ 1 := fun e ↦ ns ⟨1,by simp [e]⟩
  constructor
  · rintro X Y W ⟨hn,f,g⟩; simp only [zero_mul,zero_pow (by decide : 2≠0),zero_add] at f g
    rcases mul_eq_zero.mp f with rfl|rfl
    · exact ns ⟨Y / W,by field_simp; linear_combination -g⟩
    · exact ns ⟨X / W,by field_simp; linear_combination -g⟩
  intro F _ ι
  have dF : ι d≠0 := (map_ne_zero_iff ι ι.injective).mpr dn
  have one : ι d≠1 := fun e ↦ d1 (ι.injective (e.trans (map_one ι).symm))
  refine ⟨?_,fun _ _ _ _ _ _ h hn ↦ rankTwo (show (2:F)≠0 by
        have H : ι (2:k) ≠ ι 0 := ι.injective.ne two
        simpa only [map_ofNat,map_zero] using H) dF one h hn,?_,?_⟩
  · intro x y w; simp only [EdwardsQuadrics,one_mul,one_pow]; constructor
    · rintro ⟨rfl,g⟩; exact ⟨rfl,by linear_combination g⟩
    · rintro ⟨rfl,g⟩; exact ⟨rfl,by linear_combination g⟩
  · rintro X Y W ⟨f,g⟩ nz rfl; simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero] at f g
    rcases mul_eq_zero.mp f with hx|hy
    · simp [hx] at g; tauto
    · simp [hy] at g; tauto
  · intro s hs X Y W wn
    have axis (v : F) : v^2 = ι d*W^2 ↔ v/W=s ∨ v/W= -s := by
      rw [←sq_eq_sq_iff_eq_or_eq_neg,div_pow,div_eq_iff (pow_ne_zero 2 wn),hs]
    simp only [EdwardsQuadrics,zero_mul,zero_pow (by decide : 2≠0),zero_add,mul_eq_zero,←axis]
    constructor
    · rintro ⟨hx|hy,g⟩
      · right; exact ⟨hx,by simpa [hx] using g⟩
      · left; exact ⟨by simpa [hy] using g,hy⟩
    · rintro (⟨hx,hy⟩|⟨hx,hy⟩) <;> simp_all

end MetaMathlibExt
