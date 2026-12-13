/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **A third duplicate orients unseen-name classes at their unique pair-collision blind ratio.**
There are $h$ heavy names and $l$ light names, with $1<h<l$ and per-name heavy-to-light
mass ratio $t>1$. In each cohort omit a specified name and sample the remaining names iid
from the renormalized law. The pair-collision probabilities after a heavy and a light
omission are equal at exactly one ratio $t>1$. Put
$k=\sqrt{h(l-1)/((h-1)l)}$. The blind ratio is $(kl-l+1)/(h-k(h-1))$. At that ratio
the triple-collision probability is strictly larger after a heavy omission, so the two
classes are distinguishable without using the probability of admission to any cohort.
The algebra also holds for real class sizes in the stated strict range.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The omitted-class collision threshold and third-order orientation are derived here. -/
theorem omitted_class_collision_order (h l : ℝ) (hh : 1 < h) (hl : h < l) :
    let col := fun (a b t : ℝ) (j : ℕ) => (a*t^j+b)/(a*t+b)^j
    let k := Real.sqrt (h*(l-1)/((h-1)*l))
    let root := (k*l-l+1)/(h-k*(h-1))
    1<root ∧ ∀ t : ℝ,1<t →
      ((col (h-1) l t 2=col h (l-1) t 2 ↔ t=root) ∧
        (col (h-1) l t 2=col h (l-1) t 2 → col h (l-1) t 3<col (h-1) l t 3)) := by
  intro col k root
  have ph := zero_lt_one.trans hh; have pl := ph.trans hl
  have pH := sub_pos.mpr hh; have pL := sub_pos.mpr (hh.trans hl)
  have ab := mul_pos pH pl; have num := mul_pos ph pL
  have pk : 0<k := Real.sqrt_pos.mpr (div_pos num ab)
  have sq : k^2*((h-1)*l)=h*(l-1) := (eq_div_iff ab.ne').mp (Real.sq_sqrt (div_pos num ab).le)
  have big : 1<k := by
    by_contra! bad
    have z := mul_nonneg ab.le (mul_nonneg (sub_nonneg.mpr bad) (add_pos zero_lt_one pk).le)
    nlinarith only [z,sq,hl]
  have den : 0<h-k*(h-1) := by
    by_contra! bad
    have neg := mul_nonpos_of_nonpos_of_nonneg bad (add_pos ph (mul_pos pk pH)).le
    have nn := mul_nonpos_of_nonneg_of_nonpos pl.le neg
    nlinarith only [nn,(show (h-1)*(k^2*((h-1)*l))=(h-1)*(h*(l-1)) by rw [sq]),
      mul_pos ph (show 0<h+l-1 by linarith only [ph,pL])]
  have rootGt : 1<root := (one_lt_div den).mpr (by
    nlinarith only [mul_pos (sub_pos.mpr big) (show 0<h+l-1 by linarith only [ph,pL])])
  refine ⟨rootGt,?_⟩; intro t pt
  let n := h+l-1; let H := (h-1)*t+l; let L := h*t+(l-1)
  let x := (t-1)/H; let y := (t-1)/L
  have pn : 0<n := by dsimp only [n]; linarith only [ph,pL]
  have pH' : 0<H := add_pos (mul_pos pH (zero_lt_one.trans pt)) pl
  have pL' : 0<L := add_pos (mul_pos ph (zero_lt_one.trans pt)) pL
  have px : 0<x := div_pos (sub_pos.mpr pt) pH'; have py : 0<y := div_pos (sub_pos.mpr pt) pL'
  have yx : y<x :=
    div_lt_div_of_pos_left (sub_pos.mpr pt) pH' (by dsimp only [H,L]; linarith only [pt])
  have var (a b : ℝ) (sum : a+b=n) (m : 0<a*t+b) :
      n*col a b t 2-1=a*b*((t-1)/(a*t+b))^2 := by
    dsimp only [col]; rw [←sum]; field_simp [m.ne']; ring
  have skew (a b : ℝ) (sum : a+b=n) (m : 0<a*t+b) :
      n^2*col a b t 3-3*n*col a b t 2+2=a*b*(b-a)*((t-1)/(a*t+b))^3 := by
    dsimp only [col]; rw [←sum]; field_simp [m.ne']; ring
  have a : n*col (h-1) l t 2-1=(h-1)*l*x^2 := var _ _ (by dsimp [n]; ring) pH'
  have b : n*col h (l-1) t 2-1=h*(l-1)*y^2 := var _ _ (by dsimp [n]; ring) pL'
  have co : col (h-1) l t 2=col h (l-1) t 2 ↔ x=k*y := by
    constructor
    · intro e; have z : x^2=(k*y)^2 := by
        apply mul_left_cancel₀ ab.ne'; linear_combination -a+b+n*e-y^2*sq
      exact (pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn px.le (mul_pos pk py).le z
    · intro e; rw [e] at a; apply mul_left_cancel₀ pn.ne'; linear_combination a-b+y^2*sq
  have xh : x*H=t-1 := div_mul_cancel₀ _ pH'.ne'; have yl : y*L=t-1 := div_mul_cancel₀ _ pL'.ne'
  constructor
  · rw [co]; constructor
    · intro e; rw [e] at xh
      have rel : L=k*H := by apply mul_left_cancel₀ py.ne'; linear_combination yl-xh
      dsimp only [H,L] at rel; exact (eq_div_iff den.ne').mpr (by linear_combination rel)
    · intro e; have eq := (eq_div_iff den.ne').mp e
      have rel : L=k*H := by dsimp only [H,L]; linear_combination eq
      apply mul_right_cancel₀ pH'.ne'; rw [rel] at yl; linear_combination xh-yl
  · intro e; have v : (h-1)*l*x^2=h*(l-1)*y^2 := by linear_combination -a+b+n*e
    have z := skew (h-1) l (by dsimp [n]; ring) pH'; have Z := skew h (l-1) (by dsimp [n]; ring) pL'
    change n^2*col (h-1) l t 3-3*n*col (h-1) l t 2+2=(h-1)*l*(l-(h-1))*x^3 at z
    change n^2*col h (l-1) t 3-3*n*col h (l-1) t 2+2=h*(l-1)*(l-1-h)*y^3 at Z
    have sep : (l-1-h)*y<(l-(h-1))*x := by
      nlinarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr yx),px,py]
    have diff := mul_pos (mul_pos ab (sq_pos_of_pos px)) (sub_pos.mpr sep)
    apply lt_of_mul_lt_mul_left (a:=n^2) _ (sq_nonneg _)
    nlinarith only [z,Z,e,diff,show (l-1-h)*y*((h-1)*l*x^2)=(l-1-h)*y*(h*(l-1)*y^2) by rw [v],
      show 3*n*col (h-1) l t 2=3*n*col h (l-1) t 2 by rw [e]]

end MathlibExt.Probability
