/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private theorem decoy_median (a b c r s t : ℝ) (norm : a + b + c = 1) :
    ∃ m : ℝ,a*(1-a)*|r-m|+b*(1-b)*|s-m|+c*(1-c)*|t-m|=
      a*b*|r-s|+a*c*|r-t|+b*c*|s-t| := by
  have pr {u v : ℝ} (h : u≤v) : |u-v|=v-u := by rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  have ps {u v : ℝ} (h : u≤v) : |v-u|=v-u := abs_of_nonneg (sub_nonneg.mpr h)
  obtain ⟨h,i⟩|⟨h,i⟩|⟨h,i⟩|⟨h,i⟩|⟨h,i⟩|⟨h,i⟩ :
      (r≤s ∧ s≤t) ∨ (r≤t ∧ t≤s) ∨ (s≤r ∧ r≤t) ∨ (s≤t ∧ t≤r) ∨ (t≤r ∧ r≤s) ∨ (t≤s ∧ s≤r) := by
    grind
  · refine ⟨s,?_⟩; rw [show c=1-a-b by linarith only [norm]]
    simp [pr h,pr i,ps i,pr (h.trans i)]; ring
  · refine ⟨t,?_⟩; rw [show c=1-a-b by linarith only [norm]]
    simp [pr h,ps i,pr (h.trans i)]; ring
  · refine ⟨r,?_⟩; rw [show c=1-a-b by linarith only [norm]]
    simp [pr h,ps h,pr i,ps i,pr (h.trans i)]; ring
  · refine ⟨t,?_⟩; rw [show c=1-a-b by linarith only [norm]]
    simp [pr h,ps i,ps (h.trans i)]; ring
  · refine ⟨r,?_⟩; rw [show c=1-a-b by linarith only [norm]]
    simp [pr h,ps h,pr i,ps i,ps (h.trans i)]; ring
  · refine ⟨s,?_⟩; rw [show c=1-a-b by linarith only [norm]]
    simp [pr h,ps h,ps i,ps (h.trans i)]; ring

-- Each of the three price restrictions has a point-mass witness: the decoy law concentrated
-- on that label.
/-- **The sharp price shift per unit of orientation evidence from three-label decoys.**
A genuine label has known positive probabilities $a,b,c$ summing to one. Draw one independent
decoy from a law $(x,y,z)$ on the same three labels ($x,y,z\ge 0$, $x+y+z=1$) and present both
in fair random order. Let $L=|ay-bx|+|az-cx|+|bz-cy|$, the sum over distinct unordered label
pairs of the absolute difference between the two ordered assignment masses. For every decoy law
$(x,y,z)$, $\tfrac12(ax+by+cz)+\max(ay,bx)+\max(az,cx)+\max(bz,cy)=(1+L)/2$, where the first
term collects the shown pairs with two equal labels. For any three real prices $u,v,w$, write
$m=au+bv+cw$ for their genuine mean. A real $K$ satisfies $|xu+yv+zw-m|\le KL$ for every decoy
law exactly when $|u-m|\le K(1-a)$, $|v-m|\le K(1-b)$ and $|w-m|\le K(1-c)$.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §17.3, (17.5), p. 347, for optimal decoding under probability of error: by
(17.5), the sum in the identity above is the success probability of the maximum a posteriori
guess of the genuine position, the best possible.
Proved here: the sharp three-label mean-price bound for an independent decoy in random order.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_label_decoy_price_leakage (a b c u v w K : ℝ) (pa : 0 < a) (pb : 0 < b)
    (pc : 0 < c) (norm : a + b + c = 1) :
    let L := fun x y z : ℝ => |a*y-b*x|+|a*z-c*x|+|b*z-c*y|
    let m := a*u+b*v+c*w
    (∀ x y z : ℝ,0≤x → 0≤y → 0≤z → x+y+z=1 →
      (a*x+b*y+c*z)/2+max (a*y) (b*x)+max (a*z) (c*x)+max (b*z) (c*y)=(1+L x y z)/2) ∧
    ((∀ x y z : ℝ,0≤x → 0≤y → 0≤z → x+y+z=1 → |x*u+y*v+z*w-m|≤K*L x y z) ↔
      |u-m|≤K*(1-a) ∧ |v-m|≤K*(1-b) ∧ |w-m|≤K*(1-c)) := by
  let m := a*u+b*v+c*w
  have bound (i j : ℝ) : max i j=(i+j+|i-j|)/2 := by
    rcases le_total i j with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  dsimp only; constructor
  · intro x y z _ _ _ e; simp only [bound]; linear_combination ((x+y+z)*norm+e)/2
  · constructor
    · intro h; have x := h 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have y := h 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have z := h 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simp only [zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add,sub_zero,zero_sub,
        abs_neg,abs_zero,abs_of_pos pa,abs_of_pos pb,abs_of_pos pc] at x y z
      exact ⟨by convert x using 2; linarith,by convert y using 2; linarith,
        by convert z using 2; linarith⟩
    · rintro ⟨p,q,j⟩ x y z _ _ _ total
      let r := x/a; let s := y/b; let t := z/c
      have ar : a*r=x := by dsimp [r]; field_simp
      have bs : b*s=y := by dsimp [s]; field_simp
      have ct : c*t=z := by dsimp [t]; field_simp
      obtain ⟨k,h⟩ := decoy_median a b c r s t norm
      have de : x*u+y*v+z*w-m=
          a*(r-k)*(u-m)+b*(s-k)*(v-m)+c*(t-k)*(w-m) := by
        have me : a*u+b*v+c*w=m := rfl
        linear_combination -(u-m)*ar-(v-m)*bs-(w-m)*ct+m*total+k*me-k*m*norm
      have pair (a b r s : ℝ) (ha : 0<a) (hb : 0<b) : |a*(b*s)-b*(a*r)|=a*b*|r-s| := by
        rw [show a*(b*s)-b*(a*r)= -(a*b*(r-s)) by ring,abs_neg,abs_mul,abs_of_pos (mul_pos ha hb)]
      change |x*u+y*v+z*w-m|≤_; rw [de,← ar,← bs,← ct,pair a b r s pa pb,
        pair a c r t pa pc,pair b c s t pb pc,← h]
      have term (a r u : ℝ) (ha : 0<a) (bd : |u-m|≤K*(1-a)) :
          |a*(r-k)*(u-m)|≤K*(a*(1-a)*|r-k|) := by
        simp only [abs_mul,abs_of_pos ha]
        calc _ ≤ (a*|r-k|)*(K*(1-a)) := mul_le_mul_of_nonneg_left bd (by positivity)
             _ = _ := by ring
      calc _ ≤ |a*(r-k)*(u-m)|+|b*(s-k)*(v-m)|+|c*(t-k)*(w-m)| := by
                exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))
           _ ≤ _ := by linarith only [term a r u pa p,term b s v pb q,term c t w pc j]

end InformationTheory
