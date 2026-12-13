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

/-- **The best paired shortfall probe can move from the tail to the center as its spacing grows.**
Two candidate centered laws are reflections. One puts masses proportional to $b,a$ on
$a,-b$, with $0<b<a<2b$. The other changes both signs. Read mean upper shortfall at two
strikes exactly $d$ apart, where $0<d\le2b$. A common unknown additive meter offset cancels
on subtraction. In units scaled by $a+b$, the contrast of the laws at strike $t$ equals
$D(t)=a\operatorname{clip}_b(t)-b\operatorname{clip}_a(t)$; clipping is symmetric about zero.
The largest absolute two-strike contrast is the larger of $(a-b)d$ and $b\min(d,a-b)$.
A centered pair attains the bound exactly when $d\ge b$; a pair starting at the nearer
positive atom attains it exactly when $d\le b$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.21, p. 178, considers an integrable real random variable.
Proved here: the optimal spacing-dependent contrast of the reflected two-point meters.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reflected_shortfall_probe_switch (a b d : ℝ) (shape : 0 < b ∧ b < a ∧ a < 2 * b)
    (span : 0 < d ∧ d ≤ 2 * b) :
    let C := fun h t : ℝ => max (-h) (min h t)
    let D := fun t => a*C b t-b*C a t
    let V := fun t => |D (t+d)-D t|
    let m := max ((a-b)*d) (b*min d (a-b))
    IsGreatest (Set.range V) m ∧ (V (-d/2)=m ↔ b≤d) ∧ (V b=m ↔ d≤b) := by
  intro C D V m; obtain ⟨bp,ba,ab⟩ := shape; obtain ⟨dp,db⟩ := span; have ap := bp.trans ba
  have cp := sub_pos.mpr ba
  have clip h x : C h x=max (-h) (min h x) := rfl
  have step h x y (xy : x≤y) : 0≤C h y-C h x ∧ C h y-C h x≤y-x := by
    dsimp only [C]; simp only [max_def,min_def]; split_ifs <;> constructor <;> linarith
  have nested x : C b (C a x)=C b x := by
    dsimp only [C]; simp only [max_def,min_def]; split_ifs <;> linarith
  have on h x (lo : -h≤x) (hi : x≤h) : C h x=x := by simp only [C,min_eq_right hi,max_eq_right lo]
  have edge h x (hp : 0<h) (hx : h≤x) : C h x=h := by
    simp only [C,min_eq_left hx,max_eq_right (by linarith : -h≤h)]
  have neg h x (hp : 0<h) : C h (-x) = -C h x := by
    dsimp only [C]; simp only [max_def,min_def]; split_ifs <;> linarith
  have odd x : D (-x) = -D x := by dsimp only [D]; rw [neg _ _ bp,neg _ _ ap]; ring
  have bounds x (xp : 0≤x) : 0≤D x ∧ D x≤b*(a-b) := by
    dsimp only [D]; rcases le_total x b with small|big
    · rw [on b x (by linarith) small,on a x (by linarith) (small.trans ba.le)]
      constructor <;> nlinarith only [mul_nonneg cp.le xp,mul_nonneg cp.le (sub_nonneg.mpr small)]
    · rw [edge b x bp big]; rcases le_total x a with mid|last
      · rw [on a x (by linarith) mid]; constructor <;>
          nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr big),mul_nonneg bp.le
            (sub_nonneg.mpr mid)]
      · rw [edge a x ap last]; constructor <;> nlinarith only [mul_pos bp cp]
  have upper x : V x≤m := by
    let y := x+d; have xy : x≤y := by dsimp [y]; linarith
    obtain ⟨A0,A1⟩ := step a x y xy; obtain ⟨B0,B1⟩ := step b x y xy
    have small := (step b (C a x) (C a y) (by linarith only [A0])).2
    rw [nested,nested] at small
    have pos : D y-D x≤(a-b)*d := by
      dsimp only [D]; dsimp only [y] at *
      nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr small),mul_nonneg cp.le (sub_nonneg.mpr B1)]
    have one : D x-D y≤b*d := by
      dsimp only [D]; dsimp only [y] at *
      nlinarith only [mul_nonneg ap.le B0,mul_nonneg bp.le (sub_nonneg.mpr A1)]
    have two : D x-D y≤b*(a-b) := by
      rcases le_total 0 x with p|n
      · linarith only [(bounds x p).2,(bounds y (p.trans xy)).1]
      · have cx := bounds (-x) (by linarith); rw [odd] at cx
        rcases le_total 0 y with p|n
        · linarith only [cx.1,(bounds y p).1,mul_pos bp cp]
        · have cy := bounds (-y) (by linarith); rw [odd] at cy; linarith only [cx.1,cy.2]
    have down : D x-D y≤b*min d (a-b) := by
      rcases le_total d (a-b) with h|h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    apply abs_le.mpr; constructor
    · linarith only [down,(le_max_right ((a-b)*d) (b*min d (a-b)))]
    · exact pos.trans (le_max_left ..)
  have at0 : V (-d/2)=(a-b)*d := by
    dsimp only [V,D]; rw [on b (-d/2+d) (by linarith) (by linarith),on b (-d/2) (by linarith)
      (by linarith),on a (-d/2+d) (by linarith) (by linarith),on a (-d/2) (by
        linarith) (by linarith)]
    rw [abs_of_nonneg (by nlinarith only [mul_pos cp dp])]; ring
  have atb : V b=b*min d (a-b) := by
    dsimp only [V,D]
    rw [edge b (b+d) bp (by linarith),edge b b bp le_rfl,on a b (by linarith) ba.le]
    rcases le_total d (a-b) with h|h
    · rw [on a (b+d) (by linarith) (by linarith),min_eq_left h,abs_of_nonpos (by
        nlinarith only [mul_pos bp dp])]; ring
    · rw [edge a (b+d) ap (by linarith),min_eq_right h,
        abs_of_nonpos (by nlinarith only [mul_pos bp cp])]; ring
  have signs : ((a-b)*d≤b*min d (a-b) ↔ d≤b) ∧ (b*min d (a-b)≤(a-b)*d ↔ b≤d) := by
    rcases le_total d (a-b) with low|high
    · rw [min_eq_left low]; have lt := mul_lt_mul_of_pos_right (by linarith : a-b<b) dp
      constructor <;> constructor <;> intro z <;> linarith
    · rw [min_eq_right high,mul_comm b (a-b),mul_le_mul_iff_right₀ cp,mul_le_mul_iff_right₀ cp]
      simp
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rcases max_cases ((a-b)*d) (b*min d (a-b)) with h|h
    · exact ⟨-d/2,at0.trans h.1.symm⟩
    · exact ⟨b,atb.trans h.1.symm⟩
  · rintro _ ⟨x,rfl⟩; exact upper x
  · rw [at0]; exact (eq_comm.trans max_eq_left_iff).trans signs.2
  · rw [atb]; exact (eq_comm.trans max_eq_right_iff).trans signs.1

end InformationTheory
