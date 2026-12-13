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
open Set

/-- **The yes-or-no value of a pooled classifier distinguishes two four-cell wirings.**
There are four named cells with known strictly positive masses under each of two classes.
The masses total one in either class; no two cells have the same pair of masses. A binary
pooling joins cell zero with either cell one or cell two. At every positive cost ratio $t$
record just whether knowing the pool strictly reduces the best decision loss compared with
ignoring it. This occurs when the two pools favor opposite actions strictly, not when a
pool is indifferent. Without recording any loss magnitudes or pool labels, the entire
answer curve distinguishes the wirings unless both individually pooled experiments have
identical class masses on their two sides. Exact equality of all answers is characterized
by two explicit balances, and then neither wiring ever helps at any cost.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.1, p. 329, considers a binary testing region.
Proved here: identifiability of a four-cell pooling from strict decision-value indicators alone.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_cell_decision_value_wiring (p q : Fin 4 → ℝ)
    (live : ∀ i, 0 < p i ∧ 0 < q i)
    (mass : p 0 + p 1 + p 2 + p 3 = 1 ∧ q 0 + q 1 + q 2 + q 3 = 1)
    (distinct : ∀ i j, i ≠ j → p i ≠ p j ∨ q i ≠ q j) :
    let helps := fun x y t : ℝ => (x-t*y)*(1-x-t*(1-y))<0
    (∀ t>0,helps (p 0+p 1) (q 0+q 1) t ↔ helps (p 0+p 2) (q 0+q 2) t) ↔
      p 0+p 1=q 0+q 1 ∧ p 0+p 2=q 0+q 2 := by
  intro helps; obtain ⟨pm,qm⟩ := mass
  have test x y (xi : x∈Ioo (0:ℝ) 1) (h : x=y) t : ¬helps x y t := by
    subst y; dsimp only [helps]; have e : (x-t*x)*(1-x-t*(1-x))=x*(1-x)*(1-t)^2 := by ring
    rw [e]; exact not_lt.mpr (mul_nonneg (mul_pos xi.1 (sub_pos.mpr xi.2)).le (sq_nonneg _))
  let a:=p 0+p 1; let b:=q 0+q 1; let c:=p 0+p 2; let d:=q 0+q 2
  have interior (f : Fin 4 → ℝ) (pos : ∀ i,0<f i) (norm : f 0+f 1+f 2+f 3=1) :
      f 0+f 1∈Ioo (0:ℝ) 1 ∧ f 0+f 2∈Ioo (0:ℝ) 1 := by
    constructor <;> constructor <;> linarith only [norm,pos 0,pos 1,pos 2,pos 3]
  obtain ⟨ai,ci⟩ := interior p (fun i => (live i).1) pm
  obtain ⟨bi,di⟩ := interior q (fun i => (live i).2) qm
  have neutral x y : helps x y 1 ↔ x≠y := by
    dsimp only [helps]; constructor
    · rintro h rfl; simp at h
    · intro ne; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  have upper x y (xi : x∈Ioo (0:ℝ) 1) (yi : y∈Ioo (0:ℝ) 1) (small : x<y) t :
      helps x y t ↔ x/y<t ∧ t<(1-x)/(1-y) := by
    dsimp only [helps]; rw [div_lt_iff₀ yi.1,lt_div_iff₀ (sub_pos.mpr yi.2),mul_neg_iff]
    have low : x/y<1 := (div_lt_one yi.1).mpr small
    have high : 1<(1-x)/(1-y) := (one_lt_div (sub_pos.mpr yi.2)).mpr (by linarith)
    constructor
    · rintro (⟨h,j⟩|⟨h,j⟩)
      · exfalso; have tlo := (lt_div_iff₀ yi.1).mpr (show t*y<x by linarith)
        have thi := (div_lt_iff₀ (sub_pos.mpr yi.2)).mpr (show 1-x<t*(1-y) by linarith)
        linarith only [tlo,thi,low,high]
      · exact ⟨by linarith,by linarith⟩
    · rintro ⟨h,j⟩; exact Or.inr ⟨by linarith,by linarith⟩
  have flip x y t : helps (1-x) (1-y) t ↔ helps x y t := by
    dsimp only [helps]; constructor <;> intro z <;> nlinarith only [z]
  have pin x y v w (xi : x∈Ioo (0:ℝ) 1) (yi : y∈Ioo (0:ℝ) 1) (vi : v∈Ioo (0:ℝ) 1)
      (wi : w∈Ioo (0:ℝ) 1) (xy : x<y) (vw : v<w)
      (eq : ∀ t>0,helps x y t ↔ helps v w t) : x=v ∧ y=w := by
    let l:=x/y; let L:=v/w; let h:=(1-x)/(1-y); let H:=(1-v)/(1-w)
    have ll : 0<l := div_pos xi.1 yi.1; have LL : 0<L := div_pos vi.1 wi.1
    have l1 : l<1 := (div_lt_one yi.1).mpr xy; have L1 : L<1 := (div_lt_one wi.1).mpr vw
    have h1 : 1<h := (one_lt_div (sub_pos.mpr yi.2)).mpr (by linarith)
    have H1 : 1<H := (one_lt_div (sub_pos.mpr wi.2)).mpr (by linarith)
    have agree t (tp : 0<t) : (l<t ∧ t<h) ↔ (L<t ∧ t<H) :=
      (upper x y xi yi xy t).symm.trans ((eq t tp).trans (upper v w vi wi vw t))
    have e : l=L := by
      rcases lt_trichotomy l L with lt|e|gt
      · exact ((lt_irrefl L) ((agree L LL).mp ⟨lt,L1.trans h1⟩).1).elim
      · exact e
      · exact ((lt_irrefl l) ((agree l ll).mpr ⟨gt,l1.trans H1⟩).1).elim
    have f : h=H := by
      rcases lt_trichotomy h H with lt|f|gt
      · exact ((lt_irrefl h) ((agree h (zero_lt_one.trans h1)).mpr ⟨L1.trans h1,lt⟩).2).elim
      · exact f
      · exact ((lt_irrefl H) ((agree H (zero_lt_one.trans H1)).mp ⟨l1.trans H1,gt⟩).2).elim
    have x1 : l*y=x := div_mul_cancel₀ _ yi.1.ne'; have v1 : L*w=v := div_mul_cancel₀ _ wi.1.ne'
    have x2 : h*(1-y)=1-x := div_mul_cancel₀ _ (sub_pos.mpr yi.2).ne'
    have v2 : H*(1-w)=1-v := div_mul_cancel₀ _ (sub_pos.mpr wi.2).ne'
    rw [←e] at v1; rw [←f] at v2
    have yw : y=w := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (l1.trans h1).ne)
      linear_combination x1-v1+x2-v2
    exact ⟨by linarith only [x1,v1,yw,congrArg (l*·) yw],yw⟩
  have comp x (h : x∈Ioo (0:ℝ) 1) : 1-x∈Ioo (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
  constructor
  · intro eq; change ∀ t>0,helps a b t ↔ helps c d t at eq
    have at1 := (neutral a b).symm.trans ((eq 1 zero_lt_one).trans (neutral c d))
    by_contra! bad; have ne : a≠b := by intro h; exact bad h (by by_contra n; exact at1.mpr n h)
    have ne' := at1.mp ne
    have same : (a=c ∧ b=d) ∨ (a=1-c ∧ b=1-d) := by
      rcases lt_or_gt_of_ne ne with left|left <;> rcases lt_or_gt_of_ne ne' with right|right
      · exact Or.inl (pin _ _ _ _ ai bi ci di left right eq)
      · right; apply pin _ _ _ _ ai bi (comp _ ci) (comp _ di) left (by linarith only [right])
        intro t tp; exact (eq t tp).trans (flip c d t).symm
      · right; have e := pin _ _ _ _ (comp _ ai) (comp _ bi) ci di (by linarith only [left]) right
          (fun t tp => (flip a b t).trans (eq t tp))
        exact ⟨by linarith only [e.1],by linarith only [e.2]⟩
      · left; have e := pin _ _ _ _ (comp _ ai) (comp _ bi) (comp _ ci) (comp _ di)
          (by linarith only [left])
          (by linarith only [right])
          (fun t tp => (flip a b t).trans ((eq t tp).trans (flip c d t).symm))
        exact ⟨by linarith only [e.1],by linarith only [e.2]⟩
    rcases same with ⟨e,f⟩|⟨e,f⟩ <;> dsimp only [a,b,c,d] at e f
    · rcases distinct 1 2 (by decide) with n|n <;> exact n (by linarith only [e,f])
    · rcases distinct 0 3 (by decide) with n|n <;> exact n (by linarith only [e,f,pm,qm])
  · rintro ⟨a,b⟩ t _; exact iff_of_false (test _ _ ai a t) (test _ _ ci b t)

end InformationTheory
