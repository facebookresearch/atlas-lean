/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **One entry mixture switches the direction of all hazard oscillations in a hidden excursion.**
An excursion has two unobserved live states; missing row mass is exit probability.
Assume strictly positive transitions, larger retention in the first row, and negative
determinant. One and only one entry probability gives a geometric duration. On either
side the consecutive conditional retentions alternate strictly at every age, with
opposite orientations. The formula includes the exact signed gap, not just its rate.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, averages over finite state laws. The oscillating
excursion hazards and their entry-law switch are proved here. -/
theorem hidden_excursion_hazard_switch (a b c d : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (pd : 0 < d) (ordered : c + d < a + b) (sub : a + b < 1) (rev : a * d < b * c) :
    let v := fun n : ℕ => Nat.rec (motive := fun _ => ℝ × ℝ) (1,1)
      (fun _ z => (a*z.1+b*z.2,c*z.1+d*z.2)) n
    let S := fun p n => p*(v n).1+(1-p)*(v n).2
    let H := fun p n => S p (n+1)/S p n
    let B := fun p : ℝ => p*a+(1-p)*c-p*S p 1
    ∃ t∈Ioo (0:ℝ) 1,S t 1∈Ioo (0:ℝ) 1 ∧ ∀ p∈Icc (0:ℝ) 1,
      ((∀ n,S p n=(S p 1)^n) ↔ p=t) ∧ (0<B p ↔ p<t) ∧ (B p<0 ↔ t<p) ∧
        ∀ n,(H p (n+1)-H p n)*(S p n*S p (n+1))=
          (a*d-b*c)^n*((a+b)-(c+d))*B p := by
  intro v S H B
  have vpos n : 0<(v n).1 ∧ 0<(v n).2 := by
    induction n with
    | zero => exact ⟨by norm_num [v],by norm_num [v]⟩
    | succ n ih => exact ⟨add_pos (mul_pos pa ih.1) (mul_pos pb ih.2),
        add_pos (mul_pos pc ih.1) (mul_pos pd ih.2)⟩
  have s1 p : S p 1=p*(a+b)+(1-p)*(c+d) := by dsimp [S,v]; ring
  have s0 p : S p 0=1 := by dsimp [S,v]; ring
  have pos p (h : p∈Icc (0:ℝ) 1) n : 0<S p n := by
    rcases eq_or_lt_of_le h.1 with z|z
    · rw [←z]; simpa [S] using (vpos n).2
    · exact add_pos_of_pos_of_nonneg (mul_pos z (vpos n).1)
        (mul_nonneg (sub_nonneg.mpr h.2) (vpos n).2.le)
  let F := fun p => (p*a+(1-p)*c)/S p 1
  have down {p q : ℝ} (hp : p∈Icc (0:ℝ) 1) (hq : q∈Icc (0:ℝ) 1) (lt : p<q) : F q<F p := by
    dsimp only [F]; rw [div_lt_div_iff₀ (pos q hq 1) (pos p hp 1),s1,s1]
    nlinarith only [mul_pos (sub_pos.mpr rev) (sub_pos.mpr lt)]
  have cont : Continuous B := by dsimp only [B]; simp_rw [s1]; fun_prop
  obtain ⟨t,ht,bt⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) cont.continuousOn
    (show 0∈Icc (B 1) (B 0) by dsimp only [B]; rw [s1,s1]; constructor <;> linarith only [pb,pc])
  have nt : t∈Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl; simp [B] at bt; linarith only [pc,bt]
    · rintro rfl; dsimp only [B] at bt; rw [s1] at bt; linarith only [bt,pb]
  have fix : F t=t := (div_eq_iff (pos t ht 1).ne').mpr (by
    dsimp only [B] at bt; linarith only [bt])
  have recur p n : S p (n+2)=(a+d)*S p (n+1)-(a*d-b*c)*S p n := by
    change p*(a*(a*(v n).1+b*(v n).2)+b*(c*(v n).1+d*(v n).2))+
      (1-p)*(c*(a*(v n).1+b*(v n).2)+d*(c*(v n).1+d*(v n).2))=_
    change _=(a+d)*(p*(a*(v n).1+b*(v n).2)+(1-p)*(c*(v n).1+d*(v n).2))-
      (a*d-b*c)*(p*(v n).1+(1-p)*(v n).2); ring
  have det p n : S p n*S p (n+2)-(S p (n+1))^2=(a*d-b*c)^n*(a+b-(c+d))*B p := by
    induction n with
    | zero => simp only [s0,recur,B,s1,Nat.zero_add,pow_zero]; ring
    | succ n ih =>
      rw [pow_succ (a*d-b*c) n]
      rw [show (a*d-b*c)^n*(a*d-b*c)*(a+b-(c+d))*B p=
        (a*d-b*c)*((a*d-b*c)^n*(a+b-(c+d))*B p) by ring,←ih]
      rw [show S p (n+1+2)=(a+d)*S p (n+2)-(a*d-b*c)*S p (n+1) from recur p (n+1)]
      rw [recur p n]; ring
  refine ⟨t,nt,⟨pos t ht 1,?_⟩,?_⟩
  · rw [s1]; nlinarith only [sub,mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr ordered).le]
  intro p hp
  have sign : (p<t → 0<B p) ∧ (t<p → B p<0) := by
    constructor <;> intro lt
    · have h := down hp ht lt; rw [fix] at h; have u := (lt_div_iff₀ (pos p hp 1)).mp (lt.trans h)
      dsimp only [B]; linarith only [u]
    · have h := down ht hp lt; rw [fix] at h; have u := (div_lt_iff₀ (pos p hp 1)).mp (h.trans lt)
      dsimp only [B]; linarith only [u]
  have bz : B p=0 ↔ p=t := by
    constructor
    · intro e; rcases lt_trichotomy p t with l|l|l
      · exact ((sign.1 l).ne' e).elim
      · exact l
      · exact ((sign.2 l).ne e).elim
    · rintro rfl; exact bt
  refine ⟨⟨?_,?_⟩,⟨?_,sign.1⟩,⟨?_,sign.2⟩,?_⟩
  · intro all; apply bz.mp; have e := det p 0
    simp only [Nat.zero_add,pow_zero,one_mul,s0,all 2] at e; rw [sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (sub_pos.mpr ordered).ne'
  · intro eq; have base := det p 0; rw [bz.mpr eq,s0] at base
    simp only [Nat.zero_add,pow_zero,one_mul,mul_zero,sub_eq_zero] at base
    intro n; induction n using Nat.twoStepInduction with
    | zero => simp [s0]
    | one => simp
    | more n i j =>
      have e := recur p 0; simp only [Nat.zero_add,s0,mul_one] at e
      have rel : (S p 1)^2=(a+d)*S p 1-(a*d-b*c) := by linarith only [e,base]
      rw [recur,i,j,pow_succ (S p 1) n,pow_add,rel]; ring
  · intro l; by_contra! no; rcases eq_or_lt_of_le no with h|h
    · rw [←h,bt] at l; linarith
    · linarith only [sign.2 h,l]
  · intro l; by_contra! no; rcases eq_or_lt_of_le no with h|h
    · rw [h,bt] at l; linarith
    · linarith only [sign.1 h,l]
  · intro n; dsimp only [H]
    field_simp [(pos p hp n).ne',(pos p hp (n+1)).ne']; linear_combination det p n

end MathlibExt.Probability
