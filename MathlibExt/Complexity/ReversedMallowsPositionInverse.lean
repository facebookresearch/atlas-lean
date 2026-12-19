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
open Finset Set
open scoped BigOperators

/-- **Reversal-invariant middle positions calibrate a three-item inversion-weighted ranking.**
Relative to reference labels $(a,b,c)$ give each of the six rankings weight $q$ to
the number of its inversions, with $0<q<1$. Report a ranking as drawn with probability
$p$, otherwise backwards. The middle-position and first-position marginals together
identify $q$, the central label and the mixing weight for either orientation: the only
other description reverses the reference order and replaces $p$ by $1-p$. No joint
position counts or pairwise comparison probabilities are used.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up a positive probability distribution on a
finite space. Recovery of a three-item inversion-weighted ranking model from position marginals
under random reversal is proved here. -/
theorem reversed_mallows_position_inverse (q Q p P : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hQ : Q ∈ Ioo (0 : ℝ) 1) (a b c A B C : Fin 3) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (AB : A ≠ B) (BC : B ≠ C) (AC : A ≠ C) :
    let bins := fun (r t : ℝ) (a b c i : Fin 3) =>
      let tbl : Fin 6 → (Fin 3 × Fin 3 × Fin 3) :=
        ![(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]
      let w : Fin 6 → ℝ := ![1,r,r,r^2,r^2,r^3]; let z := ∑ j,w j
      ((∑ j,w j*(if (tbl j).2.1=i then 1 else 0))/z,
       (∑ j,w j*(t*(if (tbl j).1=i then 1 else 0)+(1-t)*(if (tbl j).2.2=i then 1 else 0)))/z)
    (∀ i,bins q p a b c i=bins Q P A B C i) ↔ q=Q ∧ b=B ∧
      ((a=A ∧ c=C ∧ p=P) ∨ (a=C ∧ c=A ∧ p=1-P)) := by
  classical
  intro bins
  let mid := fun r : ℝ => (1-r+r^2)/(1+r+r^2)
  let low := fun r : ℝ => r/(1+r+r^2)
  let first := fun r t : ℝ => (t+(1-t)*r^2)/(1+r+r^2)
  have formula r t (a b c : Fin 3) (p : 0<r) (ab : a≠b) (bc : b≠c) (ac : a≠c) :
      bins r t a b c a=(low r,first r t) ∧ bins r t a b c b=(mid r,low r) ∧
        bins r t a b c c=(low r,first r (1-t)) := by
    have z : 0<1+r+r+r^2+r^2+r^3 := by positivity
    dsimp only [bins,low,mid,first]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
      ab,bc,ac,ab.symm,bc.symm,ac.symm,ite_true,ite_false,add_zero,zero_add,mul_zero,
      mul_one,one_mul,Prod.mk.injEq,sub_sub_cancel]
    repeat' constructor
    all_goals field_simp; ring
  have labels (a b c : Fin 3) (ab : a≠b) (bc : b≠c) (ac : a≠c) (i : Fin 3) :
      i=a ∨ i=b ∨ i=c := by omega
  have pD r (h : r∈Ioo (0:ℝ) 1) : 0<1+r+r^2 := by have := h.1; positivity
  have diff r (h : r∈Ioo (0:ℝ) 1) : low r<mid r := by
    apply (div_lt_div_iff_of_pos_right (pD _ h)).mpr
    nlinarith only [sq_pos_of_pos (sub_pos.mpr h.2)]
  have unique r (h : r∈Ioo (0:ℝ) 1) x y : first r x=first r y → x=y := by
    intro eq; have z := (div_left_inj₀ (pD _ h).ne').mp eq
    have u : (x-y)*(1-r^2)=0 := by linear_combination z
    exact sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right (by
      nlinarith only [mul_pos (sub_pos.mpr h.2) (add_pos one_pos h.1)]))
  obtain ⟨fa,fb,fc⟩ := formula q p _ _ _ hq.1 ab bc ac
  obtain ⟨FA,FB,FC⟩ := formula Q P _ _ _ hQ.1 AB BC AC
  constructor
  · intro obs
    have top i (n : i≠b) : (bins q p a b c i).1<(bins q p a b c b).1 := by
      rcases labels a b c ab bc ac i with rfl|rfl|rfl <;>
        first | contradiction | rw [fa,fb]; exact diff q hq | rw [fc,fb]; exact diff q hq
    have Top i (n : i≠B) : (bins Q P A B C i).1<(bins Q P A B C B).1 := by
      rcases labels A B C AB BC AC i with rfl|rfl|rfl <;>
        first | contradiction | rw [FA,FB]; exact diff Q hQ | rw [FC,FB]; exact diff Q hQ
    have bB : b=B := by
      by_contra ne; have l := top B (Ne.symm ne); rw [obs,obs] at l; exact (Top b ne).not_gt l
    subst B; have qm := congrArg Prod.fst (obs b); rw [fb,FB] at qm
    change mid q=mid Q at qm
    have z := (div_eq_div_iff (pD _ hq).ne' (pD _ hQ).ne').mp qm
    have e : (q-Q)*(1-q*Q)=0 := by linear_combination -z/2
    have small : q*Q<1 := by nlinarith only [mul_lt_mul_of_pos_right hq.2 hQ.1,hQ.2]
    have qq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_pos.mpr small).ne'); subst Q
    refine ⟨rfl,rfl,?_⟩
    rcases labels A b C AB BC AC a with h|h|h
    · subst A; have eq := congrArg Prod.snd (obs a); rw [fa,FA] at eq
      have cc : c=C := by rcases labels a b C AB BC AC c with f|f|f <;> tauto
      exact Or.inl ⟨rfl,cc,unique _ hq _ _ eq⟩
    · exact False.elim (ab h)
    · subst C; have eq := congrArg Prod.snd (obs a); rw [fa,FC] at eq
      have ca : c=A := by rcases labels A b a AB BC AC c with f|f|f <;> tauto
      exact Or.inr ⟨rfl,ca,unique _ hq _ _ eq⟩
  · rintro ⟨rfl,rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,r⟩⟩; · exact fun _ => rfl
    intro i; rcases labels a b c ab bc ac i with rfl|rfl|rfl
    · rw [fa,FC,r]
    · rw [fb,FB]
    · rw [fc,FA,r,sub_sub_cancel]

end MathlibExt.Probability
