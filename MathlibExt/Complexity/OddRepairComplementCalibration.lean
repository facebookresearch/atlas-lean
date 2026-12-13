/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **One of two complementary triple probes always calibrates an odd-parity sign repair.**
Four independent sign errors have unknown means strictly between zero and one. If their
product is negative, reverse all four signs with probability $c$ in $(0,1]$; otherwise do
nothing. A parity reading may carry positive site gains that multiply over its support.
Even readings are unaffected. Use singleton and complementary triple means divided by
the corresponding products of gain times site mean, less one. These normalizers can also
be obtained from the six positive pair readings. At a specified site with nonzero singleton
excess $d$, its complementary triple excess $e$ gives $c=-de/(d+e)$ with $d+e>0$. At
most one site can have zero excess. Thus all four normalized singletons and the triple
excesses omitting any two distinct specified sites identify the repair chance and all site
means. A single specified triple can fail even at interior parameters, as the test shows.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, describes parity response to independent noise. The
syndrome-dependent global sign repair calibration is derived here. -/
theorem odd_repair_complement_calibration (s S : Fin 4 → ℝ) (p P : ℝ)
    (pos : ∀ i, s i ∈ Ioo (0 : ℝ) 1 ∧ S i ∈ Ioo (0 : ℝ) 1)
    (pp : p ∈ Ioc (0 : ℝ) 1) (pP : P ∈ Ioc (0 : ℝ) 1) (i j : Fin 4) (ne : i ≠ j) :
    let prod := fun s : Fin 4 → ℝ => ∏ k,s k
    let one := fun s p k => p*(prod s/(s k)^2-1)
    let three := fun s p k => p*((s k)^2/prod s-1)
    (∀ k,one s p k≠0 → 0<one s p k+three s p k ∧
      p= -(one s p k*three s p k)/(one s p k+three s p k)) ∧
      (one s p i≠0 ∨ one s p j≠0) ∧
      ((∀ k,one s p k=one S P k) ∧ three s p i=three S P i ∧ three s p j=three S P j ↔
        p=P ∧ s=S) := by
  classical
  intro prod one three
  have posProd (x : Fin 4 → ℝ) (h : ∀ k,0<x k) : 0<prod x := prod_pos fun k _ => h k
  have ps := posProd s (fun k => (pos k).1.1); have pS := posProd S (fun k => (pos k).2.1)
  have calcRate (x : Fin 4 → ℝ) (c : ℝ) (px : ∀ k,0<x k) (pc : 0<c) k (h : one x c k≠0) :
      0<one x c k+three x c k ∧ c= -(one x c k*three x c k)/(one x c k+three x c k) := by
    let z := prod x/(x k)^2; have pz : 0<z := div_pos (posProd x px) (sq_pos_of_pos (px k))
    have a : one x c k=c*(z-1) := rfl
    have b : three x c k=c*(1/z-1) := by
      dsimp only [three,z]; field_simp [(posProd x px).ne',(px k).ne']
    rw [a] at h; have neq : z-1≠0 := fun eq => h (by rw [eq,mul_zero])
    have num : (one x c k+three x c k)*z=c*(z-1)^2 := by rw [a,b]; field_simp [pz.ne']; ring
    have pr : 0<one x c k+three x c k := pos_of_mul_pos_left
      (num ▸ mul_pos pc (sq_pos_of_ne_zero neq)) pz.le
    refine ⟨pr,(eq_div_iff pr.ne').mpr ?_⟩; rw [a,b]; field_simp [pz.ne']; ring
  have zero k (h : one s p k=0) : prod s=(s k)^2 := by
    dsimp only [one] at h; have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pp.1.ne')
    exact (div_eq_iff (sq_pos_of_pos (pos k).1.1).ne').mp e |>.trans (one_mul _)
  have live : one s p i≠0 ∨ one s p j≠0 := by
    by_contra! both; have a := zero i both.1; have b := zero j both.2
    have small (x y z w : ℝ) (px : 0<x) (py : 0<y) (pz : z ∈ Ioo (0:ℝ) 1) (pw : w ∈ Ioo (0:ℝ) 1) :
        x*y*z*w<x*y := by
      have l : z*w<1 := (mul_lt_mul_of_pos_left pw.2 pz.1).trans_le (by simpa using pz.2.le)
      nlinarith only [mul_pos (mul_pos px py) (sub_pos.mpr l)]
    have eq := (pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn (pos i).1.1.le (pos j).1.1.le
      (a.symm.trans b)
    have f : prod s<s i*s j := by
      change (∏ k,s k)<s i*s j; rw [Fin.prod_univ_four]
      fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · change s 0*s 1*s 2*s 3<s 0*s 1
        exact lt_of_eq_of_lt (by ring) (small (s 0) (s 1) (s 2) (s 3)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · change s 0*s 1*s 2*s 3<s 0*s 2
        exact lt_of_eq_of_lt (by ring) (small (s 0) (s 2) (s 1) (s 3)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · change s 0*s 1*s 2*s 3<s 0*s 3
        exact lt_of_eq_of_lt (by ring) (small (s 0) (s 3) (s 1) (s 2)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · change s 0*s 1*s 2*s 3<s 1*s 0
        exact lt_of_eq_of_lt (by ring) (small (s 1) (s 0) (s 2) (s 3)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · exact (ne rfl).elim
      · change s 0*s 1*s 2*s 3<s 1*s 2
        exact lt_of_eq_of_lt (by ring) (small (s 1) (s 2) (s 0) (s 3)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · change s 0*s 1*s 2*s 3<s 1*s 3
        exact lt_of_eq_of_lt (by ring) (small (s 1) (s 3) (s 0) (s 2)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · change s 0*s 1*s 2*s 3<s 2*s 0
        exact lt_of_eq_of_lt (by ring) (small (s 2) (s 0) (s 1) (s 3)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · change s 0*s 1*s 2*s 3<s 2*s 1
        exact lt_of_eq_of_lt (by ring) (small (s 2) (s 1) (s 0) (s 3)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · exact (ne rfl).elim
      · change s 0*s 1*s 2*s 3<s 2*s 3
        exact lt_of_eq_of_lt (by ring) (small (s 2) (s 3) (s 0) (s 1)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · change s 0*s 1*s 2*s 3<s 3*s 0
        exact lt_of_eq_of_lt (by ring) (small (s 3) (s 0) (s 1) (s 2)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · change s 0*s 1*s 2*s 3<s 3*s 1
        exact lt_of_eq_of_lt (by ring) (small (s 3) (s 1) (s 0) (s 2)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · change s 0*s 1*s 2*s 3<s 3*s 2
        exact lt_of_eq_of_lt (by ring) (small (s 3) (s 2) (s 0) (s 1)
          (pos _).1.1 (pos _).1.1 (pos _).1 (pos _).1)
      · exact (ne rfl).elim
    rw [eq,←pow_two,←b] at f; exact f.false
  refine ⟨calcRate s p (fun k => (pos k).1.1) pp.1,live,?_⟩; constructor
  · rintro ⟨h,hi,hj⟩
    have get k (l : one s p k≠0) (t : three s p k=three S P k) : p=P := by
      have l' : one S P k≠0 := h k ▸ l
      have a := (calcRate s p (fun k => (pos k).1.1) pp.1 k l).2
      have b := (calcRate S P (fun k => (pos k).2.1) pP.1 k l').2
      rw [h k,t] at a; exact a.trans b.symm
    have eq : p=P := live.elim (fun z => get i z hi) (fun z => get j z hj)
    subst P; have ratio k : prod s*(S k)^2=prod S*(s k)^2 := by
      have a := h k; dsimp only [one] at a
      have e := sub_left_inj.mp (mul_left_cancel₀ pp.1.ne' a)
      exact (div_eq_div_iff (sq_pos_of_pos (pos k).1.1).ne' (sq_pos_of_pos (pos k).2.1).ne').mp e
    have all := prod_congr (s₁:=univ) rfl fun k _ => ratio k
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Finset.prod_pow] at all
    change (prod s)^4*(prod S)^2=(prod S)^4*(prod s)^2 at all
    have sq : (prod s)^2=(prod S)^2 := by
      apply mul_right_cancel₀ (mul_pos (sq_pos_of_pos ps) (sq_pos_of_pos pS)).ne'
      linear_combination all
    have eq := (pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn ps.le pS.le sq
    refine ⟨rfl,funext fun k => ?_⟩
    have h := ratio k; rw [←eq] at h
    exact (pow_left_strictMonoOn₀ (by decide : 2≠0)).injOn (pos k).1.1.le (pos k).2.1.le
      (mul_left_cancel₀ ps.ne' h.symm)
  · rintro ⟨rfl,rfl⟩; exact ⟨fun _ => rfl,rfl,rfl⟩

end MathlibExt.Probability
