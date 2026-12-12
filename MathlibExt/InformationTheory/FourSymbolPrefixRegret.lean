/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace InformationTheory
open Finset

private theorem four_symbol_kraft_optimum (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (ord : Antitone p)
    (one : ∑ i, p i = 1) :
    let K := fun l : Fin 4 → ℕ => ∑ i, 1/(2:ℝ)^(l i)
    let cost := fun (l : Fin 4 → ℕ) (e : Equiv.Perm (Fin 4)) => ∑ i, p (e i)*(l i:ℝ)
    IsLeast {v | ∃ l e, Monotone l ∧ K l ≤ 1 ∧ cost l e = v} (min 2 (3-2*p 0-p 1)) := by
  intro K cost
  have flat : ∃ l e, Monotone l ∧ K l ≤ 1 ∧ cost l e = 2 := by
    refine ⟨fun _ => 2,Equiv.refl _,monotone_const,?_,?_⟩
    · norm_num [K,Fin.sum_univ_four]
    · simp [cost,←sum_mul,one]
  let comb : Fin 4 → ℕ := ![1,2,3,3]
  have short : ∃ l e, Monotone l ∧ K l ≤ 1 ∧ cost l e = 3-2*p 0-p 1 := by
    refine ⟨comb,Equiv.refl _,?_,?_,?_⟩
    · decide
    · norm_num [K,comb,Fin.sum_univ_four]
    · rw [Fin.sum_univ_four] at one; norm_num [cost,comb,Fin.sum_univ_four]; linarith only [one]
  refine ⟨by rcases le_total 2 (3-2*p 0-p 1) with h|h <;>
               first | (rw [min_eq_left h];exact flat) | (rw [min_eq_right h];exact short),?_⟩
  rintro _ ⟨l,e,mono,kraft,rfl⟩
  have tot : ∑ i, p (e i) = 1 := (Equiv.sum_comp e p).trans one
  by_cases a : 2 ≤ l 0
  · apply (min_le_left _ _).trans; have bd := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ l i by exact_mod_cast a.trans (mono (Fin.zero_le i)))
        (hp (e i)))
    simpa only [←sum_mul,tot,one_mul] using bd
  · have powpos (i : Fin 4) : 0 < ((2:ℝ)^(l i))⁻¹ := by positivity
    dsimp only [K] at kraft; rw [Fin.sum_univ_four] at kraft
    have l0 : l 0 = 1 := by
      by_contra wrong; have z : l 0 = 0 := by omega
      rw [z] at kraft; norm_num at kraft; linarith only [kraft,powpos 1,powpos 2,powpos 3]
    have l1 : 2 ≤ l 1 := by
      by_contra! bad; have eq : l 1=1 := by have := mono (show (0:Fin 4) ≤ 1 by decide); omega
      rw [l0,eq] at kraft; norm_num at kraft; linarith only [kraft,powpos 2,powpos 3]
    have l2 : 3 ≤ l 2 := by
      by_contra! bad; have h := mono (show (1:Fin 4) ≤ 2 by decide)
      have e1 : l 1=2 := by omega
      have e2 : l 2=2 := by omega
      rw [l0,e1,e2] at kraft; norm_num at kraft
      exact (not_le_of_gt (by positivity : 0 < (2:ℝ)^l 3)) kraft
    have mins i : comb i ≤ l i := by
      fin_cases i <;> dsimp [comb] <;> first | omega | exact l2.trans (mono (by decide))
    have z := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
      (show (comb i:ℝ) ≤ l i by exact_mod_cast mins i) (hp (e i)))
    have top i : p i ≤ p 0 := ord (Fin.zero_le i)
    have next (i : Fin 4) (hi : i ≠ 0) : p i ≤ p 1 := ord (by omega)
    have pair : p (e 0)+p (e 1) ≤ p 0+p 1 := by
      by_cases h : e 1=0
      · have ne : e 0 ≠ 0 := fun v => (by decide : (0:Fin 4) ≠ 1) (e.injective (v.trans h.symm))
        rw [h]; linarith only [next _ ne]
      · exact add_le_add (top _) (next _ h)
    apply (min_le_right _ _).trans; change _ ≤ ∑ i,p (e i)*(l i:ℝ)
    apply le_trans _ z; rw [Fin.sum_univ_four] at tot; norm_num [comb,Fin.sum_univ_four]
    linarith only [pair,top (e 0),tot]

/-- **Exact randomized minimax regret for two four-symbol binary prefix models.**
One source is uniform. In the other, one specified symbol has mass $1-3v$ and each remaining
symbol has mass $v$, with $0<v<1/5$. The oracle optima are respectively $2$ and $1+5v$ bits.
A code designer must pick the same random Kraft-feasible binary lengths before learning the
source. Writing $B=1-5v$, the least worst excess above the appropriate oracle is
$B/(1+4B)$. Randomizing between the balanced profile and the comb favoring the heavy symbol
attains it. The converse covers every finitely supported distribution over length profiles
and every labeling, not only mixtures of these two profiles.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §10.3, (10.12) and Theorem 10.11, pp. 209–210, give a single-source binary
prefix-length optimization. The two-model randomized regret game and its sharp value are
proved here, rather than just testing optimality of the balanced code for one source.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_symbol_minimax_prefix_regret (v : ℝ) (hv : 0 < v) (hv' : v < 1 / 5) :
    let U := fun _ : Fin 4 => (1/4 : ℝ)
    let P := fun i : Fin 4 => if i=0 then 1-3*v else v
    let ok := fun l : Fin 4 → ℕ => Monotone l ∧ (∑ i, 1/(2:ℝ)^(l i)) ≤ 1
    let L := fun (p : Fin 4 → ℝ) (l : Fin 4 → ℕ) (e : Equiv.Perm (Fin 4)) =>
      ∑ i, p (e i)*(l i:ℝ)
    let B := 1-5*v
    let codeCosts := fun p => {z | ∃ l e, ok l ∧ L p l e = z}
    IsLeast (codeCosts U) 2 ∧ IsLeast (codeCosts P) (1+5*v) ∧
      IsLeast {z : ℝ | ∃ (n : ℕ) (w : Fin n → ℝ) (l : Fin n → Fin 4 → ℕ)
        (e : Fin n → Equiv.Perm (Fin 4)), (∀ j, 0 ≤ w j) ∧ (∑ j,w j) = 1 ∧
        (∀ j, ok (l j)) ∧ max (∑ j,w j*(L U (l j) (e j)-2))
          (∑ j,w j*(L P (l j) (e j)-(1+5*v))) = z} (B/(1+4*B)) := by
  classical
  intro U P ok L B codeCosts
  have equiv (p : Fin 4 → ℝ) (z : ℝ) : z ∈ codeCosts p ↔
      ∃ l e, Monotone l ∧ (∑ i, 1/(2:ℝ)^(l i)) ≤ 1 ∧ L p l e=z := by
    constructor
    · rintro ⟨l,e,⟨h,k⟩,rfl⟩; exact ⟨l,e,h,k,rfl⟩
    · rintro ⟨l,e,h,k,rfl⟩; exact ⟨l,e,⟨h,k⟩,rfl⟩
  have opt (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (ho : Antitone p) (sum : ∑ i,p i=1) :
      IsLeast (codeCosts p) (min 2 (3-2*p 0-p 1)) := by
    have h := four_symbol_kraft_optimum p hp ho sum
    exact ⟨(equiv p _).mpr h.1,fun _ x => h.2 ((equiv p _).mp x)⟩
  have pn : ∀ i, 0 ≤ P i := by intro i; dsimp only [P]; split <;> linarith
  have po : Antitone P := by
    intro i j hij
    by_cases a : i=0
    · by_cases b : j=0
      · simp only [P,a,b,ite_true,le_refl]
      · simp only [P,a,b,ite_true,ite_false]; linarith
    · have b : j ≠ 0 := by intro eq; apply a; omega
      simp only [P,a,b,ite_false,le_refl]
  have ps : ∑ i,P i=1 := by norm_num [P,Fin.sum_univ_four]; ring
  have pu := opt U (fun _ => by norm_num [U]) antitone_const (by norm_num [U,Fin.sum_univ_four])
  have pp := opt P pn po ps
  have ev : min 2 (3-2*P 0-P 1) = 1+5*v := by norm_num [P,min_def]; split <;> linarith
  have uv : min 2 (3-2*U 0-U 1) = 2 := by norm_num [U]
  rw [uv] at pu; rw [ev] at pp; refine ⟨pu,pp,?_⟩
  let mix := fun i : Fin 4 => if i=0 then (2/5:ℝ) else 1/5
  have mm := opt mix (by intro i; dsimp only [mix]; split <;> norm_num)
    (by intro i j ij; fin_cases i <;> fin_cases j <;> norm_num [mix] at *)
    (by norm_num [mix,Fin.sum_univ_four])
  have two : min 2 (3-2*mix 0-mix 1)=2 := by norm_num [mix]
  rw [two] at mm
  let a := 4*B/(1+4*B)
  have pos : 0 < B := by dsimp only [B]; linarith
  have den : 0 < 1+4*B := by linarith
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have a1 : a ≤ 1 := (div_le_one den).mpr (by linarith)
  have am : ∀ i, a*U i+(1-a)*P i = mix i := by
    intro i; dsimp only [a,U,P,mix]; split <;> field_simp [den.ne'] <;> dsimp only [B] <;> ring
  have price : 2-(a*2+(1-a)*(1+5*v)) = B/(1+4*B) := by
    dsimp only [a]; field_simp [den.ne']; dsimp only [B]; ring
  let comb : Fin 4 → ℕ := ![1,2,3,3]
  constructor
  · let w := fun i : Fin 2 => if i=0 then a else 1-a
    let l := fun i : Fin 2 => if i=0 then comb else (fun _ => 2)
    refine ⟨2,w,l,fun _ => Equiv.refl _,?_,?_,?_,?_⟩
    · intro i; dsimp only [w]; split <;> linarith
    · simp [w,Fin.sum_univ_two]
    · intro i; dsimp only [l]; split
      · exact ⟨by decide,by norm_num [comb,Fin.sum_univ_four]⟩
      · exact ⟨monotone_const,by norm_num [Fin.sum_univ_four]⟩
    · apply max_eq_iff.mpr; left; constructor <;>
        norm_num [Fin.sum_univ_two,Fin.sum_univ_four,w,l,comb,L,U,P,a] <;>
        field_simp [den.ne']; dsimp only [B]; ring_nf; exact le_rfl
  · rintro z ⟨n,w,l,e,wn,ws,good,rfl⟩
    let rU := ∑ j,w j*(L U (l j) (e j)-2)
    let rP := ∑ j,w j*(L P (l j) (e j)-(1+5*v))
    have combine j : a*L U (l j) (e j) + (1-a)*L P (l j) (e j) = L mix (l j) (e j) := by
      dsimp only [L]; rw [mul_sum,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _
      rw [←am]; ring
    have point j : B/(1+4*B) ≤ a*(L U (l j) (e j)-2)+(1-a)*(L P (l j) (e j)-(1+5*v)) := by
      have bound := mm.2 ⟨l j,e j,good j,rfl⟩; linarith only [bound,combine j,price]
    have av := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (point j) (wn j))
    simp_rw [mul_add,mul_left_comm (w _) a,mul_left_comm (w _) (1-a)] at av
    rw [←sum_mul,ws,one_mul,sum_add_distrib,←mul_sum,←mul_sum] at av
    change B/(1+4*B) ≤ a*rU+(1-a)*rP at av
    have hi := mul_le_mul_of_nonneg_left (le_max_left rU rP) a0
    have hj := mul_le_mul_of_nonneg_left (le_max_right rU rP) (sub_nonneg.mpr a1)
    change _ ≤ max rU rP; linarith only [av,hi,hj]

end InformationTheory
