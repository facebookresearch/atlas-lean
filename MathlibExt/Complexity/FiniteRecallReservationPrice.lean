/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter
open scoped Topology BigOperators

/-- **Full recall prices another independent observation by a single reservation level.**
From a finite score law, draw repeatedly at positive cost $c$ per draw, retaining the best
score seen and allowed to stop immediately. There is exactly one level $r$ at which the
expected excess of a draw over $r$ is $c$. The limiting optimal net value at incumbent
$x$ is $\max(x,r)$: continue below $r$ and stop above it. With at most $n$ draws left the
value deficit lies between zero and $\Pr(Z<r)^n\max(r-x,0)$. This includes constant scores
and costs large enough that $r$ lies below every score.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent coordinates of a finite
product law. T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 4, §4.1, equation (3)
and the paragraph on recall, gives the reservation level as the unique root of the
expected-excess equation, the threshold rule (continue below it, stop at or above it) and its
optimality when recall is allowed. Chapter 5, §5.3, Theorem 3 and Corollary 2, and §5.4,
Example 2, give the convergence of the finite-horizon values to the optimal value for this
problem. The geometric upper bound $\Pr(Z<r)^n\max(r-x,0)$ on the finite-horizon deficit is
proved here. -/
theorem finite_recall_reservation_price {I : Type*} [Fintype I] [Nonempty I]
    (w z : I → ℝ) (pos : ∀ i, 0 < w i) (one : (∑ i, w i) = 1) (c : ℝ) (pc : 0 < c) :
    let E := fun (g : I → ℝ) => ∑ i,w i*g i
    let excess := fun x => E (fun i => max (z i-x) 0)
    let next := fun (g : ℝ → ℝ) x => E (fun i => g (max x (z i)))-c
    let T := fun g (x : ℝ) => max x (next g x)
    let val := fun (n : ℕ) x => T^[n] id x
    ∃ r,excess r=c ∧ (∀ s,excess s=c → s=r) ∧
      let h := fun x => max x r; let rho := ∑ i with z i<r,w i
      (∀ x,T h x=h x ∧ (x<next h x ↔ x<r)) ∧ 0≤rho ∧ rho<1 ∧ ∀ x,
        Tendsto (fun n => val n x) atTop (𝓝 (h x)) ∧
        ∀ n,0≤h x-val n x ∧ h x-val n x≤rho^n*max (r-x) 0 := by
  classical
  intro E excess next T val
  obtain ⟨i,_,large⟩ := univ.exists_max_image z univ_nonempty
  have mono s t (le : s≤t) : excess t≤excess s := by
    apply sum_le_sum; intro j _
    exact mul_le_mul_of_nonneg_left (max_le_max_right _ (sub_le_sub_left le _)) (pos j).le
  have strict s t (lt : s<t) (si : s<z i) : excess t<excess s := by
    apply sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
      (max_le_max_right _ (sub_le_sub_left lt.le _)) (pos j).le)
    refine ⟨i,mem_univ _,mul_lt_mul_of_pos_left ?_ (pos i)⟩; rw [max_eq_left (sub_nonneg.mpr si.le)]
    exact max_lt (by linarith only [lt]) (sub_pos.mpr si)
  have top : excess (z i)=0 := sum_eq_zero fun j _ => by
    change w j*max (z j-z i) 0=0
    rw [max_eq_right (sub_nonpos.mpr (large j (mem_univ _))),mul_zero]
  let lo := z i-c/w i
  have bd : w i*max (z i-lo) 0=c := by
    dsimp only [lo]; rw [sub_sub_cancel,max_eq_left (div_nonneg pc.le (pos i).le)]
    field_simp [(pos i).ne']
  have left : c≤excess lo := bd ▸ single_le_sum
    (fun j (_ : j∈univ) => mul_nonneg (pos j).le (le_max_right (z j-lo) 0)) (mem_univ i)
  have cont : Continuous excess := by dsimp only [excess,E]; fun_prop
  obtain ⟨r,_,root⟩ := intermediate_value_Icc'
    (show lo≤z i by dsimp only [lo]; linarith only [div_pos pc (pos i)])
    cont.continuousOn (show c∈Set.Icc (excess (z i)) (excess lo) from ⟨top ▸ pc.le,left⟩)
  have ri : r<z i := lt_of_not_ge (fun le => by
    have v := mono _ _ le; rw [root,top] at v; exact pc.not_ge v)
  refine ⟨r,root,?_,?_⟩
  · intro s eq; rcases lt_trichotomy s r with lt|e|gt
    · exact False.elim ((strict s r lt (lt.trans ri)).ne (root.trans eq.symm))
    · exact e
    · exact False.elim ((strict r s gt ri).ne (eq.trans root.symm))
  intro h rho
  have row x : E (fun j => max x (z j))=x+excess x := by
    have e j : max x (z j)=x+max (z j-x) 0 := by
      rcases le_total x (z j) with le|le <;> simp [le,sub_nonneg]
    dsimp only [E,excess]; simp_rw [e,mul_add,sum_add_distrib,←sum_mul,one,one_mul]
  have contVal x : next h x=h x+excess (h x)-c := by
    dsimp only [next]; rw [←row]; congr 2; funext j; dsimp only [h]; exact max_right_comm ..
  have fix x : T h x=h x ∧ (x<next h x ↔ x<r) := by
    rw [contVal]; rcases lt_or_ge x r with lt|le
    · have h0 : h x=r := max_eq_right lt.le
      simp only [T,contVal,h0,root,add_sub_cancel_right,max_eq_right lt.le,lt,true_and]
    · have h0 : h x=x := max_eq_left le; have diff := mono r x le; rw [root] at diff
      have bound : x+excess x-c≤x := by linarith only [diff]
      simp [T,contVal,h0,max_eq_left bound,not_lt.mpr le,not_lt.mpr bound]
  have rn : 0≤rho := sum_nonneg fun j _ => (pos j).le
  have rs : rho<1 := by
    rw [←one]; dsimp only [rho]; rw [sum_filter]; apply sum_lt_sum
    · intro j _; split <;> first | exact le_rfl | exact (pos j).le
    · refine ⟨i,mem_univ _,?_⟩; rw [ite_eq_right (not_lt.mpr ri.le)]; exact pos i
  have power n : ∀ x,0≤h x-val n x ∧ h x-val n x≤rho^n*max (r-x) 0 := by
    induction n with
    | zero =>
      intro x; simp only [val,Function.iterate_zero_apply,id_eq,pow_zero,one_mul]
      dsimp only [h]; constructor <;> rcases le_total x r with le|le <;> simp [le,sub_nonneg]
    | succ n ih =>
      intro x; have recu : val (n+1) x=T (val n) x := by
        dsimp only [val]; rw [Function.iterate_succ_apply']
      have lower := sum_le_sum (s := univ)
        (fun j _ => mul_le_mul_of_nonneg_left (sub_nonneg.mp (ih (max x (z j))).1) (pos j).le)
      have nextle : next (val n) x≤next h x := sub_le_sub_right lower c
      have upper := max_le_max_left x nextle; change T (val n) x≤T h x at upper
      rw [(fix x).1] at upper
      rw [recu]; refine ⟨sub_nonneg.mpr upper,?_⟩
      by_cases le : r≤x
      · have eq : h x=x := max_eq_left le; rw [eq,max_eq_right (sub_nonpos.mpr le),mul_zero]
        exact sub_nonpos.mpr (le_max_left ..)
      have lt := lt_of_not_ge le; have eq := (fix x).2.mpr lt
      have v : h x=next h x := (fix x).1.symm.trans (max_eq_right eq.le)
      have gap : h x-T (val n) x≤next h x-next (val n) x := by
        rw [v]; exact sub_le_sub_left (le_max_right ..) _
      have sum : next h x-next (val n) x=∑ j,w j*(h (max x (z j))-val n (max x (z j))) := by
        dsimp only [next,E]; simp [mul_sub,sum_sub_distrib]
      have cell j : h (max x (z j))-val n (max x (z j)) ≤
          (if z j<r then rho^n*max (r-x) 0 else 0) := by
        have e := (ih (max x (z j))).2; split_ifs with jr
        · exact e.trans (mul_le_mul_of_nonneg_left
            (max_le_max_right _ (sub_le_sub_left (le_max_left ..) _)) (pow_nonneg rn _))
        · simpa [max_eq_right (sub_nonpos.mpr ((le_of_not_gt jr).trans (le_max_right ..)))] using e
      rw [sum] at gap; apply gap.trans
      calc _ ≤ ∑ j,w j*(if z j<r then rho^n*max (r-x) 0 else 0) :=
               sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cell j) (pos j).le
           _ = _ := by
               simp only [mul_ite,mul_zero,←sum_filter,←sum_mul,pow_succ]
               dsimp only [rho]; ring
  refine ⟨fix,rn,rs,?_⟩; intro x; refine ⟨?_,fun n => power n x⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one rn rs).mul_const (max (r-x) 0)
  have sqz := squeeze_zero (fun n => (power n x).1) (fun n => (power n x).2) (by simpa using lim)
  simpa using (tendsto_const_nhds (x := h x)).sub sqz

end MathlibExt.Probability
