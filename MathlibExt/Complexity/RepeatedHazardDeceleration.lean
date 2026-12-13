/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset Filter Topology
open scoped BigOperators

/-- **An exponential mixture hazard can slow and steepen arbitrarily often.**
For any number of transitions choose positive weights on consecutive integer rates.
At equally spaced ages the mixture hazard decreases at speed less than one sixteenth,
while at every intervening midpoint its speed exceeds one eighth. A monotone hazard
therefore need not have one dominant transition in its rate of decline.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up finite probability spaces. The
alternating hazard-slope construction for exponential mixtures is proved here. -/
theorem repeated_hazard_deceleration (n : ℕ) :
    let R := fun i : Fin (n+1) => ((n:ℝ)+1)-(i.val:ℝ)
    ∃ (p : Fin (n+1) → ℝ) (T : ℝ),0<T ∧ (∀ i,0<p i) ∧ (∑ i,p i)=1 ∧
      let W := fun t i => p i*exp (-R i*t)
      let H := fun t => (∑ i,W t i*R i)/(∑ i,W t i)
      (∀ j : Fin (n+1),-deriv H (2*j.val*T)<1/16) ∧
        (∀ j : Fin n,1/8< -deriv H ((2*j.val+1)*T)) := by
  intro R; let I := Fin (n+1)
  let B := fun (T : ℝ) (i : I) => exp (-T*(i.val:ℝ)^2)
  let Z := fun T => ∑ i,B T i
  let p := fun T i => B T i/Z T
  have pZ T : 0<Z T := sum_pos (fun i _ => exp_pos _) univ_nonempty
  have pos T i : 0<p T i := div_pos (exp_pos _) (pZ T)
  let W := fun T t i => p T i*exp (-R i*t)
  let D := fun T t => ∑ i,W T t i
  let A := fun T t => ∑ i,W T t i*R i
  let C := fun T t => ∑ i,W T t i*(R i)^2
  let H := fun T t => A T t/D T t
  have den T t : 0<D T t := sum_pos (fun i _ => mul_pos (pos T i) (exp_pos _)) univ_nonempty
  have derivH T t : -deriv (H T) t=C T t/D T t-(H T t)^2 := by
    have dw i : HasDerivAt (fun t => W T t i) (W T t i*(-R i)) t := by
      have h := (((hasDerivAt_id t).const_mul (-R i)).exp).const_mul (p T i)
      convert h using 1
      all_goals dsimp only [W,id_eq]
      ring
    have da : HasDerivAt (A T) (-C T t) t := by
      convert HasDerivAt.fun_sum (u := univ) (fun i _ => (dw i).mul_const (R i)) using 1
      rw [←sum_neg_distrib]; apply sum_congr rfl; intro i _; ring
    have dd : HasDerivAt (D T) (-A T t) t := by
      convert HasDerivAt.fun_sum (u := univ) (fun i _ => dw i) using 1
      rw [←sum_neg_distrib]; apply sum_congr rfl; intro i _; ring
    rw [show deriv (H T) t=_ from (da.div dd (den T t).ne').deriv]
    dsimp only [H]; field_simp [(den T t).ne']; ring
  have limit (j : I) (k : ℝ) (M : Finset I) (inside : ∀ i∈M,((i.val:ℝ)-j.val)*((i.val:ℝ)+j.val-k)=0)
      (outside : ∀ i∉M,0<((i.val:ℝ)-j.val)*((i.val:ℝ)+j.val-k)) (nm : M.Nonempty) :
      Tendsto (fun T => -deriv (H T) (k*T)) atTop
        (𝓝 ((∑ i∈M,(R i)^2)/(M.card:ℝ)-((∑ i∈M,R i)/(M.card:ℝ))^2)) := by
    let G := fun (T : ℝ) (i : I) => exp (-T*(((i.val:ℝ)-j.val)*((i.val:ℝ)+j.val-k)))
    have point i : Tendsto (fun T => G T i) atTop (𝓝 (if i∈M then 1 else 0)) := by
      by_cases hi : i∈M
      · simp [G,hi,inside i hi]
      · simp only [hi,ite_false]; have d := outside i hi
        simpa only [G,Function.comp_def,id_eq,neg_mul] using
          tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const d)
    let S := fun (f : I → ℝ) T => ∑ i,G T i*f i
    have total (f : I → ℝ) : Tendsto (S f) atTop (𝓝 (∑ i∈M,f i)) := by
      have h := tendsto_finsetSum (s := univ) fun i _ => (point i).mul_const (f i)
      simpa [S,ite_mul] using h
    have size : (M.card:ℝ)≠0 := by exact_mod_cast nm.card_pos.ne'
    have s0 := total (fun _ => 1); simp only [sum_const,nsmul_eq_mul,mul_one] at s0
    have ratio T i : W T (k*T) i=W T (k*T) j*G T i := by
      dsimp only [W,p,B,G,R]; field_simp [(pZ T).ne']; simp only [mul_assoc,←exp_add]; congr 1; ring
    have moments f T : (∑ i,W T (k*T) i*f i)/(D T (k*T))=S f T/S (fun _ => 1) T := by
      have num : (∑ i,W T (k*T) i*f i)=W T (k*T) j*S f T := by
        dsimp only [S]; rw [mul_sum]; apply sum_congr rfl; intro i _; rw [ratio T i]; ring
      have d : D T (k*T)=W T (k*T) j*S (fun _ => 1) T := by
        dsimp only [D,S]; simp only [mul_one]; rw [mul_sum]
        exact sum_congr rfl fun i _ => ratio T i
      rw [num,d]; exact mul_div_mul_left _ _ (mul_pos (pos T j) (exp_pos _)).ne'
    have l := ((total fun i => (R i)^2).div s0 size).sub (((total R).div s0 size).pow 2)
    apply l.congr; intro T; rw [derivH]; dsimp only [C,H,A]; rw [moments,moments]; rfl
  have slow (j : I) : ∀ᶠ T in atTop,-deriv (H T) (2*j.val*T)<1/16 := by
    have out i (hi : i∉({j} : Finset I)) : 0<((i.val:ℝ)-j.val)*((i.val:ℝ)+j.val-2*j.val) := by
      have h : (i.val:ℝ)≠j.val := by
        exact_mod_cast (show i.val≠j.val from fun e => hi (by simp [Fin.ext e]))
      nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
    have l := limit j (2*j.val) {j} (by simp) out (singleton_nonempty j)
    apply l.eventually_lt_const; simp
  have fast (j : Fin n) : ∀ᶠ T in atTop,1/8< -deriv (H T) ((2*j.val+1)*T) := by
    let a := j.castSucc; let b := j.succ
    have ne : a≠b := by intro e; have := congrArg Fin.val e; simp [a,b] at this
    have out (i : I) (hi : i∉({a,b} : Finset I)) :
        0<((i.val:ℝ)-a.val)*((i.val:ℝ)+a.val-(2*j.val+1)) := by
      have ha : i.val≠j.val := fun h => hi (by have : i=a := Fin.ext h; simp [this])
      have hb : i.val≠j.val+1 := fun h => hi (by have : i=b := Fin.ext h; simp [this])
      change 0<((i.val:ℝ)-j.val)*((i.val:ℝ)+j.val-(2*j.val+1))
      rcases lt_or_gt_of_ne ha with h|h
      · have v : (i.val:ℝ)<j.val := by exact_mod_cast h
        apply mul_pos_of_neg_of_neg <;> linarith only [v]
      · have v : (j.val:ℝ)+1<(i.val:ℝ) := by exact_mod_cast (show j.val+1 < i.val by omega)
        apply mul_pos <;> linarith only [v]
    have l := limit a (2*j.val+1) {a,b} (by
      intro i hi; simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> dsimp [a,b] <;> push_cast <;> ring) out (insert_nonempty ..)
    apply tendsto_const_nhds.eventually_lt l
    rw [sum_pair ne,sum_pair ne,card_pair ne]; dsimp [R,a,b]; push_cast; ring_nf; norm_num
  obtain ⟨T,pT,lo,hi⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and
      ((eventually_all.mpr slow).and (eventually_all.mpr fast))).exists
  refine ⟨p T,T,pT,pos T,?_,lo,hi⟩; dsimp only [p]; rw [←sum_div]; exact div_self (pZ T).ne'

end MathlibExt.Probability
