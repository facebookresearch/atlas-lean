/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **Log-optimal state allocations when unused capital can remain in cash.**
State $i$ occurs with positive probability $p_i$. One unit assigned to state $i$ pays
$o_i>0$ there and zero elsewhere, while one cash unit pays one everywhere. Suppose a
positive cash level $c$ and allocations $b_i=\max(0,p_i-c/o_i)$ exhaust the unit budget.
This portfolio maximizes expected log payoff among nonnegative unit-budget portfolios
with positive state payoffs. The regret splits into positive logarithmic slack for payoff
mismatch and a linear penalty for spending on inactive states. Another portfolio ties
exactly if its state payoffs agree everywhere; the portfolio representation need not be unique.

Source: J. L. Kelly Jr., *A New Interpretation of Information Rate*, Bell System Technical
Journal 35(4) (1956), 917–926, pp. 923–925 (odds with a house cut), for the allocation and its
optimality. Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of August 16, 2024, §2.2, pp. 24–25 (logarithm inequality for divergence).
Proved here: the exact regret.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem log_growth_cash_reserve {I : Type*} [Fintype I] (p o : I → ℝ) (c : ℝ)
    (hc : 0 < c) (hp : ∀ i, 0 < p i) (ho : ∀ i, 0 < o i) (pm : ∑ i, p i = 1)
    (budget : c + (∑ i, max 0 (p i - c / o i)) = 1) :
    let b := fun i => max 0 (p i-c/o i)
    let T := fun i => c+o i*b i
    let G := fun (d : ℝ) (a : I → ℝ) => ∑ i,p i*log (d+o i*a i)
    let ok := fun (d : ℝ) (a : I → ℝ) => 0≤d ∧ (∀ i,0≤a i ∧ 0<d+o i*a i) ∧ d+(∑ i,a i)=1
    IsGreatest {z | ∃ d a,ok d a ∧ G d a=z} (G c b) ∧ ∀ d a, ok d a →
      (let r := fun i => (d+o i*a i)/T i
       G c b-G d a = (∑ i,p i*(r i-1-log (r i)))+(∑ i,a i*(1-p i*o i/T i))) ∧
      (G d a=G c b ↔ ∀ i,d+o i*a i=T i) := by
  intro b T G ok
  have tp i : 0<T i := add_pos_of_pos_of_nonneg hc (mul_nonneg (ho i).le (le_max_left _ _))
  let u := fun i => p i*o i/T i
  have cell i : u i ≤ 1 ∧ u i*b i=b i := by
    by_cases h : p i ≤ c/o i
    · have z : b i=0 := max_eq_left (sub_nonpos.mpr h)
      have e : T i=c := by simp [T,z]
      simp only [u,e,z,mul_zero,and_true]; exact (div_le_one hc).mpr ((le_div_iff₀ (ho i)).mp h)
    · have z : b i=p i-c/o i := max_eq_right (sub_nonneg.mpr (le_of_not_ge h))
      have e : T i=p i*o i := by dsimp only [T]; rw [z]; field_simp [(ho i).ne']; ring
      have one : u i=1 := by dsimp only [u]; rw [e,div_self (mul_pos (hp i) (ho i)).ne']
      simp [one]
  have total (d : ℝ) (a : I → ℝ) : (∑ i,p i*((d+o i*a i)/T i)) =
      d*(∑ i,p i/T i)+(∑ i,u i*a i) := by
    rw [mul_sum,←sum_add_distrib]; exact sum_congr rfl fun i _ => by dsimp [u]; ring
  have cash : (∑ i,p i/T i)=1 := by
    have id := total c b; change (∑ i,p i*(T i/T i))=_ at id
    simp only [div_self (tp _).ne',mul_one,pm,fun i => (cell i).2] at id
    change c+(∑ i,b i)=1 at budget
    have zero : c*((∑ i,p i/T i)-1)=0 := by linarith only [id,budget]
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hc.ne')
  have good : ok c b := ⟨hc.le,fun i => ⟨le_max_left _ _,tp i⟩,budget⟩
  have cert d a (h : ok d a) :
      (let r := fun i => (d+o i*a i)/T i
       G c b-G d a=(∑ i,p i*(r i-1-log (r i)))+(∑ i,a i*(1-u i))) ∧
      G d a ≤ G c b ∧ (G d a=G c b ↔ ∀ i,d+o i*a i=T i) := by
    let r := fun i => (d+o i*a i)/T i
    have rp i : 0 < r i := div_pos (h.2.1 i).2 (tp i)
    have norm := total d a; rw [cash,mul_one] at norm
    have pen : (∑ i,a i*(1-u i))=1-(∑ i,p i*r i) := by
      change (∑ i,p i*r i)=_ at norm
      simp_rw [mul_sub,mul_one,mul_comm (a _) (u _),sum_sub_distrib]; linarith only [norm,h.2.2]
    have point i : p i*(r i-1-log (r i))=p i*r i-p i+(p i*log (T i)-p i*log (d+o i*a i)) := by
      dsimp [r]; rw [log_div (h.2.1 i).2.ne' (tp i).ne']; ring
    have gap : G c b-G d a=(∑ i,p i*(r i-1-log (r i)))+(∑ i,a i*(1-u i)) := by
      rw [pen]; simp_rw [point,sum_add_distrib,sum_sub_distrib,pm]; dsimp only [G,T]; ring
    have nn i : 0 ≤ p i*(r i-1-log (r i)) :=
      mul_nonneg (hp i).le (sub_nonneg.mpr (log_le_sub_one_of_pos (rp i)))
    have e := sum_nonneg (s:=univ) fun i _ => nn i
    have f := sum_nonneg (s:=univ) fun i _ => mul_nonneg (h.2.1 i).1 (sub_nonneg.mpr (cell i).1)
    refine ⟨gap,by linarith only [gap,e,f],⟨?_,?_⟩⟩
    · intro tie i; have z : (∑ j,p j*(r j-1-log (r j)))=0 := by linarith only [gap,tie,e,f]
      have eq := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp z i (mem_univ _)
      by_contra ne; have diff : r i≠1 := fun le => ne ((div_eq_one_iff_eq (tp i).ne').mp le)
      exact (mul_pos (hp i) (sub_pos.mpr (log_lt_sub_one_of_pos (rp i) diff))).ne' eq
    · intro eq; dsimp only [G]; simp_rw [eq]; rfl
  refine ⟨⟨⟨c,b,good,rfl⟩,?_⟩,fun d a h => ⟨(cert d a h).1,(cert d a h).2.2⟩⟩
  rintro _ ⟨d,a,h,rfl⟩; exact (cert d a h).2.1

end InformationTheory
