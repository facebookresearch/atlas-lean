/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Simultaneous coverage of future ranks by a sample order-statistic interval.**
In an exchangeable tie-free pooled ranking of $n$ training observations and $m$ future
ones, each set of $m$ future positions is equally likely. Take the interval between
training ranks $a$ and $a+k$, counting training ranks from one. All future observations
fit precisely when the first $a$ and the last $n-a-k+1$ pooled positions are training.
The number of favorable patterns is $\binom{k+m-1}{m}$ out of $\binom{n+m}{m}$, independent
of $a$. The simultaneous coverage strictly exceeds the $m$th power of marginal coverage
for $m\ge2$. One must not treat coverage events in the same random interval as independent.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.1, p. 559 (coverage and size of intervals).
Proved here: the pooled-rank pattern count and strict comparison with independent coverage.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem future_rank_gap_coverage (n k a : ℕ) (ha : 0 < a) (hk : 0 < k) (fit : a + k ≤ n) :
    let patterns := fun m => (range (n+m)).powersetCard m
    let covered := fun m => (patterns m).filter fun S => ∀ x ∈ S,a≤x ∧ x<a+(k-1)+m
    let P := fun m => ((covered m).card : ℝ)/(patterns m).card
    (∀ m, (covered m).card=(k-1+m).choose m ∧ (patterns m).card=(n+m).choose m) ∧
      P 0=1 ∧ (∀ m,P (m+1)=P m*((k:ℝ)+m)/(n+m+1)) ∧
      ∀ m, (k/(n+1:ℝ))^m ≤ P m ∧ ((k/(n+1:ℝ))^m=P m ↔ m≤1) := by
  classical
  intro patterns covered P
  have card m : (covered m).card=(k-1+m).choose m := by
    have set : covered m = (Ico a (a+(k-1)+m)).powersetCard m := by
      ext T; simp only [covered,patterns,mem_filter,mem_powersetCard]
      constructor
      · rintro ⟨⟨_,size⟩,bounds⟩; exact ⟨fun _ hx => mem_Ico.mpr (bounds _ hx),size⟩
      · rintro ⟨inside,size⟩; refine ⟨⟨?_,size⟩,fun x hx => mem_Ico.mp (inside hx)⟩
        intro x hx; apply mem_range.mpr; have h := (mem_Ico.mp (inside hx)).2; omega
    rw [set,card_powersetCard,Nat.card_Ico,show a+(k-1)+m-a=k-1+m by omega]
  have tot m : (patterns m).card=(n+m).choose m := by simp [patterns,card_powersetCard]
  have form m : P m=((k-1+m).choose m:ℝ)/(n+m).choose m := by dsimp only [P]; rw [card,tot]
  have pos m : 0<P m := by
    rw [form]; exact div_pos (by exact_mod_cast Nat.choose_pos (by omega : m≤k-1+m))
      (by exact_mod_cast Nat.choose_pos (by omega : m≤n+m))
  have stepProb m : P (m+1)=P m*((k:ℝ)+m)/(n+m+1) := by
    rw [form,form]; have A := Nat.add_one_mul_choose_eq (k-1+m) m
    have B := Nat.add_one_mul_choose_eq (n+m) m
    have a' := congrArg (fun x : ℕ => (x:ℝ)) A; have b' := congrArg (fun x : ℕ => (x:ℝ)) B
    simp only [Nat.cast_mul,Nat.cast_add_one] at a' b'
    have d0 : (0:ℝ)<(n+m).choose m := by exact_mod_cast Nat.choose_pos (by omega : m≤n+m)
    have d1 : (0:ℝ)<(n+(m+1)).choose (m+1) := by
      exact_mod_cast Nat.choose_pos (by omega : m+1≤n+(m+1))
    rw [←Nat.add_assoc] at d1 ⊢; rw [←Nat.add_assoc]; field_simp [d0.ne',d1.ne']
    have ka : ((k-1+m:ℕ):ℝ)+1=(k:ℝ)+m := by exact_mod_cast (show k-1+m+1=k+m by omega)
    have na : ((n+m:ℕ):ℝ)+1=(n:ℝ)+m+1 := by push_cast; ring
    rw [ka] at a'; rw [na] at b'
    apply mul_right_cancel₀ (by positivity : (m:ℝ)+1≠0)
    linear_combination ((n:ℝ)+m+1)*((n+m).choose m:ℝ)*a'.symm -
      ((k:ℝ)+m)*((k-1+m).choose m:ℝ)*b'.symm
  let c : ℝ := k/(n+1:ℝ)
  have cp : 0<c := div_pos (by exact_mod_cast hk) (by positivity)
  have zero : P 0=1 := by simp [form]
  have one : P 1=c := by rw [stepProb 0,zero]; simp [c]
  refine ⟨fun m => ⟨card m,tot m⟩,zero,stepProb,?_⟩; intro m
  change c^m ≤ P m ∧ (c^m=P m ↔ m≤1)
  induction m with
  | zero => simp [zero]
  | succ m ih =>
    cases m with
    | zero => simp [one]
    | succ j =>
      have slope : c < ((k:ℝ)+(j+1))/((n:ℝ)+(j+1)+1) := by
        apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
        have bound : (k:ℝ)<n+1 := by exact_mod_cast (show k<n+1 by omega)
        nlinarith only [mul_pos (sub_pos.mpr bound) (show 0<(j:ℝ)+1 by positivity)]
      have strict : c^(j+1+1)<P (j+1+1) := by
        rw [pow_succ,stepProb]; push_cast; rw [mul_div_assoc]; exact
          (mul_le_mul_of_nonneg_right ih.1 cp.le).trans_lt (mul_lt_mul_of_pos_left slope (pos _))
      exact ⟨strict.le,by simp [strict.ne]⟩

end InformationTheory
