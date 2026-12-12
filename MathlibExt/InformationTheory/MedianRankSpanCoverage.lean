/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace InformationTheory
open Finset

private lemma choose_increase {n i j : ℕ} (ij : i < j) (side : i + j < n) :
    n.choose i < n.choose j := by
  have inc {a : ℕ} (ha : a<n/2) : n.choose a<n.choose (a+1) := by
    have h := Nat.choose_succ_right_eq n a
    have pos : 0<n.choose a := Nat.choose_pos (by omega)
    have lt := Nat.mul_lt_mul_of_pos_left (show a+1<n-a by omega) pos
    rw [←h] at lt; exact Nat.lt_of_mul_lt_mul_right lt
  have small {a b : ℕ} (ab : a<b) (bn : b≤n/2) : n.choose a<n.choose b := by
    induction b,ab using Nat.le_induction with
    | base => exact inc (by omega)
    | succ b h ih => exact (ih (by omega)).trans (inc (by omega))
  by_cases h : j≤n/2
  · exact small ij h
  · rw [←Nat.choose_symm (show j≤n by omega)]; exact small (by omega) (by omega)

/-- **Best median coverage for a fixed span of sample ranks.**
With independent observations equally likely on either side of a median and no ties,
the number below the median has fair binomial weights. A consecutive window of $k>0$
possible ranks covers it with numerator $W(a)=\sum_{r=a}^{a+k-1}\binom nr$ and denominator
$2^n$. Among windows in $0,\ldots,n$, the complete set of optimal starts satisfies
$n\le2a+k\le n+2$. This allows two optimal windows at a tie. The statement also gives
the exact one-rank exchange and the direction of strict improvement.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.1, p. 559 (confidence intervals).
Proved here: the optimal fixed-span binomial rank window and all ties.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem median_rank_span_coverage (n k : ℕ) (hk : 0 < k) (fits : k ≤ n + 1) :
    let W := fun a : ℕ => ∑ j ∈ range k,n.choose (a+j)
    (∑ j ∈ range (n+1),n.choose j)=2^n ∧
      (∀ a, a+k ≤ n → W (a+1)+n.choose a=W a+n.choose (a+k) ∧
        (W a<W (a+1) ↔ 2*a+k<n)) ∧
      ∀ a, a+k ≤ n+1 → ((∀ b,b+k ≤ n+1 → W b≤W a) ↔ n≤2*a+k ∧ 2*a+k≤n+2) := by
  intro W
  have slide a : W (a+1)+n.choose a=W a+n.choose (a+k) := by
    dsimp only [W]; have h := sum_range_succ' (fun j => n.choose (a+j)) k
    rw [sum_range_succ] at h; simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h.symm
  have band a (h : a+k ≤ n) : (W a < W (a+1) ↔ 2*a+k<n) ∧
      (W (a+1)<W a ↔ n<2*a+k) := by
    have cut := slide a
    rcases lt_trichotomy (2*a+k) n with lo|eq|hi
    · have up := choose_increase (n:=n) (i:=a) (j:=a+k) (by omega) (by omega); omega
    · have eqc : n.choose a=n.choose (a+k) := by
        rw [←Nat.choose_symm (show a≤n by omega),show n-a=a+k by omega]
      omega
    · have down := choose_increase (n:=n) (i:=n-(a+k)) (j:=n-a) (by omega) (by omega)
      rw [Nat.choose_symm h,Nat.choose_symm (show a≤n by omega)] at down; omega
  refine ⟨Nat.sum_range_choose n,fun a h => ⟨slide a,(band a h).1⟩,?_⟩; intro a valid; constructor
  · intro best; constructor
    · by_contra! low; have up := (band a (by omega)).1.mpr low
      have no := best (a+1) (by omega); omega
    · by_contra! hi; have down := (band (a-1) (by omega)).2.mpr (by omega)
      rw [show a-1+1=a by omega] at down; have no := best (a-1) (by omega); omega
  · rintro ⟨l,r⟩ b hb; rcases le_total b a with le|le
    · have up : ∀ j,b ≤ j → j ≤ a → W b ≤ W j := by
        intro j hj; induction j,hj using Nat.le_induction with
        | base => intro; rfl
        | succ j bj ih => intro h; apply (ih (by omega)).trans (le_of_not_gt ?_)
                          rw [(band j (by omega)).2]; omega
      exact up a le le_rfl
    · induction b,le using Nat.le_induction with
      | base => rfl
      | succ j h ih =>
        apply le_trans (le_of_not_gt ?_) (ih (by omega)); rw [(band j (by omega)).1]; omega

end InformationTheory
