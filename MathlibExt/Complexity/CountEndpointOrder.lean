/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Endpoint atoms decide binomial stochastic comparisons for a shaped count law.**
Fix a positive probability law on counts zero through $n$ with $n\ge0$. After dividing
each mass by its binomial multiplicity, assume the logarithms lie above every chord
of their count grid. Against any binomial reference with interior bias, the candidate's
upper tails are all no larger exactly when its zero atom is no smaller. Its upper tails
are all no smaller exactly when its all-success atom is no smaller. A pointwise comparison
at a single endpoint therefore determines an entire direction of stochastic order.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about three sampling schemes, one using
uniform Hamming layers. The endpoint test for stochastic comparison under binomial-relative log
concavity is proved here. -/
theorem count_endpoint_order (n : ℕ) (a : Fin (n + 1) → ℝ)
    (pa : ∀ i, 0 < a i) (tot : (∑ i, a i) = 1) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let b := fun i : Fin (n+1) => (n.choose i.val:ℝ)*p^i.val*(1-p)^(n-i.val)
    let z := fun i : Fin (n+1) => log (a i/(n.choose i.val:ℝ))
    let x := fun i : Fin (n+1) => (i.val:ℝ)
    let T := fun (f : Fin (n+1) → ℝ) (k : ℕ) => ∑ i : Fin (n+1) with k ≤ i.val,f i
    (∀ i j k,i<j → j<k → (x j-x i)*z k+(x k-x j)*z i≤(x k-x i)*z j) →
      ((∀ k,T a k≤T b k) ↔ (1-p)^n≤a 0) ∧ ((∀ k,T b k≤T a k) ↔ p^n≤a (Fin.last n)) := by
  classical
  intro b z x T conc
  have pc i : 0<(n.choose (i : Fin (n+1)).val:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have pb i : 0<b i := mul_pos (mul_pos (pc i) (pow_pos hp.1 _)) (pow_pos (sub_pos.mpr hp.2) _)
  have norm : (∑ i,b i)=1 := by
    dsimp only [b]; rw [Fin.sum_univ_eq_sum_range (fun i => (n.choose i:ℝ)*p^i*(1-p)^(n-i))]
    have e := add_pow p (1-p) n
    rw [add_sub_cancel,one_pow] at e; apply Eq.trans _ e.symm; apply sum_congr rfl; intro i _; ring
  let f := fun i => log (a i/b i)
  have form i : f i=z i-x i*log p-((n:ℝ)-x i)*log (1-p) := by
    have lim : i.val≤n := Nat.le_of_lt_succ i.isLt
    dsimp only [f,z,x,b]; rw [log_div (pa _).ne' (pb _).ne',log_div (pa _).ne' (pc _).ne',
      log_mul (mul_pos (pc _) (pow_pos hp.1 _)).ne' (pow_pos (sub_pos.mpr hp.2) _).ne',
      log_mul (pc _).ne' (pow_pos hp.1 _).ne',log_pow,log_pow,Nat.cast_sub lim]; ring
  have sign i : 0≤f i ↔ b i≤a i := by
    dsimp only [f]; rw [←log_one,strictMonoOn_log.le_iff_le (by norm_num : (1:ℝ)∈Set.Ioi 0)
      (div_pos (pa _) (pb _)),one_le_div (pb _)]
  have interval i j k (ij : i≤j) (jk : j≤k) (lo : b i≤a i) (hi : b k≤a k) : b j≤a j := by
    rcases ij.eq_or_lt with e|ij; · simpa [←e] using lo
    rcases jk.eq_or_lt with e|jk; · simpa [e] using hi
    apply (sign _).mp
    have conc' : (x j-x i)*f k+(x k-x j)*f i≤(x k-x i)*f j := by
      simp only [form]; nlinarith only [conc i j k ij jk]
    have one : x i<x j := Nat.cast_lt.mpr ij; have two : x j<x k := Nat.cast_lt.mpr jk
    have m1 := mul_nonneg (sub_pos.mpr one).le ((sign _).mpr hi)
    have m2 := mul_nonneg (sub_pos.mpr two).le ((sign _).mpr lo)
    exact nonneg_of_mul_nonneg_right ((add_nonneg m1 m2).trans conc') (sub_pos.mpr (one.trans two))
  let A := fun (k : ℕ) => univ.filter (fun i : Fin (n+1) => k ≤ i.val)
  have split (g : Fin (n+1) → ℝ) k : T g k+(∑ i∈(A k)ᶜ,g i)=∑ i,g i := sum_add_sum_compl _ _
  have zeroB : b 0=(1-p)^n := by simp [b]
  have lastB : b (Fin.last n)=p^n := by simp [b]
  have e0 : (A 1)ᶜ={0} := by
    ext i; simp only [mem_compl, A, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; apply Fin.ext; change i.val=0; omega
    · rintro rfl; change ¬1≤0; omega
  have en : A n={Fin.last n} := by
    ext i; simp only [A, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; apply Fin.ext; change i.val=n; omega
    · rintro rfl; rfl
  constructor
  · constructor
    · intro all; have e := split a 1; have v := split b 1; rw [e0,sum_singleton,tot] at e
      rw [e0,sum_singleton,norm] at v; rw [←zeroB]; linarith only [all 1,e,v]
    · intro low k; rw [←zeroB] at low
      by_cases h : ∀ i∈(A k)ᶜ,b i≤a i
      · have e := sum_le_sum h; linarith only [split a k,split b k,tot,norm,e]
      · push Not at h; obtain ⟨i,hi,ne⟩ := h; apply sum_le_sum; intro j hj
        apply le_of_not_gt; intro high; have ik : i.val<k := by simpa [A] using hi
        have ij : i≤j := ik.le.trans (mem_filter.mp hj).2
        exact ne.not_ge (interval 0 i j (Fin.zero_le _) ij low high.le)
  · constructor
    · intro all; have h := all n; change (∑ i∈A n,b i)≤∑ i∈A n,a i at h
      simpa only [en,sum_singleton,lastB] using h
    · intro high k; rw [←lastB] at high
      by_cases h : ∀ i∈A k,b i≤a i
      · exact sum_le_sum h
      · push Not at h; obtain ⟨i,hi,ne⟩ := h
        have left j (hj : j∈(A k)ᶜ) : a j≤b j := by
          apply le_of_not_gt; intro low; have jk : j.val<k := by simpa [A] using hj
          have ji : j ≤ i := jk.le.trans (mem_filter.mp hi).2
          exact ne.not_ge (interval j i _ ji (Fin.le_last _) low.le high)
        have e := sum_le_sum left; linarith only [split a k,split b k,tot,norm,e]

end MathlibExt.Probability
