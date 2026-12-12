/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# The Artin threshold for the ordinary triangle inequality

A two-term maximum bound by $2$ gives a bound by $2^r$ on a sum of at most $2^r$
terms. Apply this once to natural-number coefficients and again to the binomial expansion.
The loss grows only linearly in the exponent and disappears on taking roots.
-/

namespace MathlibExt.NumberTheory
open Finset Filter Topology

private lemma dyadicSum {K : Type*} [Field K] (f : K →*₀ ℝ)
    (h : ∀ x y, f (x + y) ≤ 2 * max (f x) (f y)) (B : ℝ) (hB : 0 ≤ B)
    (k : ℕ) : ∀ (n : ℕ) (v : ℕ → K), n ≤ 2^k → (∀ i < n, f (v i) ≤ B) →
      f (∑ i ∈ range n, v i) ≤ (2:ℝ)^k * B := by
  induction k with
  | zero =>
    intro n v hn hv; rcases n with _|n
    · simpa using hB
    · have : n=0 := by simpa using hn
      subst n; simpa using hv 0 (by decide)
  | succ k ih =>
    intro n v hn hv
    by_cases small : n ≤ 2^k
    · have t := ih n v small hv; rw [pow_succ]
      nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^k by positivity) hB]
    · let m := 2^k; let r := n-m
      have split : n=m+r := by dsimp [r,m]; omega
      have l := ih m v le_rfl (fun i hi ↦ hv i (by omega))
      have rle : r ≤ 2^k := by dsimp [r,m]; rw [pow_succ] at hn; omega
      have R := ih r (fun i ↦ v (m+i)) rle (fun i hi ↦ hv (m+i) (by omega))
      rw [split,Finset.sum_range_add]; exact (h _ _).trans (by rw [pow_succ]; linarith [max_le l R])

private lemma linearSum {K : Type*} [Field K] (f : K →*₀ ℝ)
    (h : ∀ x y, f (x + y) ≤ 2 * max (f x) (f y)) (B : ℝ) (hb : 0 ≤ B)
    (n : ℕ) (v : ℕ → K) (hv : ∀ i < n, f (v i) ≤ B) : f (∑ i ∈ range n, v i) ≤ 2*n*B := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  have A := dyadicSum f h B hb (Nat.log 2 n+1) n v (Nat.lt_pow_succ_log_self (by decide) n).le hv
  apply A.trans; rw [pow_succ,mul_comm ((2:ℝ)^_)]
  gcongr; exact_mod_cast Nat.pow_log_le_self 2 hn

/-- **A weak field absolute value satisfies the triangle inequality iff its Artin bound is ≤ 2.**
The Artin constant is the infimum of the admissible bounds for $f(1+x)$ when $f(x)≤1$.
The hypotheses assume multiplicativity and boundedness, not an ordinary triangle inequality.

Source: Pete L. Clark, *Algebraic Number Theory II: Valuations, Local Fields and Adeles*,
Lemma 1.5, p. 7, with the definition on p. 6,
<https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf>. -/
public theorem artin_constant_two_iff_triangle_inequality (K : Type*) [Field K]
    (f : K →*₀ ℝ) (nonneg : ∀ x, 0 ≤ f x) :
    let bounds := {C : ℝ | 0 < C ∧ ∀ x, f x ≤ 1 → f (x+1) ≤ C}
    bounds.Nonempty → ((∀ x y, f (x+y) ≤ f x+f y) ↔ sInf bounds ≤ 2) := by
  intro bounds ne
  constructor
  · intro tri; apply csInf_le (show BddBelow bounds from ⟨0,fun _ h ↦ h.1.le⟩)
    exact ⟨by norm_num,fun x hx ↦ by simpa using (tri x 1).trans (by rw [map_one]; linarith)⟩
  intro threshold
  have localBound (x : K) (hx : f x ≤ 1) : f (x+1) ≤ 2 :=
    (le_csInf ne (fun _ h ↦ h.2 x hx)).trans threshold
  have two (x y : K) : f (x+y) ≤ 2*max (f x) (f y) := by
    wlog le : f x ≤ f y generalizing x y
    · simpa only [add_comm y x,max_comm (f y)] using this y x (le_of_not_ge le)
    by_cases hy : y=0
    · subst y; simp only [add_zero,map_zero,max_eq_left (nonneg x)]; linarith [nonneg x]
    have pos := lt_of_le_of_ne (nonneg y) ((map_ne_zero f).mpr hy).symm
    have q := localBound (x/y) (by rwa [map_div₀,div_le_one pos])
    rw [max_eq_right le,show x+y=(x/y+1)*y by field_simp,map_mul]
    exact mul_le_mul_of_nonneg_right q pos.le
  have natBound (m : ℕ) : f (m : K) ≤ 2*m := by
    simpa using linearSum f two 1 zero_le_one m (fun _ ↦ 1) (by simp)
  intro x y; by_contra! bad
  have hfx := nonneg x; have hfy := nonneg y
  let A := f x+f y; let U := f (x+y)
  have hA : 0 ≤ A := add_nonneg (nonneg x) (nonneg y)
  have hU : 0 < U := hA.trans_lt bad
  have allN (n : ℕ) : U^n ≤ 4*(n+1)*A^n := by
    let t (k : ℕ) := x^k * y^(n-k) * (n.choose k : K)
    have eq : (x+y)^n = ∑ k ∈ range (n+1), t k := add_pow ..
    have terms (k : ℕ) (hk : k < n+1) : f (t k) ≤ 2*A^n := by
      have single : f x^k*f y^(n-k)*(n.choose k : ℝ) ≤ A^n := by
        dsimp [A]; rw [add_pow]
        apply single_le_sum (f := fun j ↦ f x^j*f y^(n-j)*(n.choose j : ℝ))
          (fun j _ ↦ by positivity) (mem_range.mpr hk)
      simp only [t,map_mul,map_pow]; nlinarith [mul_le_mul_of_nonneg_left (natBound (n.choose k))
        (mul_nonneg (pow_nonneg (nonneg x) k) (pow_nonneg (nonneg y) (n-k)))]
    have B := linearSum f two (2*A^n) (by positivity) (n+1) t terms
    rw [← eq,map_pow] at B; push_cast at B; dsimp [U]; linarith
  let q := A/U
  have hq : 0 ≤ q := div_nonneg hA hU.le
  have small : q < 1 := (div_lt_one hU).mpr bad
  have nlim := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
    (by rwa [Real.norm_of_nonneg hq])).tendsto_atTop_zero
  have lim : Tendsto (fun n : ℕ ↦ 4*((n:ℝ)+1)*q^n) atTop (𝓝 0) := by
    have l := (nlim.add (tendsto_pow_atTop_nhds_zero_of_lt_one hq small)).const_mul 4
    simpa [pow_one,add_mul,mul_add,mul_assoc] using l
  have lower (n : ℕ) : 1 ≤ 4*((n:ℝ)+1)*q^n := by
    dsimp [q]; rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hU _)]; simpa using allN n
  exact (not_le_of_gt zero_lt_one) (le_of_tendsto_of_tendsto' tendsto_const_nhds lim lower)

end MathlibExt.NumberTheory
