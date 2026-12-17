/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Multiset.Sort
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian binomials as generating functions

The Gaussian binomial coefficient counts multisets of bounded size from a range, and weakly
decreasing lists, by their sum. In power series, the Gaussian binomial in `X ^ e` with lower
index `n` agrees with the inverse of a finite `X ^ e`-Pochhammer symbol below degree `n + 1`.
-/

@[expose] public section

namespace MathlibExt

open Finset in
/-- **Gaussian binomials count multisets from a range.** Let $R$ be a commutative semiring,
$q \in R$, and $r, w$ natural numbers. The sum of $q^{z_1 + \dots + z_r}$ over the multisets
$\{z_1, \dots, z_r\}$ of $r$ elements of $\{0, \dots, w\}$ is the Gaussian binomial coefficient
$\binom{r + w}{w}_q$. -/
theorem sum_sym_pow_sum_eq_gaussBinom {R : Type*} [CommSemiring R] (q : R) (r w : ℕ) :
    ∑ z ∈ (range (w + 1)).sym r, q ^ z.1.sum = gaussBinom q (r + w) w := by
  induction r generalizing w with
  | zero =>
      rw [sym_zero, sum_singleton]
      change q ^ (0 : Multiset ℕ).sum = _
      simp
  | succ r ihr =>
    induction w with
    | zero =>
      rw [show range (0 + 1) = {0} by ext x; simp, sym_singleton, sum_singleton,
        Sym.val_replicate, Multiset.sum_replicate]
      simp
    | succ w ihw =>
      have he : (range (w + 2)).sym (r + 1) = (range (w + 1)).sym (r + 1) ∪
          ((range (w + 2)).sym r).image (Sym.cons (w + 1)) := by
        ext z
        simp only [mem_union, mem_image, mem_sym_iff, mem_range]
        constructor
        · intro hz
          by_cases hm : w + 1 ∈ z
          · obtain ⟨u, rfl⟩ := Sym.exists_cons_of_mem hm
            refine Or.inr ⟨u, ?_, rfl⟩
            intro x hx
            exact hz x (Sym.mem_cons_of_mem hx)
          · left
            intro x hx
            have := hz x hx
            have : x ≠ w + 1 := fun e => hm (e ▸ hx)
            omega
        · rintro (hz | ⟨u, hu, rfl⟩)
          · intro x hx
            have := hz x hx
            omega
          · intro x hx
            rcases Sym.mem_cons.mp hx with rfl | hx
            · omega
            · exact hu x hx
      have hd : Disjoint ((range (w + 1)).sym (r + 1))
          (((range (w + 2)).sym r).image (Sym.cons (w + 1))) := by
        apply disjoint_left.mpr
        intro z hz hz'
        obtain ⟨u, _, rfl⟩ := mem_image.mp hz'
        have := mem_range.mp (mem_sym_iff.mp hz _ (Sym.mem_cons_self _ _))
        omega
      rw [he, sum_union hd, sum_image]
      · simp only [Sym.cons, Multiset.sum_cons, pow_add, ← mul_sum, ihr, ihw]
        simpa only [pow_add, show r + (w + 1) = r + 1 + w by omega,
          show r + 1 + (w + 1) = (r + 1 + w) + 1 by omega, add_comm] using
          (gaussBinom_succ_succ q (r + 1 + w) w).symm
      · intro a _ b _ h
        exact (Sym.cons_inj_right _ _ _).mp h

open Finset in
/-- **Gaussian binomials count weakly decreasing lists from a range.** Let $R$ be a commutative
semiring, $q \in R$, and $r, w$ natural numbers. The sum of $q^{l_1 + \dots + l_r}$ over the
weakly decreasing lists $l = (l_1, \dots, l_r)$ of length $r$ with entries in
$\{0, \dots, w\}$, obtained by sorting the multisets of `sum_sym_pow_sum_eq_gaussBinom`, is the
Gaussian binomial coefficient $\binom{r + w}{w}_q$. -/
theorem sum_sort_sym_pow_sum_eq_gaussBinom {R : Type*} [CommSemiring R] (q : R) (r w : ℕ) :
    ∑ l ∈ ((range (w + 1)).sym r).image (fun z => z.1.sort (· ≥ ·)),
      q ^ l.sum = gaussBinom q (r + w) w := by
  rw [sum_image]
  · simpa only [← Multiset.sum_coe, Multiset.sort_eq] using sum_sym_pow_sum_eq_gaussBinom q r w
  · intro a _ b _ h
    apply Subtype.ext
    simpa only [Multiset.sort_eq] using congrArg (fun l : List ℕ => (↑l : Multiset ℕ)) h

open PowerSeries in
/-- **A Gaussian binomial agrees with an inverse q-Pochhammer symbol in low degree.** Let $K$ be
a field, let $e \ge 1$, $r$ and $n$ be natural numbers, and let $f \in K[[X]]$. Write
$P_Q(r) = \prod_{i < r} (1 - Q^{i+1})$ for the finite $Q$-Pochhammer symbol. Then the
coefficient of $X^n$ in $f \cdot \binom{r + n}{n}_{X^e}$ equals the coefficient of $X^n$ in
$f \cdot P_{X^e}(r)^{-1}$: the two series $\binom{r + n}{n}_{X^e}$ and $P_{X^e}(r)^{-1}$ agree
modulo $X^{n+1}$. -/
theorem coeff_mul_gaussBinom_X_pow {K : Type*} [Field K] (e r n : ℕ) (he : 1 ≤ e) (f : K⟦X⟧) :
    coeff n (f * gaussBinom (X ^ e) (r + n) n) = coeff n (f * (qPochFin (X ^ e) r)⁻¹) := by
  let I : Ideal K⟦X⟧ := Ideal.span {(X : K⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hx : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have htail : F (qPochFin (X ^ e) (r + n)) = F (qPochFin (X ^ e) n) := by
    induction r with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add, qPochFin_succ, map_mul, ih, map_sub, map_one, ← pow_mul, map_pow,
        pow_eq_zero_of_le (show n + 1 ≤ e * (i + n + 1) by nlinarith) hx, sub_zero, mul_one]
  have hg := gaussBinom_mul_qPochFin_mul_qPochFin ((X : K⟦X⟧) ^ e) (r + n) n (by omega)
  simp only [Nat.add_sub_cancel] at hg
  have hu (j : ℕ) := PowerSeries.mul_inv_cancel (qPochFin ((X : K⟦X⟧) ^ e) j)
    (by simp [qPochFin, map_prod, Nat.ne_of_gt he])
  have hgauss : F (gaussBinom (X ^ e) (r + n) n) = F ((qPochFin (X ^ e) r)⁻¹) := by
    have e := congrArg F hg
    rw [map_mul, map_mul, htail] at e
    have hn := map_mul_eq_one F (hu n)
    have hr := map_mul_eq_one F (hu r)
    apply left_inv_eq_right_inv _ hr
    apply (IsUnit.of_mul_eq_one _ hn).mul_right_cancel
    rwa [one_mul, mul_right_comm]
  have e : F (f * gaussBinom (X ^ e) (r + n) n) = F (f * (qPochFin (X ^ e) r)⁻¹) := by
    rw [map_mul, map_mul, hgauss]
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (by omega)

end MathlibExt

end
