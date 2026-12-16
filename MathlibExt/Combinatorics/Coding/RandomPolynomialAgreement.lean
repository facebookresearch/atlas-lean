/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# First moment for agreements with independent uniform point pairs

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §21.3.1, Lemma 21.3.2, p. 411. The lemma gives an expected-count
lower bound for polynomials matching exactly t of n independent random point pairs. Here the
ensemble mean is computed exactly and a sufficient finite range is given for the simplified
bound.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.RandomPolynomialAgreement

open Finset Polynomial
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

/-- **Mean number of matching polynomials.** Let $F$ be a finite field. For an ordered list of $n$
point pairs in $F^2$, count the polynomials of degree below $k$ whose values equal the observed
ordinates at exactly $t$ indices. Take the uniform average of this count over all lists,
including repeated points.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §21.3, Lemma 21.3.2, pp. 410–411 (random-point model). -/
noncomputable def meanCount (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k t : ℕ) : ℝ :=
  ((∑ x : Fin n → F, ∑ y : Fin n → F,
    #{u : Fin k → F | #{i | (((degreeLTEquiv F k).symm u : F[X]).eval (x i)) = y i} = t} : ℕ) : ℝ) /
      (Fintype.card F ^ n * Fintype.card F ^ n : ℝ)

omit [Field F] in
private lemma count_exact (z : Fin n → F) (t : ℕ) :
    #{y : Fin n → F | #{i | z i = y i} = t} = n.choose t * (Fintype.card F - 1)^(n-t) := by
  let hit (y : Fin n → F) := univ.filter fun i ↦ z i = y i
  let S := (univ : Finset (Fin n)).powersetCard t
  have fiber (s : Finset (Fin n)) : (univ.filter fun y ↦ hit y = s) =
      Fintype.piFinset (fun i ↦ if i ∈ s then {z i} else univ.erase (z i)) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, hit]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · simpa [hi] using ((h i).mpr hi).symm
      · simpa [hi, eq_comm] using mt (h i).mp hi
    · intro h i
      specialize h i
      by_cases hi : i ∈ s <;> simp_all [eq_comm]
  have hrewrite : (univ.filter fun y ↦ (hit y).card = t) = univ.filter (fun y ↦ hit y ∈ S) := by
    ext; simp [S]
  change (univ.filter fun y ↦ (hit y).card = t).card = _
  rw [hrewrite, ← sum_card_fiberwise_eq_card_filter univ S hit]
  calc _ = ∑ _s ∈ S, (Fintype.card F - 1)^(n-t) := by
             apply sum_congr rfl; intro s hs
             rw [fiber, Fintype.card_piFinset]
             simp only [apply_ite, card_singleton, card_erase_of_mem (mem_univ _), card_univ]
             have he : (univ.filter fun x ↦ x ∉ s) = sᶜ := by ext; simp
             rw [prod_ite]; simp [he, card_compl, (mem_powersetCard.mp hs).2]
       _ = _ := by simp [S]

/-- **Exact first moment.** Let $F$ be a finite field with $q=|F|$. The expected number of
degree-below-$k$ polynomials whose values agree with exactly $t$ ordinates in a uniform list of
$n$ point pairs in $F^2$ is $q^k\binom{n}{t}q^{-t}(1-1/q)^{\max\{n-t,0\}}$. Repetitions are
allowed; the binomial coefficient is zero if $t>n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §21.3.1, Lemma 21.3.2, p. 411. The proof gives the exact-t binomial
probability for one polynomial and counts q^k candidate polynomials to obtain its lower bound.
Here the resulting product is stated as an exact finite mean, including repeated pairs and zero
count for t>n. -/
theorem meanCount_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k t : ℕ) :
    let q : ℝ := Fintype.card F
    meanCount F n k t = q^k * n.choose t * (1/q)^t * (1-1/q)^(n-t) := by
  let q := Fintype.card F
  have hcount (x : Fin n → F) : (∑ y : Fin n → F,
      #{u : Fin k → F | #{i | (((degreeLTEquiv F k).symm u : F[X]).eval (x i)) = y i} = t}) =
      q^k * (n.choose t * (q-1)^(n-t)) := by
    simp_rw [card_filter, sum_comm (s := univ (α := Fin n → F)) (t := univ (α := Fin k → F))]
    simp_rw [← card_filter, count_exact]
    simp [q]
  unfold meanCount
  simp only [hcount, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  change ((q^n * (q^k * (n.choose t * (q-1)^(n-t))) : ℕ) : ℝ) / (q^n * q^n : ℝ) = _
  change _ = (q:ℝ)^k * n.choose t * (1/q)^t * (1-1/q)^(n-t)
  by_cases ht : t ≤ n
  · have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)
    have hq₁ : 1 ≤ q := Fintype.card_pos
    push_cast [Nat.cast_sub hq₁]
    rw [one_sub_div hq, div_pow, div_pow, one_pow]
    have hp : (q:ℝ)^t * q^(n-t) = q^n := by rw [← pow_add, Nat.add_sub_of_le ht]
    field_simp; rw [← hp]; ring
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge ht)]

private lemma binomial_lower {n t : ℕ} (ht : t ≤ n) : ((n : ℝ) / t)^t ≤ n.choose t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    by_cases hz : t = 0
    · subst t; simp
    have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hnt : (t : ℝ) ≤ n := by exact_mod_cast (by omega : t ≤ n)
    have hr : ((n : ℝ)+1)/(t+1) ≤ n/t := by rw [div_le_div_iff₀ (by positivity) ht']; linarith
    have hc : ((n:ℝ)+1) * n.choose t = ((n+1).choose (t+1) : ℝ) * (t+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n t
    push_cast; rw [pow_succ, mul_div_assoc', div_le_iff₀ (by positivity)]
    calc _ ≤ (n.choose t : ℝ) * (n+1) := mul_le_mul_of_nonneg_right
               ((pow_le_pow_left₀ (by positivity) hr _).trans (ih (by omega))) (by positivity)
         _ = _ := by linarith

private lemma one_third {q : ℝ} (hq : 1 < q) {s : ℕ} (hs : (s : ℝ) ≤ q - 1) :
    1/3 ≤ (1-1/q)^s := by
  let b := 1-1/q
  have hq' : 0 < q := by linarith
  have h₀ : 0 < b := sub_pos.mpr ((div_lt_one hq').mpr hq)
  have he : b⁻¹ - 1 = 1/(q-1) := by dsimp [b]; field_simp; ring
  have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [he, Real.log_inv] at hx
  have hm := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg s)
  have hs' : (s : ℝ) * (1/(q-1)) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; exact hs
  have hh : -1 ≤ Real.log (b^s) := by rw [Real.log_pow]; linarith
  change 1/3 ≤ b^s
  rw [← Real.exp_log (pow_pos h₀ s)]
  refine le_trans ?_ (Real.exp_le_exp.mpr hh)
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le

/-- **A finite lower estimate.** Let $F$ be a finite field with $q$ elements. If $1\le t\le n$ and
$n-t<q$, the mean number of degree-below-$k$ polynomials matching exactly $t$ ordinates in a
uniform list of $n$ point pairs in $F^2$ is at least $q^k(n/(qt))^t/3$. In particular the
estimate applies throughout $1\le t\le n\le q$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §21.3, Lemma 21.3.2, p. 411 (simplified estimate with an explicit
sufficient condition on the number of nonmatching coordinates). -/
theorem meanCount_lower (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k t : ℕ)
    (ht : 0 < t) (htn : t ≤ n) (hs : n - t < Fintype.card F) :
    let q : ℝ := Fintype.card F
    q^k * (n/(q*t))^t / 3 ≤ meanCount F n k t := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hq' : 0 < q := by linarith
  have hs' : ((n - t : ℕ) : ℝ) + 1 ≤ q := by
    dsimp [q]; exact_mod_cast (by omega : n - t + 1 ≤ Fintype.card F)
  have htail := one_third hq (s := n-t) (by linarith only [hs'])
  rw [meanCount_eq]
  change q^k * (n/(q*t))^t / 3 ≤ q^k * n.choose t * (1/q)^t * (1-1/q)^(n-t)
  have he : (n : ℝ)/(q*t) = (n/t)*(1/q) := by field_simp
  rw [he, mul_pow]
  calc _ = q^k * ((n:ℝ)/t)^t * (1/q)^t * (1/3) := by ring
       _ ≤ _ := by gcongr; exact binomial_lower htn

end MathlibExt.Combinatorics.Coding.RandomPolynomialAgreement
