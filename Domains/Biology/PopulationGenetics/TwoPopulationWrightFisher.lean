/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin

/-!
# Neutral Wright–Fisher drift in two populations with mutation and migration

Two populations `X` and `Y` split from a common ancestral population; generation `t` counts the
generations since the split, and in generation `t` the populations have `MX t` and `MY t` gene
copies. At one biallelic site, each gene copy of generation `t + 1` of `X` copies a parent drawn
uniformly from `X` with probability `1 - mX t` and from `Y` with probability `mX t`, independently
of the other gene copies, and then mutates from the ancestral to the derived allele with
probability `u` or from the derived to the ancestral allele with probability `v`; the gene copies
of `Y` do the same with `mY t`. No gene copy has a parent outside `X` and `Y`, and there is no
selection. So, given the derived-allele counts `(a, b)` of generation `t`, the counts of
generation `t + 1` are independent binomials `Bin(MX (t + 1), f ((1 - mX t) x + mX t y))` and
`Bin(MY (t + 1), f ((1 - mY t) y + mY t x))`, where `x = a / MX t`, `y = b / MY t` and
`f z = (1 - v) z + u (1 - z)`.

Whatever the population sizes and migration rates, the expected derived-allele frequencies
follow the deterministic recursion of mutation and migration, so populations whose expected
frequencies agree at the split keep equal expected frequencies.

## Main definitions

* `law`: the joint law of the two derived-allele counts in generation `t`, from an initial joint
  law `μ₀` at the split.

## Main results

* `sum_law`: when `μ₀` has total mass `1`, so has the law of every generation.
* `sum_law_succ_mul_freq`: when `μ₀` has total mass `1`, the expected frequency of the derived
  allele in `X` in generation `t + 1` is `u + (1 - u - v) ((1 - mX t) x̄ + mX t ȳ)` if
  `MX (t + 1) ≠ 0`, and that in `Y` is `u + (1 - u - v) ((1 - mY t) ȳ + mY t x̄)` if
  `MY (t + 1) ≠ 0`, where `x̄` and `ȳ` are the expected frequencies in `X` and `Y` in
  generation `t`.
* `sum_law_mul_freq_eq`: when `μ₀` has total mass `1`, gives equal expected frequencies in `X`
  and `Y`, and every generation after the split has gene copies in both populations, the
  expected frequencies in `X` and `Y` are equal in every generation.

## Design

The law is a real-valued function on pairs of counts, as in `WrightFisherChain`; the binomial
weights are Mathlib's Bernstein polynomials, `(bernsteinPolynomial ℝ M j).eval p =
M.choose j * p ^ j * (1 - p) ^ (M - j)`. The results are finite-sum identities and hold for all
real parameters; the model is a probability law for rates in `[0, 1]` and a nonnegative `μ₀`.
Population sizes count gene copies (`M = 2N` for `N` diploid individuals), and time counts
generations.

## References

* W. J. Ewens, *Mathematical Population Genetics I*, 2nd ed., Springer (2004), Chapter 3, for
  the Wright–Fisher model of binomial sampling with mutation; here it runs in two populations
  with migration between them and sizes that change from one generation to the next.
-/

@[expose] public section

open Finset Polynomial

namespace Domains.Biology.PopulationGenetics.TwoPopulationWrightFisher

/-- **Two-population Wright–Fisher law with mutation and migration.**
For rates `mX t`, `mY t`, `u`, `v` in `[0, 1]` and a probability law `μ₀` of the counts at the
split, `law MX MY mX mY u v μ₀ t (a, b)` is the probability that, in generation `t` after the
split, `a` of the `MX t` gene copies of `X` and `b` of the `MY t` gene copies of `Y` carry the
derived allele. Each gene copy of generation `t + 1` of `X` copies a parent drawn uniformly from
`X` with probability `1 - mX t` and from `Y` with probability `mX t`, independently, and then
mutates from the ancestral to the derived allele with probability `u` and from the derived to the
ancestral allele with probability `v`; likewise in `Y` with `mY t`. Given counts `(a, b)` in
generation `t`, the counts in generation `t + 1` are independent with laws
`Bin(MX (t + 1), f ((1 - mX t) x + mX t y))` and `Bin(MY (t + 1), f ((1 - mY t) y + mY t x))`,
where `x = a / MX t`, `y = b / MY t` and `f z = (1 - v) z + u (1 - z)`; the binomial weights are
`(bernsteinPolynomial ℝ M j).eval p`. Frequencies follow Lean's convention `a / 0 = 0`, so a
population with no gene copies in generation `t` has frequency `0` there. This is the
Wright–Fisher model of binomial sampling with mutation
(Ewens, *Mathematical Population Genetics I*, 2nd ed., Springer (2004), Chapter 3), run in two
populations with migration between them and sizes that change over time. -/
noncomputable def law (MX MY : ℕ → ℕ) (mX mY : ℕ → ℝ) (u v : ℝ)
    (μ₀ : Fin (MX 0 + 1) × Fin (MY 0 + 1) → ℝ) :
    (t : ℕ) → Fin (MX t + 1) × Fin (MY t + 1) → ℝ
  | 0 => μ₀
  | t + 1 => fun q' ↦ ∑ q : Fin (MX t + 1) × Fin (MY t + 1),
      law MX MY mX mY u v μ₀ t q *
        (bernsteinPolynomial ℝ (MX (t + 1)) q'.1).eval
          ((1 - v) * ((1 - mX t) * (q.1 / MX t) + mX t * (q.2 / MY t)) +
            u * (1 - ((1 - mX t) * (q.1 / MX t) + mX t * (q.2 / MY t)))) *
        (bernsteinPolynomial ℝ (MY (t + 1)) q'.2).eval
          ((1 - v) * ((1 - mY t) * (q.2 / MY t) + mY t * (q.1 / MX t)) +
            u * (1 - ((1 - mY t) * (q.2 / MY t) + mY t * (q.1 / MX t))))

/-- The binomial weights sum to `1`. -/
private lemma sum_eval_bernsteinPolynomial (M : ℕ) (p : ℝ) :
    ∑ j : Fin (M + 1), (bernsteinPolynomial ℝ M j).eval p = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (bernsteinPolynomial ℝ M j).eval p)]
  simpa [eval_finsetSum] using congrArg (eval p) (bernsteinPolynomial.sum ℝ M)

/-- The binomial mean is `M p`. -/
private lemma sum_eval_bernsteinPolynomial_mul (M : ℕ) (p : ℝ) :
    ∑ j : Fin (M + 1), (bernsteinPolynomial ℝ M j).eval p * j = M * p := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (bernsteinPolynomial ℝ M j).eval p * j)]
  have h := congrArg (eval p) (bernsteinPolynomial.sum_smul ℝ M)
  simp only [eval_finsetSum, nsmul_eq_mul, eval_mul, eval_natCast, eval_X] at h
  rw [← h]
  exact sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The binomial mean frequency is `p`. -/
private lemma sum_eval_bernsteinPolynomial_mul_div {M : ℕ} (hM : M ≠ 0) (p : ℝ) :
    ∑ j : Fin (M + 1), (bernsteinPolynomial ℝ M j).eval p * (j / M) = p := by
  simp_rw [mul_div_assoc', ← sum_div, sum_eval_bernsteinPolynomial_mul]
  exact mul_div_cancel_left₀ p (Nat.cast_ne_zero.mpr hM)

/-- Summing a product weight over pairs factorizes. -/
private lemma sum_prod_mul_mul {A B : ℕ} (F : Fin (A + 1) → ℝ) (G : Fin (B + 1) → ℝ) :
    ∑ q : Fin (A + 1) × Fin (B + 1), F q.1 * G q.2 = (∑ a, F a) * ∑ b, G b := by
  rw [Fintype.sum_prod_type, sum_mul_sum]

/-- The binomial success probability of `X` in generation `t + 1`, given counts `q`. -/
private noncomputable def parentX (MX MY : ℕ → ℕ) (mX : ℕ → ℝ) (u v : ℝ) (t : ℕ)
    (q : Fin (MX t + 1) × Fin (MY t + 1)) : ℝ :=
  (1 - v) * ((1 - mX t) * (q.1 / MX t) + mX t * (q.2 / MY t)) +
    u * (1 - ((1 - mX t) * (q.1 / MX t) + mX t * (q.2 / MY t)))

/-- The binomial success probability of `Y` in generation `t + 1`, given counts `q`. -/
private noncomputable def parentY (MX MY : ℕ → ℕ) (mY : ℕ → ℝ) (u v : ℝ) (t : ℕ)
    (q : Fin (MX t + 1) × Fin (MY t + 1)) : ℝ :=
  (1 - v) * ((1 - mY t) * (q.2 / MY t) + mY t * (q.1 / MX t)) +
    u * (1 - ((1 - mY t) * (q.2 / MY t) + mY t * (q.1 / MX t)))

variable {MX MY : ℕ → ℕ} {mX mY : ℕ → ℝ} {u v : ℝ}
  {μ₀ : Fin (MX 0 + 1) × Fin (MY 0 + 1) → ℝ}

/-- One generation of the law, against a product test function. -/
private lemma sum_law_succ_mul (t : ℕ) (F : Fin (MX (t + 1) + 1) → ℝ)
    (G : Fin (MY (t + 1) + 1) → ℝ) :
    ∑ q', law MX MY mX mY u v μ₀ (t + 1) q' * (F q'.1 * G q'.2) =
      ∑ q, law MX MY mX mY u v μ₀ t q *
        ((∑ a : Fin (MX (t + 1) + 1),
            (bernsteinPolynomial ℝ (MX (t + 1)) a).eval (parentX MX MY mX u v t q) * F a) *
          ∑ b : Fin (MY (t + 1) + 1),
            (bernsteinPolynomial ℝ (MY (t + 1)) b).eval (parentY MX MY mY u v t q) * G b) := by
  simp only [law]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by simp only [parentX, parentY]; ring

/-- The expected value of the affine mutation-migration map. -/
private lemma sum_law_mul_parentX (t : ℕ) :
    ∑ q, law MX MY mX mY u v μ₀ t q * parentX MX MY mX u v t q =
      u * ∑ q, law MX MY mX mY u v μ₀ t q + (1 - u - v) *
        ((1 - mX t) * ∑ q, law MX MY mX mY u v μ₀ t q * (q.1 / MX t) +
          mX t * ∑ q, law MX MY mX mY u v μ₀ t q * (q.2 / MY t)) := by
  simp only [parentX, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun q _ ↦ by ring

private lemma sum_law_mul_parentY (t : ℕ) :
    ∑ q, law MX MY mX mY u v μ₀ t q * parentY MX MY mY u v t q =
      u * ∑ q, law MX MY mX mY u v μ₀ t q + (1 - u - v) *
        ((1 - mY t) * ∑ q, law MX MY mX mY u v μ₀ t q * (q.2 / MY t) +
          mY t * ∑ q, law MX MY mX mY u v μ₀ t q * (q.1 / MX t)) := by
  simp only [parentY, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun q _ ↦ by ring

/-- **Total mass of the two-population Wright–Fisher law.** If the joint law `μ₀` of the
derived-allele counts at the split has total mass `1`, then so has the joint law of the counts in
every generation `t`. -/
theorem sum_law (hμ₀ : ∑ q, μ₀ q = 1) (t : ℕ) : ∑ q, law MX MY mX mY u v μ₀ t q = 1 := by
  induction t with
  | zero => exact hμ₀
  | succ t ih =>
    have h := sum_law_succ_mul (mX := mX) (mY := mY) (u := u) (v := v) (μ₀ := μ₀) t
      (fun _ ↦ 1) (fun _ ↦ 1)
    simp only [mul_one, sum_eval_bernsteinPolynomial] at h
    rw [h, ih]

/-- **Expected frequencies under two-population neutral Wright–Fisher drift.** If the joint law
`μ₀` of the derived-allele counts at the split has total mass `1`, then in generation `t + 1` the
expected derived-allele frequency in `X` is `u + (1 - u - v) ((1 - mX t) x̄ + mX t ȳ)` when
`MX (t + 1) ≠ 0`, and that in `Y` is `u + (1 - u - v) ((1 - mY t) ȳ + mY t x̄)` when
`MY (t + 1) ≠ 0`, where `x̄` and `ȳ` are the expected frequencies in `X` and `Y` in generation
`t`. Migration mixes the expected frequencies, mutation moves them as in an infinite population,
and drift leaves them unchanged, whatever the population sizes. -/
theorem sum_law_succ_mul_freq (hμ₀ : ∑ q, μ₀ q = 1) (t : ℕ) :
    (MX (t + 1) ≠ 0 →
      ∑ q, law MX MY mX mY u v μ₀ (t + 1) q * (q.1 / MX (t + 1)) =
        u + (1 - u - v) * ((1 - mX t) * ∑ q, law MX MY mX mY u v μ₀ t q * (q.1 / MX t) +
          mX t * ∑ q, law MX MY mX mY u v μ₀ t q * (q.2 / MY t))) ∧
    (MY (t + 1) ≠ 0 →
      ∑ q, law MX MY mX mY u v μ₀ (t + 1) q * (q.2 / MY (t + 1)) =
        u + (1 - u - v) * ((1 - mY t) * ∑ q, law MX MY mX mY u v μ₀ t q * (q.2 / MY t) +
          mY t * ∑ q, law MX MY mX mY u v μ₀ t q * (q.1 / MX t))) := by
  have hS := sum_law (mX := mX) (mY := mY) (u := u) (v := v) hμ₀ t
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · have h := sum_law_succ_mul (mX := mX) (mY := mY) (u := u) (v := v) (μ₀ := μ₀) t
      (fun a ↦ (a : ℝ) / MX (t + 1)) (fun _ ↦ 1)
    simp only [mul_one, sum_eval_bernsteinPolynomial,
      sum_eval_bernsteinPolynomial_mul_div hM] at h
    rw [h, sum_law_mul_parentX, hS, mul_one]
  · have h := sum_law_succ_mul (mX := mX) (mY := mY) (u := u) (v := v) (μ₀ := μ₀) t
      (fun _ ↦ 1) (fun b ↦ (b : ℝ) / MY (t + 1))
    simp only [one_mul, mul_one, sum_eval_bernsteinPolynomial,
      sum_eval_bernsteinPolynomial_mul_div hM] at h
    rw [h, sum_law_mul_parentY, hS, mul_one]

/-- **Neutral drift preserves equal expected frequencies.** In the two-population Wright–Fisher
model with mutation and migration, suppose the joint law `μ₀` of the derived-allele counts at the
split has total mass `1` and gives equal expected derived-allele frequencies in `X` and `Y`, as
when both populations are founded from one ancestral population, and every generation after the
split has gene copies in both populations (`MX (t + 1) ≠ 0` and `MY (t + 1) ≠ 0`). Then the
expected frequencies in `X` and `Y` are equal in every generation `t`, whatever the population
sizes `MX`, `MY` and the migration rates `mX`, `mY` between the two populations. -/
theorem sum_law_mul_freq_eq (hμ₀ : ∑ q, μ₀ q = 1)
    (hmean : ∑ q, μ₀ q * (q.1 / MX 0) = ∑ q, μ₀ q * (q.2 / MY 0))
    (hMX : ∀ t, MX (t + 1) ≠ 0) (hMY : ∀ t, MY (t + 1) ≠ 0) (t : ℕ) :
    ∑ q, law MX MY mX mY u v μ₀ t q * (q.1 / MX t) =
      ∑ q, law MX MY mX mY u v μ₀ t q * (q.2 / MY t) := by
  induction t with
  | zero => exact hmean
  | succ t ih =>
    obtain ⟨hX, hY⟩ := sum_law_succ_mul_freq (mX := mX) (mY := mY) (u := u) (v := v) hμ₀ t
    rw [hX (hMX t), hY (hMY t), ih]
    ring

end Domains.Biology.PopulationGenetics.TwoPopulationWrightFisher
