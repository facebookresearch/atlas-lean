/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.LinearRecurrence

/-!
# Identity by descent in the one-dimensional stepping-stone model

## Main results

* `identityByDescent_eq` determines every bounded,
  even solution of the nearest-neighbour equations with the stated origin equation, for an
  integer `N ≥ 1` and probabilities `0 < μ ≤ 1` and `0 < ν ≤ 1`. The proof uses the two
  characteristic roots, eliminates the growing term by boundedness, and uses evenness.

Source: R. Durrett, *Probability Models for DNA Sequence Evolution*, second edition,
Springer, New York (2008), Chapter 5, Section 5.1, Theorem 5.1 and equations (5.1)–(5.6),
pp. 162–163, https://doi.org/10.1007/978-0-387-78168-6.
-/

@[expose] public section

namespace WantedExt.Biology.IdentityByDescentWanted

private theorem root_properties (q : ℝ) (hq : 0 < q) :
    let s := Real.sqrt (8 * q + 4 * q ^ 2)
    let r := (2 + 2 * q - s) / 2
    let l := (2 + 2 * q + s) / 2
    0 < r ∧ r < 1 ∧ 1 < l ∧
      r ^ 2 - (2 + 2 * q) * r + 1 = 0 ∧
      l ^ 2 - (2 + 2 * q) * l + 1 = 0 := by
  dsimp
  have hs := Real.sqrt_nonneg (8 * q + 4 * q ^ 2)
  have hsq := Real.sq_sqrt (show 0 ≤ 8 * q + 4 * q ^ 2 by positivity)
  have hsmall : Real.sqrt (8 * q + 4 * q ^ 2) < 2 + 2 * q := by
    nlinarith
  have hlarge : 2 * q < Real.sqrt (8 * q + 4 * q ^ 2) := by
    nlinarith
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> nlinarith

private theorem bounded_solution (a r l C : ℝ) (u : ℕ → ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hl : 1 < l)
    (hrootr : r ^ 2 - a * r + 1 = 0) (hrootl : l ^ 2 - a * l + 1 = 0)
    (hrec : ∀ n, u (n + 2) = -u n + a * u (n + 1))
    (hbound : ∀ n, |u n| ≤ C) : ∀ n, u n = u 0 * r ^ n := by
  let E : LinearRecurrence ℝ := ⟨2, ![-1, a]⟩
  let roots : Fin E.order → ℝ := ![l, r]
  have hinj : Function.Injective roots := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [roots, E]
    all_goals linarith
  have hroots : ∀ i, E.charPoly.IsRoot (roots i) := by
    intro i
    fin_cases i <;>
      simp [LinearRecurrence.charPoly, Polynomial.IsRoot, E, roots, Fin.sum_univ_two]
    · nlinarith [hrootl]
    · nlinarith [hrootr]
  have hsol : E.IsSolution u := by
    intro n
    simpa [E, Fin.sum_univ_two] using hrec n
  obtain ⟨c, hc, -⟩ := E.exists_unique_eq_sum_pow_of_injective hinj hroots hsol
  have hform (n : ℕ) : u n = c 0 * l ^ n + c 1 * r ^ n := by
    simpa [E, roots, Fin.sum_univ_two] using hc n
  have hgrow (n : ℕ) : |c 0| * l ^ n ≤ C + |c 1| := by
    calc
      |c 0| * l ^ n = |c 0 * l ^ n| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (show 0 ≤ l by linarith) n)]
      _ = |u n - c 1 * r ^ n| := by rw [hform]; ring_nf
      _ ≤ |u n| + |c 1 * r ^ n| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (u n) (-(c 1 * r ^ n))
      _ = |u n| + |c 1| * r ^ n := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hr n)]
      _ ≤ C + |c 1| := add_le_add (hbound n)
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr hr1.le))
  have hc0 : c 0 = 0 := by
    by_contra hne
    have hpos : 0 < |c 0| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((C + |c 1|) / |c 0|) hl
    have hlt := (div_lt_iff₀ hpos).mp hn
    nlinarith [hgrow n]
  have hzero : u 0 = c 1 := by simpa [hc0] using hform 0
  intro n
  simpa [hc0, ← hzero] using hform n

/-- Identity by descent in the symmetric nearest-neighbour stepping-stone model on `ℤ`,
ignoring two events affecting the two sampled individuals in one generation. Let `N ≥ 1`
be an integer, let `0 < μ ≤ 1` and `0 < ν ≤ 1` be the mutation and migration probabilities,
and let `φ : ℤ → ℝ` be bounded and even. For every nonzero displacement `x`, suppose
`φ(x) = ν φ(x−1) + (1−2μ−2ν) φ(x) + ν φ(x+1)`. At zero suppose
`(2μ+2ν+1/(2N)) φ(0) − 2ν φ(1) = 1/(2N)`.
Let `λ₂` be the smaller root of `λ² − (2+2μ/ν)λ + 1 = 0`. Then for every integer
displacement `x`, `φ(x) = λ₂^|x| / (1+4Nμ+4Nν(1−λ₂))`, with nonnegative exponent `|x|`.

Source: R. Durrett, *Probability Models for DNA Sequence Evolution*, second edition,
Springer, New York (2008), Chapter 5, Section 5.1, Theorem 5.1 and equations (5.1)–(5.6),
pp. 162–163, https://doi.org/10.1007/978-0-387-78168-6. -/
public theorem identityByDescent_eq (N : ℤ) (μ ν : ℝ) (φ : ℤ → ℝ)
    (hN : 1 ≤ N) (hμ_pos : 0 < μ) (hμ_le_one : μ ≤ 1)
    (hν_pos : 0 < ν) (hν_le_one : ν ≤ 1)
    (hbounded : Bornology.IsBounded (Set.range φ))
    (hsymm : ∀ x : ℤ, φ (-x) = φ x)
    (hstep : ∀ x : ℤ, x ≠ 0 →
      φ x = ν * φ (x - 1) + (1 - 2 * μ - 2 * ν) * φ x + ν * φ (x + 1))
    (horigin : (2 * μ + 2 * ν + 1 / (2 * (N : ℝ))) * φ 0 - 2 * ν * φ 1 =
      1 / (2 * (N : ℝ))) :
    let lambda₂ : ℝ := (2 + 2 * μ / ν - Real.sqrt (8 * μ / ν + 4 * μ ^ 2 / ν ^ 2)) / 2
    ∀ x : ℤ, φ x = lambda₂ ^ x.natAbs /
      (1 + 4 * (N : ℝ) * μ + 4 * (N : ℝ) * ν * (1 - lambda₂))
    := by
  let q := μ / ν
  let r := (2 + 2 * q - Real.sqrt (8 * q + 4 * q ^ 2)) / 2
  let l := (2 + 2 * q + Real.sqrt (8 * q + 4 * q ^ 2)) / 2
  have hprob : μ ∈ Set.Ioc (0 : ℝ) 1 ∧ ν ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨⟨hμ_pos, hμ_le_one⟩, ⟨hν_pos, hν_le_one⟩⟩
  have hq : 0 < q := div_pos hprob.1.1 hprob.2.1
  obtain ⟨hrpos, hr1, hl1, hrootr, hrootl⟩ := root_properties q hq
  have hdisc : 8 * μ / ν + 4 * μ ^ 2 / ν ^ 2 = 8 * q + 4 * q ^ 2 := by
    dsimp [q]
    field_simp
  have hratio : 2 * μ / ν = 2 * q := by dsimp [q]; ring
  change ∀ x : ℤ, φ x = _
  rw [hdisc, hratio]
  change ∀ x : ℤ, φ x = r ^ x.natAbs /
    (1 + 4 * (N : ℝ) * μ + 4 * (N : ℝ) * ν * (1 - r))
  obtain ⟨C, hC⟩ := hbounded.subset_closedBall 0
  have hbound (n : ℕ) : |φ (n : ℤ)| ≤ C := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hC (Set.mem_range_self (n : ℤ))
  have hrec (n : ℕ) : φ ((n + 2 : ℕ) : ℤ) =
      -φ (n : ℤ) + (2 + 2 * q) * φ ((n + 1 : ℕ) : ℤ) := by
    have hs := hstep ((n + 1 : ℕ) : ℤ) (by omega)
    have hprev : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    have hnext : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) := by omega
    rw [hprev, hnext] at hs
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hs ⊢
    dsimp [q]
    apply (mul_left_cancel₀ hν_pos.ne')
    field_simp [hν_pos.ne']
    nlinarith [hs]
  have hnat := bounded_solution (2 + 2 * q) r l C (fun n ↦ φ (n : ℤ))
    hrpos.le hr1 hl1 hrootr hrootl hrec hbound
  have hφ1 : φ 1 = φ 0 * r := by simpa using hnat 1
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hden : 0 < 1 + 4 * (N : ℝ) * μ + 4 * (N : ℝ) * ν * (1 - r) := by
    positivity
  have hφ0 : φ 0 = 1 / (1 + 4 * (N : ℝ) * μ + 4 * (N : ℝ) * ν * (1 - r)) := by
    rw [hφ1] at horigin
    apply (eq_div_iff hden.ne').2
    have ho := horigin
    field_simp [hNpos.ne'] at ho
    nlinarith [ho]
  intro x
  have heven : φ x = φ (x.natAbs : ℤ) := by
    rcases le_total 0 x with hx | hx
    · rw [Int.natAbs_of_nonneg hx]
    · rw [Int.natCast_natAbs, abs_of_nonpos hx, hsymm]
  rw [heven, hnat]
  simp only [Nat.cast_zero, hφ0]
  ring

end WantedExt.Biology.IdentityByDescentWanted
