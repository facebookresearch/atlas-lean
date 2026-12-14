/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Asymptotics of RNA secondary structure statistics

Hofacker, Schuster and Stadler (1998): a secondary structure on `n` points with minimum hairpin
size `m` is a non-crossing set of base pairs `(i, j)` with at least `m` unpaired points strictly
inside each pair, every point in at most one pair (Definition 2.1 and equation (1)). Their number
`S_n` satisfies Waterman's recursion; with minimum stack length `l = 1` its generating function
`s(x)` solves `F(x, s(x)) = 0` with `F(x, y) = 1 + (2x - ∑_{k=0}^{m+1} x^k) y + x² y²`
(Corollary 4.10). Let `α` be the smallest positive root of `∑_{k=0}^{m+1} x^k - 4x = 0` and
`β = 1 / α` (Corollary 4.12; `α = 0.3820` for `m = 1`). Then (Corollary 4.11 with equations (30)
and (31))

  `S_n ~ √(α F_x(α, β) / (2π F_yy(α, β))) · n^{-3/2} · α^{-n}`,

and over all structures on `n` points (sums over structures, so `X_n / S_n` is the average):

* components (base pairs enclosed by no other pair), Theorem 4.14: `I_n / S_n → 2/α - 3`;
* external points (unpaired points enclosed by no pair), Theorem 4.16: `E_n / S_n → 2`;
* unpaired points, Theorem 4.17:
  `U_n / S_n ~ (2α + m(1 - 2α)) / (2 + m(1 - 2α)) · n`;
* base pairs, Remark 4.18: the finite identity `U_n + 2 P_n = n S_n`. With Theorem 4.17 it gives
  `P_n / S_n ~ (1 - c_U) / 2 · n`, with `c_U` the constant of Theorem 4.17, a limit the source does
  not display;
* stacks (maximal runs of stacked pairs `(p, q), (p + 1, q - 1), …`), Theorem 4.19:
  `N_n / S_n ~ (1 - α)²(1 + α) / (2 + m - 2mα) · n`.

The structures (`structs`), their number `S_n` (`S`), the sums over structures (`total`) and the
unpaired points (`unpaired`) are defined in
`Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics`, which proves the identity
of Remark 4.18. The structures are the native ones of
`Cslib.Bioinformatics.RNA.PartitionFunction.structures` on `n` identical points with every pair
allowed (0-based positions; `i + m < j` for each pair), whose number is `watermanNumber m n` by
`card_structures_eq_watermanNumber`. Here `F_x` and `F_yy` are
written out: `F_x(x, y) = (2 - ∑_{k=1}^{m+1} k x^{k-1}) y + 2 x y²` and `F_yy(x, y) = 2 x²`. Not
recorded here: minimum stack length `l > 1` (Corollary 4.9, equations (45), (48), (49)), and the
counts with given numbers of pairs, stacks, hairpins or components and the loop and stack-length
distributions (Theorems 4.20–4.30).

Sources: I. L. Hofacker, P. Schuster and P. F. Stadler, "Combinatorics of RNA secondary
structures", Discrete Applied Mathematics 88 (1998) 207–237, doi:10.1016/S0166-218X(98)00073-0,
Section 2, equation (1), Theorem 4.3, Corollaries 4.10–4.12, Theorems 4.14, 4.16, 4.17 and 4.19,
Remark 4.18; M. S. Waterman, "Secondary structure of single-stranded nucleic acids", Studies in
Foundations and Combinatorics, Advances in Mathematics Supplementary Studies 1 (1978) 167–212.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.RNA.Zuker
public import Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer
public import MathlibExt.Analysis.Complex.HolomorphicRoot
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted

open Filter Topology Asymptotics
open Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics (S total unpaired)

/-- **Components.** The number of base pairs of `P` enclosed by no other pair of `P`, the exterior
branches `Cslib.Bioinformatics.RNA.Zuker.exteriorBranches P`. -/
def components (P : Finset (ℕ × ℕ)) : ℕ :=
  (Cslib.Bioinformatics.RNA.Zuker.exteriorBranches P).card

open Classical in
/-- The number of **external points** of `P` on `n` points: unpaired points enclosed by no pair. -/
noncomputable def externals (n : ℕ) (P : Finset (ℕ × ℕ)) : ℕ :=
  ((Finset.range n).filter fun i =>
    (∀ p ∈ P, p.1 ≠ i ∧ p.2 ≠ i) ∧ ¬ ∃ p ∈ P, p.1 < i ∧ i < p.2).card

open Classical in
/-- The number of **stacks** of `P`: base pairs `(p, q)` such that `(p - 1, q + 1)` is not a pair
of `P` (the outermost pair of each maximal run of stacked pairs). -/
noncomputable def stackCount (P : Finset (ℕ × ℕ)) : ℕ :=
  (P.filter fun p => ¬ (1 ≤ p.1 ∧ (p.1 - 1, p.2 + 1) ∈ P)).card

/-- `α`: the smallest positive root of `∑_{k=0}^{m+1} x^k - 4x = 0` (Corollary 4.12). -/
noncomputable def alpha (m : ℕ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x = 0}

/-- `F_x(x, y) = (2 - ∑_{k=1}^{m+1} k x^{k-1}) y + 2 x y²` for
`F(x, y) = 1 + (2x - ∑_{k=0}^{m+1} x^k) y + x² y²`. -/
noncomputable def Fx (m : ℕ) (x y : ℝ) : ℝ :=
  (2 - ∑ k ∈ Finset.range (m + 2), (k : ℝ) * x ^ (k - 1)) * y + 2 * x * y ^ 2

/-- `F_yy(x, y) = 2 x²`. -/
def Fyy (x : ℝ) : ℝ :=
  2 * x ^ 2

private noncomputable def geometricPolynomial (m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 2), Polynomial.X ^ k

private noncomputable def discriminantFactor (m : ℕ) : Polynomial ℝ :=
  geometricPolynomial m - Polynomial.C 4 * Polynomial.X

private theorem eval_geometricPolynomial (m : ℕ) (x : ℝ) :
    (geometricPolynomial m).eval x = ∑ k ∈ Finset.range (m + 2), x ^ k := by
  simp [geometricPolynomial]

private theorem eval_discriminantFactor (m : ℕ) (x : ℝ) :
    (discriminantFactor m).eval x =
      ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x := by
  simp [discriminantFactor, eval_geometricPolynomial]

private theorem one_sub_X_mul_geometricPolynomial (m : ℕ) :
    (1 - Polynomial.X) * geometricPolynomial m = 1 - Polynomial.X ^ (m + 2) := by
  induction m with
  | zero =>
      simp [geometricPolynomial, Finset.sum_range_succ]
      ring
  | succ m ih =>
      rw [geometricPolynomial, Finset.sum_range_succ,
        show m + 1 + 2 = (m + 2) + 1 by omega, Finset.sum_range_succ]
      rw [← geometricPolynomial, mul_add, ih]
      ring

private theorem discriminantFactor_identity (m : ℕ) :
    (1 - Polynomial.X) * discriminantFactor m =
      (1 - 2 * Polynomial.X) ^ 2 - Polynomial.X ^ (m + 2) := by
  rw [discriminantFactor, mul_sub, one_sub_X_mul_geometricPolynomial]
  ring

private theorem eval_discriminantFactor_identity (m : ℕ) (z : ℂ) :
    (1 - z) * ((discriminantFactor m).map (algebraMap ℝ ℂ)).eval z =
      (1 - 2 * z) ^ 2 - z ^ (m + 2) := by
  have h := congrArg (fun p : Polynomial ℝ =>
    (p.map (algebraMap ℝ ℂ)).eval z) (discriminantFactor_identity m)
  simpa using h

private theorem discriminantFactor_one_third_nonneg (m : ℕ) :
    0 ≤ (discriminantFactor m).eval (1 / 3 : ℝ) := by
  rw [eval_discriminantFactor]
  have hsub : Finset.range 2 ⊆ Finset.range (m + 2) :=
    Finset.range_mono (by omega)
  have hle : (∑ k ∈ Finset.range 2, (1 / 3 : ℝ) ^ k) ≤
      ∑ k ∈ Finset.range (m + 2), (1 / 3 : ℝ) ^ k :=
    Finset.sum_le_sum_of_subset hsub (fun _ _ _ => pow_nonneg (by norm_num) _)
  norm_num [Finset.sum_range_succ] at hle ⊢
  linarith

private theorem discriminantFactor_one_half_neg (m : ℕ) :
    (discriminantFactor m).eval (1 / 2 : ℝ) < 0 := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval (1 / 2 : ℝ))
    (discriminantFactor_identity m)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow] at h
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
  nlinarith

private theorem exists_unique_least_discriminantFactor_root (m : ℕ) :
    ∃ ρ : ℝ, 1 / 3 ≤ ρ ∧ ρ < 1 / 2 ∧ (discriminantFactor m).eval ρ = 0 ∧
      ∀ x : ℝ, 0 < x → (discriminantFactor m).eval x = 0 → ρ ≤ x := by
  have hcont : Continuous fun x : ℝ => (discriminantFactor m).eval x :=
    (discriminantFactor m).continuous
  obtain ⟨ρ, hρmem, hρ0⟩ := intermediate_value_Icc'
    (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num) hcont.continuousOn
    ⟨(discriminantFactor_one_half_neg m).le, discriminantFactor_one_third_nonneg m⟩
  have hρlt : ρ < 1 / 2 := hρmem.2.lt_of_ne fun h => by
    rw [h] at hρ0
    exact (discriminantFactor_one_half_neg m).ne hρ0
  refine ⟨ρ, hρmem.1, hρlt, hρ0, ?_⟩
  intro x hx hx0
  have hx13 : 1 / 3 ≤ x := by
    by_contra h
    push Not at h
    rw [eval_discriminantFactor] at hx0
    have hsub : Finset.range 2 ⊆ Finset.range (m + 2) :=
      Finset.range_mono (by omega)
    have hle : (∑ k ∈ Finset.range 2, x ^ k) ≤
        ∑ k ∈ Finset.range (m + 2), x ^ k :=
      Finset.sum_le_sum_of_subset hsub (fun _ _ _ => pow_nonneg hx.le _)
    norm_num [Finset.sum_range_succ] at hle
    linarith
  by_contra hρx
  push Not at hρx
  have hxhalf : x < 1 / 2 := by
    by_contra hhalf
    push Not at hhalf
    exact hρx.not_le (hρlt.le.trans hhalf)
  have hidρ := congrArg (fun p : Polynomial ℝ => p.eval ρ)
    (discriminantFactor_identity m)
  have hidx := congrArg (fun p : Polynomial ℝ => p.eval x)
    (discriminantFactor_identity m)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow, hρ0, hx0, mul_zero] at hidρ hidx
  have hleft : (1 - 2 * ρ) ^ 2 > (1 - 2 * x) ^ 2 := by
    have hbase : 0 ≤ 1 - 2 * x := by linarith
    exact pow_lt_pow_left₀ (by linarith) hbase (by norm_num)
  have hright : ρ ^ (m + 2) < x ^ (m + 2) :=
    pow_lt_pow_left₀ hρx hρmem.1.le (by omega)
  nlinarith

private theorem alpha_spec (m : ℕ) :
    1 / 3 ≤ alpha m ∧ alpha m < 1 / 2 ∧ (discriminantFactor m).eval (alpha m) = 0 := by
  obtain ⟨ρ, hρ13, hρhalf, hρ0, hleast⟩ := exists_unique_least_discriminantFactor_root m
  have hρset : ρ ∈ {x : ℝ | 0 < x ∧
      ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x = 0} := by
    refine ⟨(by linarith), ?_⟩
    simpa [eval_discriminantFactor] using hρ0
  have hbdd : BddBelow {x : ℝ | 0 < x ∧
      ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x = 0} := by
    refine ⟨ρ, ?_⟩
    intro x hx
    exact hleast x hx.1 (by simpa [eval_discriminantFactor] using hx.2)
  have hαle : alpha m ≤ ρ := csInf_le hbdd hρset
  have hclosed : IsClosed {x : ℝ | 0 < x ∧
      ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x = 0} := by
    -- Positivity is automatic for a zero in the closed interval bounded away from zero.
    rw [show {x : ℝ | 0 < x ∧
        ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x = 0} =
        Set.Ici (1 / 3 : ℝ) ∩ {x | (discriminantFactor m).eval x = 0} by
      ext x
      constructor
      · intro hx
        refine ⟨hρ13.trans (hleast x hx.1
          (by simpa [eval_discriminantFactor] using hx.2)),
          by simpa [eval_discriminantFactor] using hx.2⟩
      · rintro ⟨hx13, hx0⟩
        exact ⟨by linarith, by simpa [eval_discriminantFactor] using hx0⟩]
    exact isClosed_Ici.inter (isClosed_singleton.preimage (discriminantFactor m).continuous)
  have hmem := hclosed.csInf_mem (by exact ⟨ρ, hρset⟩) hbdd
  have hαpos : 0 < alpha m := hmem.1
  have hαroot : ∑ k ∈ Finset.range (m + 2), (alpha m) ^ k - 4 * alpha m = 0 := hmem.2
  have hρα : ρ ≤ alpha m := hleast (alpha m) hαpos
    (by simpa [eval_discriminantFactor] using hαroot)
  have hαeq : alpha m = ρ := le_antisymm hαle hρα
  subst ρ
  exact ⟨hρ13, hρhalf, by simpa [eval_discriminantFactor] using hαroot⟩

/-- **Asymptotic number of secondary structures** (Hofacker, Schuster and Stadler 1998,
Corollaries 4.11 and 4.12 with equations (30)–(31), `l = 1`): for every minimum hairpin size
`m`, with `α` the smallest positive root of `∑_{k=0}^{m+1} x^k - 4x = 0` and `β = 1 / α`,
`S_n ~ √(α F_x(α, β) / (2π F_yy(α, β))) · n^{-3/2} · α^{-n}` as `n → ∞`.

Source: Hofacker, Schuster and Stadler (1998), Corollaries 4.11 and 4.12. -/
public theorem_wanted S_isEquivalent (m : ℕ) :
    (fun n : ℕ => S m n) ~[atTop] fun n : ℕ =>
      Real.sqrt (alpha m * Fx m (alpha m) (alpha m)⁻¹ / (2 * Real.pi * Fyy (alpha m))) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * (alpha m)⁻¹ ^ n

/-- **Average number of components** (Hofacker, Schuster and Stadler 1998, Theorem 4.14): for every
minimum hairpin size `m`, `I_n / S_n → 2/α - 3`.

Source: Hofacker, Schuster and Stadler (1998), Theorem 4.14. -/
public theorem_wanted tendsto_components (m : ℕ) :
    Tendsto (fun n => total m n components / S m n) atTop (𝓝 (2 / alpha m - 3))

/-- **Average number of external points** (Hofacker, Schuster and Stadler 1998, Theorem 4.16): for
every minimum hairpin size `m`, `E_n / S_n → 2`.

Source: Hofacker, Schuster and Stadler (1998), Theorem 4.16. -/
public theorem_wanted tendsto_externals (m : ℕ) :
    Tendsto (fun n => total m n (externals n) / S m n) atTop (𝓝 2)

/-- **Average number of unpaired points** (Hofacker, Schuster and Stadler 1998, Theorem 4.17): for
every minimum hairpin size `m`,
`(U_n / S_n) / n → (2α + m(1 - 2α)) / (2 + m(1 - 2α))`.

Source: Hofacker, Schuster and Stadler (1998), Theorem 4.17. -/
public theorem_wanted tendsto_unpaired (m : ℕ) :
    Tendsto (fun n : ℕ => total m n (unpaired n) / S m n / n) atTop
      (𝓝 ((2 * alpha m + m * (1 - 2 * alpha m)) / (2 + m * (1 - 2 * alpha m))))

/-- **Average number of stacks** (Hofacker, Schuster and Stadler 1998, Theorem 4.19): for every
minimum hairpin size `m`, `(N_n / S_n) / n → (1 - α)²(1 + α) / (2 + m - 2mα)`.

Source: Hofacker, Schuster and Stadler (1998), Theorem 4.19. -/
public theorem_wanted tendsto_stacks (m : ℕ) :
    Tendsto (fun n : ℕ => total m n stackCount / S m n / n) atTop
      (𝓝 ((1 - alpha m) ^ 2 * (1 + alpha m) / (2 + m - 2 * m * alpha m)))

end WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted
