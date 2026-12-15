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
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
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
open Cslib.Bioinformatics.RNA.PartitionFunction
open MathlibExt.Analysis.Asymptotics.SquareRootCoefficientTransfer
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

private theorem S_eq_watermanNumber (m n : ℕ) : S m n = watermanNumber m n := by
  simp [S, Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics.structs,
    card_structures_eq_watermanNumber]

private theorem S_zero (m : ℕ) : S m 0 = 1 := by
  rw [S_eq_watermanNumber]
  norm_num [watermanNumber]

private theorem S_succ (m n : ℕ) :
    S m (n + 1) = S m n +
      ∑ k : Fin n, if m ≤ k.val then S m k.val * S m (n - 1 - k.val) else 0 := by
  rw [S_eq_watermanNumber, watermanNumber]
  push_cast
  simp only [S_eq_watermanNumber]

private theorem S_eq_one_of_le (m n : ℕ) (hn : n ≤ m + 1) : S m n = 1 := by
  induction n with
  | zero => exact S_zero m
  | succ n ih =>
      rw [S_succ, ih (by omega)]
      have hzero : ∀ k : Fin n, ¬m ≤ k.val := fun k => by omega
      simp [hzero]

private noncomputable def watermanSeries (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (S m)

private noncomputable def watermanTailSeries (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if m ≤ n then S m n else 0

private theorem watermanSeries_recursion (m : ℕ) :
    watermanSeries m = 1 + PowerSeries.X * watermanSeries m +
      PowerSeries.X ^ 2 * (watermanTailSeries m * watermanSeries m) := by
  ext n
  rcases n with _ | _ | n
  · simp [watermanSeries, S_zero]
  · simp [watermanSeries, watermanTailSeries, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', S_succ, S_zero]
  · simp only [watermanSeries, watermanTailSeries, map_add, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, Nat.add_eq_zero_iff, ↓reduceIte,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
      show 2 ≤ n + 2 by omega]
    rw [PowerSeries.coeff_mul]
    simp_rw [PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (if m ≤ i then S m i else 0) * S m j)]
    have hrec := S_succ m (n + 1)
    simp only [Nat.add_sub_cancel] at hrec
    have hsum : (∑ k : Fin (n + 1),
        if m ≤ k.val then S m k.val * S m (n - k.val) else 0) =
        ∑ k ∈ Finset.range (n + 1),
          if m ≤ k then S m k * S m (n - k) else 0 := by
      simpa using (Fin.sum_univ_eq_sum_range
        (fun k => if m ≤ k then S m k * S m (n - k) else 0) (n + 1))
    rw [hsum] at hrec
    rw [hrec]
    congr 1
    · simp
    · simp only [show n + 1 + 1 - 2 = n by omega, Nat.succ_eq_add_one]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      split_ifs <;> simp

private noncomputable def hairpinInitialSeries (m : ℕ) : PowerSeries ℝ :=
  ∑ k ∈ Finset.range m, PowerSeries.X ^ k

private theorem watermanTailSeries_eq (m : ℕ) :
    watermanTailSeries m = watermanSeries m - hairpinInitialSeries m := by
  ext n
  simp only [watermanTailSeries, watermanSeries, hairpinInitialSeries,
    PowerSeries.coeff_mk, map_sub, map_sum, PowerSeries.coeff_X_pow]
  by_cases hmn : m ≤ n
  · have hnot : n ∉ Finset.range m := by simpa using hmn
    simp [hmn, hnot]
  · have hnm : n < m := Nat.lt_of_not_ge hmn
    simp [hmn, S_eq_one_of_le m n (by omega), hnm]

private noncomputable def geometricPolynomial (m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 2), Polynomial.X ^ k

private noncomputable def discriminantFactor (m : ℕ) : Polynomial ℝ :=
  geometricPolynomial m - Polynomial.C 4 * Polynomial.X

private theorem geometricPolynomial_coe (m : ℕ) :
    (geometricPolynomial m : PowerSeries ℝ) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 * hairpinInitialSeries m := by
  ext n
  simp only [geometricPolynomial, hairpinInitialSeries, map_sum, Polynomial.coeff_coe,
    Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [show 2 ≤ n + 2 by omega, ↓reduceIte, Finset.sum_ite_eq]
    by_cases hn : n < m <;> simp [hn, show n + 2 < m + 2 ↔ n < m by omega]

private theorem watermanSeries_quadratic (m : ℕ) :
    1 + (2 * PowerSeries.X - (geometricPolynomial m : PowerSeries ℝ)) * watermanSeries m +
      PowerSeries.X ^ 2 * watermanSeries m ^ 2 = 0 := by
  have hrec := watermanSeries_recursion m
  rw [watermanTailSeries_eq] at hrec
  rw [geometricPolynomial_coe]
  linear_combination -hrec

private theorem eval_geometricPolynomial (m : ℕ) (x : ℝ) :
    (geometricPolynomial m).eval x = ∑ k ∈ Finset.range (m + 2), x ^ k := by
  simp [geometricPolynomial]

private theorem eval_discriminantFactor (m : ℕ) (x : ℝ) :
    (discriminantFactor m).eval x =
      ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x := by
  simp [discriminantFactor, eval_geometricPolynomial]

private theorem one_sub_X_mul_geometricPolynomial (m : ℕ) :
    (1 - Polynomial.X) * geometricPolynomial m = 1 - Polynomial.X ^ (m + 2) := by
  simpa [geometricPolynomial] using
    (mul_neg_geom_sum (Polynomial.X : Polynomial ℝ) (m + 2))

private theorem discriminantFactor_identity (m : ℕ) :
    (1 - Polynomial.X) * discriminantFactor m =
      (1 - 2 * Polynomial.X) ^ 2 - Polynomial.X ^ (m + 2) := by
  rw [discriminantFactor, mul_sub, one_sub_X_mul_geometricPolynomial]
  simp only [Polynomial.C_ofNat]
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
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (by norm_num) _)
  norm_num [Finset.sum_range_succ] at hle ⊢
  linarith

private theorem discriminantFactor_one_half_neg (m : ℕ) :
    (discriminantFactor m).eval (1 / 2 : ℝ) < 0 := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval (1 / 2 : ℝ))
    (discriminantFactor_identity m)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat] at h
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
  nlinarith

private theorem exists_unique_least_discriminantFactor_root (m : ℕ) :
    ∃ ρ : ℝ, 1 / 3 ≤ ρ ∧ ρ < 1 / 2 ∧ (discriminantFactor m).eval ρ = 0 ∧
      ∀ x : ℝ, 0 < x → (discriminantFactor m).eval x = 0 → ρ ≤ x := by
  have hcont : Continuous fun x : ℝ => (discriminantFactor m).eval x :=
    Polynomial.continuous (discriminantFactor m)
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
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hx.le _)
    have htwo : (∑ k ∈ Finset.range 2, x ^ k) = 1 + x := by
      norm_num [Finset.sum_range_succ]
    rw [htwo] at hle
    linarith
  by_contra hρx
  push Not at hρx
  have hxhalf : x < 1 / 2 := by
    by_contra hhalf
    push Not at hhalf
    linarith
  have hidρ := congrArg (fun p : Polynomial ℝ => p.eval ρ)
    (discriminantFactor_identity m)
  have hidx := congrArg (fun p : Polynomial ℝ => p.eval x)
    (discriminantFactor_identity m)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat,
    hρ0, hx0, mul_zero] at hidρ hidx
  have hleft : (1 - 2 * ρ) ^ 2 < (1 - 2 * x) ^ 2 := by
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have hright : x ^ (m + 2) < ρ ^ (m + 2) :=
    pow_lt_pow_left₀ hρx hx.le (by omega)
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
        change (1 / 3 : ℝ) ≤ x at hx13
        change (discriminantFactor m).eval x = 0 at hx0
        exact ⟨by linarith, by simpa [eval_discriminantFactor] using hx0⟩]
    exact isClosed_Ici.inter
      (isClosed_singleton.preimage (Polynomial.continuous (discriminantFactor m)))
  have hmem := hclosed.csInf_mem (by exact ⟨ρ, hρset⟩) hbdd
  have hαpos : 0 < alpha m := hmem.1
  have hαroot : ∑ k ∈ Finset.range (m + 2), (alpha m) ^ k - 4 * alpha m = 0 := hmem.2
  have hρα : ρ ≤ alpha m := hleast (alpha m) hαpos
    (by simpa [eval_discriminantFactor] using hαroot)
  have hαeq : alpha m = ρ := le_antisymm hαle hρα
  subst ρ
  exact ⟨hρ13, hρhalf, by simpa [eval_discriminantFactor] using hαroot⟩

private theorem complex_eq_of_re_eq_norm {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖ : ℂ) := by
  have hz : z.im = 0 := by
    have hs := Complex.sq_norm_sub_sq_re z
    rw [h, sub_self] at hs
    exact sq_eq_zero_iff.mp hs.symm
  exact Complex.ext h (by simpa using hz)

private theorem discriminantFactor_root_norm_ge_alpha (m : ℕ) {z : ℂ}
    (hz : ((discriminantFactor m).map (algebraMap ℝ ℂ)).eval z = 0) :
    alpha m ≤ ‖z‖ := by
  obtain ⟨hα13, hαhalf, hαroot⟩ := alpha_spec m
  have hαpos : 0 < alpha m := by linarith
  have hzid := eval_discriminantFactor_identity m z
  rw [hz, mul_zero] at hzid
  have hzEq : (1 - 2 * z) ^ 2 = z ^ (m + 2) := sub_eq_zero.mp hzid.symm
  have hzpow : ‖1 - 2 * z‖ ^ 2 = ‖z‖ ^ (m + 2) := by
    have h := congrArg norm hzEq
    simpa [norm_pow] using h
  have hαid := congrArg (fun p : Polynomial ℝ => p.eval (alpha m))
    (discriminantFactor_identity m)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat, hαroot, mul_zero] at hαid
  have hαpow : (1 - 2 * alpha m) ^ 2 = alpha m ^ (m + 2) :=
    sub_eq_zero.mp hαid.symm
  by_contra h
  push Not at h
  have hrhalf : ‖z‖ < 1 / 2 := h.trans hαhalf
  have hnorm : 1 - 2 * ‖z‖ ≤ ‖1 - 2 * z‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (2 * z)
    rw [norm_one, norm_mul] at hrev
    norm_num at hrev
    linarith
  have hnormsq : (1 - 2 * ‖z‖) ^ 2 ≤ ‖1 - 2 * z‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) hnorm 2
  have hrpow : ‖z‖ ^ (m + 2) < alpha m ^ (m + 2) :=
    pow_lt_pow_left₀ h (norm_nonneg z) (by positivity)
  have hleft : (1 - 2 * alpha m) ^ 2 < (1 - 2 * ‖z‖) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  nlinarith

private theorem discriminantFactor_unique_root_in_closedDisk (m : ℕ) {z : ℂ}
    (hz : ((discriminantFactor m).map (algebraMap ℝ ℂ)).eval z = 0)
    (hznorm : ‖z‖ ≤ alpha m) : z = alpha m := by
  have hge := discriminantFactor_root_norm_ge_alpha m hz
  have hnorm : ‖z‖ = alpha m := le_antisymm hznorm hge
  obtain ⟨hα13, hαhalf, hαroot⟩ := alpha_spec m
  have hzid := eval_discriminantFactor_identity m z
  rw [hz, mul_zero] at hzid
  have hzEq : (1 - 2 * z) ^ 2 = z ^ (m + 2) := sub_eq_zero.mp hzid.symm
  have hzpow : ‖1 - 2 * z‖ ^ 2 = ‖z‖ ^ (m + 2) := by
    have h := congrArg norm hzEq
    simpa [norm_pow] using h
  have hαid := congrArg (fun p : Polynomial ℝ => p.eval (alpha m))
    (discriminantFactor_identity m)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat, hαroot, mul_zero] at hαid
  have hαpow : (1 - 2 * alpha m) ^ 2 = alpha m ^ (m + 2) :=
    sub_eq_zero.mp hαid.symm
  have hw : ‖1 - 2 * z‖ ^ 2 = (1 - 2 * alpha m) ^ 2 := by
    rw [hzpow, hnorm, hαpow]
  rw [Complex.sq_norm, Complex.normSq_apply] at hw
  norm_num [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im] at hw
  have hzsq := Complex.sq_norm z
  rw [hnorm, Complex.normSq_apply] at hzsq
  have hre : z.re = alpha m := by nlinarith
  have hre' : z.re = ‖z‖ := by rw [hnorm]; exact hre
  exact (complex_eq_of_re_eq_norm hre').trans (by rw [hnorm])

private noncomputable def quotientFactor (m : ℕ) : Polynomial ℝ :=
  -Polynomial.C (alpha m) *
    (discriminantFactor m /ₘ (Polynomial.X - Polynomial.C (alpha m)))

private theorem derivative_discriminantFactor_identity (m : ℕ) :
    (1 - Polynomial.X) * (discriminantFactor m).derivative - discriminantFactor m =
      -4 * (1 - 2 * Polynomial.X) -
        Polynomial.C (m + 2 : ℝ) * Polynomial.X ^ (m + 1) := by
  have h := congrArg Polynomial.derivative (discriminantFactor_identity m)
  simp [Polynomial.derivative_pow, Polynomial.C_ofNat] at h
  have hc : Polynomial.C (m + 2 : ℝ) = (m : Polynomial ℝ) + 2 := by
    norm_num [Nat.cast_add, Polynomial.C_ofNat]
  rw [hc]
  linear_combination h

private theorem derivative_discriminantFactor_at_alpha_neg (m : ℕ) :
    (discriminantFactor m).derivative.eval (alpha m) < 0 := by
  obtain ⟨hα13, hαhalf, hαroot⟩ := alpha_spec m
  have hαpos : 0 < alpha m := by linarith
  have h := congrArg (fun p : Polynomial ℝ => p.eval (alpha m))
    (derivative_discriminantFactor_identity m)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_ofNat,
    Polynomial.eval_C, Polynomial.eval_pow, hαroot, sub_zero] at h
  have hpow : 0 ≤ alpha m ^ (m + 1) := pow_nonneg hαpos.le _
  have hm : (0 : ℝ) < m + 2 := by positivity
  have hone : 0 < 1 - alpha m := by linarith
  nlinarith

private theorem eval_quotientFactor_alpha_ne_zero (m : ℕ) :
    (quotientFactor m).eval (alpha m) ≠ 0 := by
  have hα0 : alpha m ≠ 0 := by linarith [alpha_spec m |>.1]
  let q := discriminantFactor m /ₘ (Polynomial.X - Polynomial.C (alpha m))
  have hroot : (discriminantFactor m).IsRoot (alpha m) := alpha_spec m |>.2.2
  have hfac : (Polynomial.X - Polynomial.C (alpha m)) * q = discriminantFactor m :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hder := congrArg Polynomial.derivative hfac
  have hev := congrArg (fun p : Polynomial ℝ => p.eval (alpha m)) hder
  have hq : q.eval (alpha m) = (discriminantFactor m).derivative.eval (alpha m) := by
    simpa [q] using hev
  dsimp [quotientFactor]
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
  rw [hq]
  exact mul_ne_zero (neg_ne_zero.mpr hα0)
    (ne_of_lt (derivative_discriminantFactor_at_alpha_neg m))

private theorem discriminantFactor_eq_one_sub_mul_quotientFactor (m : ℕ) :
    discriminantFactor m =
      (1 - Polynomial.C (alpha m)⁻¹ * Polynomial.X) * quotientFactor m := by
  have hα0 : alpha m ≠ 0 := by linarith [alpha_spec m |>.1]
  let q := discriminantFactor m /ₘ (Polynomial.X - Polynomial.C (alpha m))
  have hroot : (discriminantFactor m).IsRoot (alpha m) := alpha_spec m |>.2.2
  have hfac : (Polynomial.X - Polynomial.C (alpha m)) * q = discriminantFactor m :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  calc
    discriminantFactor m = (Polynomial.X - Polynomial.C (alpha m)) * q := hfac.symm
    _ = (1 - Polynomial.C (alpha m)⁻¹ * Polynomial.X) * quotientFactor m := by
      change (Polynomial.X - Polynomial.C (alpha m)) * q =
        (1 - Polynomial.C (alpha m)⁻¹ * Polynomial.X) *
          (-Polynomial.C (alpha m) * q)
      have hc : Polynomial.C (alpha m)⁻¹ * Polynomial.C (alpha m) = 1 := by
        rw [← Polynomial.C_mul]
        simp [hα0]
      linear_combination -(Polynomial.X * q) * hc

private noncomputable def analyticFactor (m : ℕ) : Polynomial ℝ :=
  geometricPolynomial m * quotientFactor m

private noncomputable def discriminantPolynomial (m : ℕ) : Polynomial ℝ :=
  geometricPolynomial m * discriminantFactor m

private theorem geometricPolynomial_root_norm (m : ℕ) {z : ℂ}
    (hz : ((geometricPolynomial m).map (algebraMap ℝ ℂ)).eval z = 0) : ‖z‖ = 1 := by
  have h := congrArg (fun p : Polynomial ℝ =>
    (p.map (algebraMap ℝ ℂ)).eval z) (one_sub_X_mul_geometricPolynomial m)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, hz, mul_zero] at h
  have hpow : ((Polynomial.X ^ (m + 2)).map (algebraMap ℝ ℂ)).eval z = z ^ (m + 2) := by
    simp
  rw [hpow] at h
  have hzpow : z ^ (m + 2) = 1 := (sub_eq_zero.mp h.symm).symm
  have hn := congrArg norm hzpow
  simp only [norm_pow, norm_one] at hn
  have hm2 : m + 2 ≠ 0 := by omega
  apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hm2).mp
  simpa using hn

private theorem quotientFactor_zero_free_closedDisk (m : ℕ) {z : ℂ}
    (hz : ((quotientFactor m).map (algebraMap ℝ ℂ)).eval z = 0)
    (hznorm : ‖z‖ ≤ alpha m) : False := by
  have hfac := congrArg (fun p : Polynomial ℝ =>
    (p.map (algebraMap ℝ ℂ)).eval z)
    (discriminantFactor_eq_one_sub_mul_quotientFactor m)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_C,
    map_inv₀, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, hz, mul_zero] at hfac
  have hzα := discriminantFactor_unique_root_in_closedDisk m hfac hznorm
  subst z
  have h := eval_quotientFactor_alpha_ne_zero m
  apply h
  rw [Polynomial.eval_map] at hz
  change Polynomial.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) (alpha m))
    (quotientFactor m) = 0 at hz
  rw [Polynomial.eval₂_at_apply] at hz
  exact (map_eq_zero_iff (algebraMap ℝ ℂ) Complex.ofReal_injective).mp hz

private theorem analyticFactor_zero_free_closedDisk (m : ℕ) {z : ℂ}
    (hz : ((analyticFactor m).map (algebraMap ℝ ℂ)).eval z = 0)
    (hznorm : ‖z‖ ≤ alpha m) : False := by
  rw [analyticFactor, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hz
  rcases hz with hz | hz
  · have hnorm := geometricPolynomial_root_norm m hz
    linarith [alpha_spec m |>.2.1]
  · exact quotientFactor_zero_free_closedDisk m hz hznorm

private theorem analyticFactor_eval_zero (m : ℕ) : (analyticFactor m).eval 0 = 1 := by
  have hfac := congrArg (fun p : Polynomial ℝ => p.eval 0)
    (discriminantFactor_eq_one_sub_mul_quotientFactor m)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero, one_mul] at hfac
  have hq : (quotientFactor m).eval 0 = 1 := by
    rw [← hfac]
    simp [eval_discriminantFactor]
  simp [analyticFactor, eval_geometricPolynomial, hq]

private theorem exists_analyticFactor_zero_free_radius (m : ℕ) :
    ∃ R : ℝ, alpha m < R ∧ ∀ z : ℂ, ‖z‖ < R →
      ((analyticFactor m).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  classical
  let G : Polynomial ℂ := (analyticFactor m).map (algebraMap ℝ ℂ)
  have hG0 : G ≠ 0 := by
    intro h
    have hz : G.eval 0 = 0 := by rw [h]; simp
    have hmap : G.eval 0 =
        (algebraMap ℝ ℂ) ((analyticFactor m).eval (0 : ℝ)) := by
      dsimp [G]
      rw [Polynomial.eval_map]
      change Polynomial.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) (0 : ℝ))
        (analyticFactor m) = _
      rw [Polynomial.eval₂_at_apply]
      rfl
    rw [hmap, analyticFactor_eval_zero] at hz
    norm_num at hz
  let roots := G.roots.toFinset
  by_cases hroots : roots.Nonempty
  · let R := roots.inf' hroots (fun z => ‖z‖)
    refine ⟨R, ?_, ?_⟩
    · obtain ⟨z, hz, hRz⟩ := Finset.exists_mem_eq_inf' hroots (fun z => ‖z‖)
      dsimp [R]
      rw [hRz]
      have hzroot : G.eval z = 0 := (Polynomial.mem_roots hG0).mp
        (Multiset.mem_toFinset.mp hz)
      exact lt_of_not_ge fun h => analyticFactor_zero_free_closedDisk m hzroot h
    · intro z hzR hz0
      have hzmem : z ∈ roots := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hG0]
        exact hz0
      exact (not_lt_of_ge (Finset.inf'_le (fun w => ‖w‖) hzmem)) hzR
  · refine ⟨alpha m + 1, by linarith, ?_⟩
    intro z _ hz0
    apply hroots
    refine ⟨z, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG0]
    exact hz0

private theorem discriminantPolynomial_factorization (m : ℕ) :
    discriminantPolynomial m =
      (1 - Polynomial.C (alpha m)⁻¹ * Polynomial.X) * analyticFactor m := by
  rw [discriminantPolynomial, discriminantFactor_eq_one_sub_mul_quotientFactor, analyticFactor]
  ring

private theorem eval_quotientFactor_alpha (m : ℕ) :
    (quotientFactor m).eval (alpha m) =
      -alpha m * (discriminantFactor m).derivative.eval (alpha m) := by
  let q := discriminantFactor m /ₘ (Polynomial.X - Polynomial.C (alpha m))
  have hroot : (discriminantFactor m).IsRoot (alpha m) := alpha_spec m |>.2.2
  have hfac : (Polynomial.X - Polynomial.C (alpha m)) * q = discriminantFactor m :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hder := congrArg Polynomial.derivative hfac
  have hev := congrArg (fun p : Polynomial ℝ => p.eval (alpha m)) hder
  have hq : q.eval (alpha m) = (discriminantFactor m).derivative.eval (alpha m) := by
    simpa [q] using hev
  simp [quotientFactor, q, hq]

private theorem eval_analyticFactor_alpha (m : ℕ) :
    (analyticFactor m).eval (alpha m) =
      -4 * alpha m ^ 2 * (discriminantFactor m).derivative.eval (alpha m) := by
  rw [analyticFactor, Polynomial.eval_mul, eval_geometricPolynomial,
    eval_quotientFactor_alpha]
  have hroot := alpha_spec m |>.2.2
  rw [eval_discriminantFactor] at hroot
  rw [show (∑ k ∈ Finset.range (m + 2), alpha m ^ k) = 4 * alpha m by linarith]
  ring

private theorem eval_analyticFactor_alpha_pos (m : ℕ) :
    0 < (analyticFactor m).eval (alpha m) := by
  rw [eval_analyticFactor_alpha]
  have hαpos : 0 < alpha m := by linarith [alpha_spec m |>.1]
  have hd := derivative_discriminantFactor_at_alpha_neg m
  have hleft : -4 * alpha m ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hαpos)
  exact mul_pos_of_neg_of_neg hleft hd

private theorem Fx_alpha_inv (m : ℕ) :
    Fx m (alpha m) (alpha m)⁻¹ =
      -(discriminantFactor m).derivative.eval (alpha m) / alpha m := by
  have hα0 : alpha m ≠ 0 := by linarith [alpha_spec m |>.1]
  have hder : (discriminantFactor m).derivative.eval (alpha m) =
      (∑ k ∈ Finset.range (m + 2), (k : ℝ) * alpha m ^ (k - 1)) - 4 := by
    simp [discriminantFactor, geometricPolynomial, Polynomial.derivative_pow,
      Polynomial.eval_finsetSum]
  rw [Fx, hder]
  field_simp
  ring

private theorem target_constant_eq (m : ℕ) :
    Real.sqrt ((analyticFactor m).eval (alpha m)) /
          (4 * Real.sqrt Real.pi * alpha m ^ 2) =
      Real.sqrt (alpha m * Fx m (alpha m) (alpha m)⁻¹ /
        (2 * Real.pi * Fyy (alpha m))) := by
  have hαpos : 0 < alpha m := by linarith [alpha_spec m |>.1]
  have hdneg := derivative_discriminantFactor_at_alpha_neg m
  rw [eval_analyticFactor_alpha, Fx_alpha_inv, Fyy]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsα : Real.sqrt (alpha m ^ 2) = alpha m := by rw [Real.sqrt_sq_eq_abs, abs_of_pos hαpos]
  have hsd : Real.sqrt (-4 * alpha m ^ 2 *
      (discriminantFactor m).derivative.eval (alpha m)) =
      2 * alpha m * Real.sqrt (-(discriminantFactor m).derivative.eval (alpha m)) := by
    rw [show -4 * alpha m ^ 2 * (discriminantFactor m).derivative.eval (alpha m) =
      (2 * alpha m) ^ 2 * (-(discriminantFactor m).derivative.eval (alpha m)) by ring,
      Real.sqrt_mul (sq_nonneg (2 * alpha m)), Real.sqrt_sq_eq_abs,
      abs_of_pos (by positivity)]
  rw [hsd]
  have hsπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsd0 : Real.sqrt (-(discriminantFactor m).derivative.eval (alpha m)) ≠ 0 :=
    (Real.sqrt_pos.2 (by linarith)).ne'
  rw [show alpha m * (-(discriminantFactor m).derivative.eval (alpha m) / alpha m) /
      (2 * Real.pi * (2 * alpha m ^ 2)) =
      (-(discriminantFactor m).derivative.eval (alpha m)) /
        (4 * Real.pi * alpha m ^ 2) by field_simp; ring]
  rw [show (-(discriminantFactor m).derivative.eval (alpha m)) /
      (4 * Real.pi * alpha m ^ 2) =
      (Real.sqrt (-(discriminantFactor m).derivative.eval (alpha m)) /
        (2 * Real.sqrt Real.pi * alpha m)) ^ 2 by
    field_simp
    have hs : Real.sqrt (-(discriminantFactor m).derivative.eval (alpha m)) ^ 2 =
        -(discriminantFactor m).derivative.eval (alpha m) :=
      Real.sq_sqrt (by linarith)
    have hsπsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [hs, hsπsq]
    ring,
    Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
  field_simp
  ring

private theorem discriminantPolynomial_eval_zero (m : ℕ) :
    (discriminantPolynomial m).eval 0 = 1 := by
  simp [discriminantPolynomial, eval_geometricPolynomial, eval_discriminantFactor]

private theorem sqrt_discriminantPolynomial_factorization (m : ℕ) :
    polynomialSqrtSeries (discriminantPolynomial m) =
      polynomialSqrtSeries (analyticFactor m) * sqrtOneSubSeries (alpha m) := by
  have hD0 := discriminantPolynomial_eval_zero m
  have hG0 := analyticFactor_eval_zero m
  have hsquare :
      (polynomialSqrtSeries (analyticFactor m) * sqrtOneSubSeries (alpha m)) ^ 2 =
        (discriminantPolynomial m : PowerSeries ℝ) := by
    rw [mul_pow, polynomialSqrtSeries_sq _ hG0, sqrtOneSubSeries_sq]
    have hfac := congrArg (fun p : Polynomial ℝ => (p : PowerSeries ℝ))
      (discriminantPolynomial_factorization m)
    have hfacPS : (discriminantPolynomial m : PowerSeries ℝ) =
        (1 - PowerSeries.C (alpha m)⁻¹ * PowerSeries.X) *
          (analyticFactor m : PowerSeries ℝ) := by
      simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_C, Polynomial.coe_X, map_inv₀] using hfac
    calc
      (analyticFactor m : PowerSeries ℝ) *
          (1 - PowerSeries.C (alpha m)⁻¹ * PowerSeries.X) =
        (1 - PowerSeries.C (alpha m)⁻¹ * PowerSeries.X) *
          (analyticFactor m : PowerSeries ℝ) := mul_comm _ _
      _ = (discriminantPolynomial m : PowerSeries ℝ) := hfacPS.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      ((polynomialSqrtSeries_sq (discriminantPolynomial m) hD0).trans hsquare.symm) with h | h
  · exact h
  · exfalso
    have hsqrt0 : PowerSeries.constantCoeff (sqrtOneSubSeries (alpha m)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [sqrtOneSubSeries]
    have hright : PowerSeries.constantCoeff
        (-(polynomialSqrtSeries (analyticFactor m) * sqrtOneSubSeries (alpha m))) = -1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [PowerSeries.coeff_zero_eq_constantCoeff,
        polynomialSqrtSeries_constantCoeff _ hG0, hsqrt0]
    have hc := congrArg PowerSeries.constantCoeff h
    rw [polynomialSqrtSeries_constantCoeff _ hD0, hright] at hc
    norm_num at hc

private theorem waterman_radicand_sq (m : ℕ) :
    ((geometricPolynomial m : PowerSeries ℝ) - 2 * PowerSeries.X -
        2 * PowerSeries.X ^ 2 * watermanSeries m) ^ 2 =
      (discriminantPolynomial m : PowerSeries ℝ) := by
  have hquad := watermanSeries_quadratic m
  have hP : (discriminantFactor m : PowerSeries ℝ) =
      (geometricPolynomial m : PowerSeries ℝ) - 4 * PowerSeries.X := by
    have hfour : PowerSeries.C (4 : ℝ) = (4 : PowerSeries ℝ) := by
      rw [PowerSeries.C_eq_algebraMap]
      exact map_ofNat (algebraMap ℝ (PowerSeries ℝ)) 4
    rw [discriminantFactor, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, hfour]
  rw [discriminantPolynomial, Polynomial.coe_mul, hP]
  linear_combination 4 * PowerSeries.X ^ 2 * hquad

private theorem waterman_radicand_eq_sqrt (m : ℕ) :
    (geometricPolynomial m : PowerSeries ℝ) - 2 * PowerSeries.X -
        2 * PowerSeries.X ^ 2 * watermanSeries m =
      polynomialSqrtSeries (discriminantPolynomial m) := by
  have hD0 := discriminantPolynomial_eval_zero m
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      ((waterman_radicand_sq m).trans
        (polynomialSqrtSeries_sq (discriminantPolynomial m) hD0).symm) with h | h
  · exact h
  · exfalso
    have hc := congrArg PowerSeries.constantCoeff h
    simp [polynomialSqrtSeries_constantCoeff _ hD0, geometricPolynomial,
      watermanSeries] at hc
    norm_num at hc

private theorem S_eq_neg_half_coeff_sqrt (m n : ℕ) (hn : m ≤ n) :
    S m n = -1 / 2 * PowerSeries.coeff (n + 2)
      (polynomialSqrtSeries (discriminantPolynomial m)) := by
  have h := congrArg (PowerSeries.coeff (n + 2)) (waterman_radicand_eq_sqrt m)
  have hdeg : (geometricPolynomial m).coeff (n + 2) = 0 := by
    rw [geometricPolynomial]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [ite_eq_right (by omega)]
  have hcoeff : PowerSeries.coeff (n + 2)
      (2 * PowerSeries.X ^ 2 * watermanSeries m) = 2 * S m n := by
    rw [show (2 : PowerSeries ℝ) * PowerSeries.X ^ 2 * watermanSeries m =
      2 * (PowerSeries.X ^ 2 * watermanSeries m) by ring]
    rw [PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_X_pow_mul (watermanSeries m) 2 n]
    simp [watermanSeries]
  have hX : PowerSeries.coeff (n + 2) (2 * PowerSeries.X : PowerSeries ℝ) = 0 := by
    rw [PowerSeries.coeff_ofNat_mul]
    simp [PowerSeries.coeff_X, show n + 2 ≠ 1 by omega]
  simp only [map_sub, Polynomial.coeff_coe, hdeg] at h
  rw [hX, zero_sub, hcoeff] at h
  linarith

/-- **Asymptotic number of secondary structures** (Hofacker, Schuster and Stadler 1998,
Corollaries 4.11 and 4.12 with equations (30)–(31), `l = 1`): for every minimum hairpin size
`m`, with `α` the smallest positive root of `∑_{k=0}^{m+1} x^k - 4x = 0` and `β = 1 / α`,
`S_n ~ √(α F_x(α, β) / (2π F_yy(α, β))) · n^{-3/2} · α^{-n}` as `n → ∞`.

Source: Hofacker, Schuster and Stadler (1998), Corollaries 4.11 and 4.12. -/
public theorem S_isEquivalent (m : ℕ) :
    (fun n : ℕ => S m n) ~[atTop] fun n : ℕ =>
      Real.sqrt (alpha m * Fx m (alpha m) (alpha m)⁻¹ / (2 * Real.pi * Fyy (alpha m))) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * (alpha m)⁻¹ ^ n := by
  obtain ⟨hα13, hαhalf, hαroot⟩ := alpha_spec m
  have hαpos : 0 < alpha m := by linarith
  obtain ⟨R, hαR, hRzero⟩ := exists_analyticFactor_zero_free_radius m
  have hG0 := analyticFactor_eval_zero m
  let a : ℕ → ℝ := fun n =>
    PowerSeries.coeff n (polynomialSqrtSeries (analyticFactor m))
  have hrad : ENNReal.ofReal (alpha m) <
      (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    exact polynomialSqrtSeries_radius_gt_of_zero_free
      (analyticFactor m) (alpha m) R hαpos.le hαR hG0 hRzero
  have hGzeroReal : ∀ x : ℝ, 0 ≤ x → x ≤ alpha m → (analyticFactor m).eval x ≠ 0 := by
    intro x hx hxα hx0
    apply hRzero (x : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      exact hxα.trans_lt hαR)
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) x)
      (analyticFactor m) = 0
    rw [Polynomial.eval₂_at_apply, hx0, map_zero]
  have hsum : FormalMultilinearSeries.ofScalarsSum (E := ℝ) a (alpha m) =
      Real.sqrt ((analyticFactor m).eval (alpha m)) :=
    polynomialSqrtSeries_sum_eq_sqrt_of_zero_free
      (analyticFactor m) (alpha m) hαpos.le hG0 hrad hGzeroReal
  have hsumnz : FormalMultilinearSeries.ofScalarsSum (E := ℝ) a (alpha m) ≠ 0 := by
    rw [hsum]
    exact (Real.sqrt_pos.2 (eval_analyticFactor_alpha_pos m)).ne'
  have hb := bender_sqrtOneSub_coefficient_asymptotic a (alpha m) hαpos hrad hsumnz
  have hmk : PowerSeries.mk a = polynomialSqrtSeries (analyticFactor m) := by
    ext n
    simp [a]
  have hprod : PowerSeries.mk a * sqrtOneSubSeries (alpha m) =
      polynomialSqrtSeries (discriminantPolynomial m) := by
    rw [hmk, ← sqrt_discriminantPolynomial_factorization]
  have hD : (fun n : ℕ => PowerSeries.coeff n
      (polynomialSqrtSeries (discriminantPolynomial m))) ~[atTop]
      fun n : ℕ => Real.sqrt ((analyticFactor m).eval (alpha m)) *
        (-(1 / (2 * Real.sqrt Real.pi)) *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) * (alpha m)⁻¹ ^ n) := by
    rw [← hsum]
    exact hb.congr_left (Eventually.of_forall fun n => by rw [hprod])
  have hDshift := hD.comp_tendsto (tendsto_add_atTop_nat 2)
  have hnshift : (fun n : ℕ => ((n : ℝ) + 2)) ~[atTop] fun n : ℕ => (n : ℝ) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop
      (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)
  have hnrpow := Asymptotics.IsEquivalent.rpow (r := (-(3 / 2 : ℝ)))
    (fun n : ℕ => Nat.cast_nonneg n) hnshift
  have hgeom : (fun n : ℕ => (alpha m)⁻¹ ^ (n + 2)) =
      fun n : ℕ => (alpha m)⁻¹ ^ 2 * (alpha m)⁻¹ ^ n := by
    funext n
    rw [pow_add]
    ring
  have hconst : (fun _n : ℕ => Real.sqrt ((analyticFactor m).eval (alpha m)) *
      (-(1 / (2 * Real.sqrt Real.pi)))) ~[atTop]
      (fun _n : ℕ => Real.sqrt ((analyticFactor m).eval (alpha m)) *
      (-(1 / (2 * Real.sqrt Real.pi)))) := IsEquivalent.refl
  have hgeomShift : (fun n : ℕ => (alpha m)⁻¹ ^ (n + 2)) ~[atTop]
      (fun n : ℕ => (alpha m)⁻¹ ^ 2 * (alpha m)⁻¹ ^ n) := by
    rw [hgeom]
  have hshiftMain :
      (fun n : ℕ => Real.sqrt ((analyticFactor m).eval (alpha m)) *
        (-(1 / (2 * Real.sqrt Real.pi)) *
          ((n + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * (alpha m)⁻¹ ^ (n + 2))) ~[atTop]
      (fun n : ℕ => Real.sqrt ((analyticFactor m).eval (alpha m)) *
          (-(1 / (2 * Real.sqrt Real.pi))) * (alpha m)⁻¹ ^ 2 *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) * (alpha m)⁻¹ ^ n) := by
    have h := (hconst.mul hnrpow).mul hgeomShift
    refine (h.congr_left (Eventually.of_forall fun n => ?_)).congr_right
      (Eventually.of_forall fun n => ?_)
    · rw [Nat.cast_add, Nat.cast_ofNat]
      simp only [Pi.mul_apply, Pi.pow_apply]
      ring
    · simp only [Pi.mul_apply, Pi.pow_apply]
      ring
  have hcoeffShift :
      (fun n : ℕ => PowerSeries.coeff (n + 2)
        (polynomialSqrtSeries (discriminantPolynomial m))) ~[atTop]
      (fun n : ℕ => Real.sqrt ((analyticFactor m).eval (alpha m)) *
          (-(1 / (2 * Real.sqrt Real.pi))) * (alpha m)⁻¹ ^ 2 *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) * (alpha m)⁻¹ ^ n) :=
    hDshift.trans hshiftMain
  have hscale : (fun _n : ℕ => (-1 / 2 : ℝ)) ~[atTop]
      (fun _n : ℕ => (-1 / 2 : ℝ)) := IsEquivalent.refl
  have hS := hscale.mul hcoeffShift
  refine (hS.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop m] with n hn
    change (-1 / 2 : ℝ) * PowerSeries.coeff (n + 2)
      (polynomialSqrtSeries (discriminantPolynomial m)) = S m n
    rw [S_eq_neg_half_coeff_sqrt m n hn]
  · filter_upwards with n
    change (-1 / 2 : ℝ) *
        (Real.sqrt ((analyticFactor m).eval (alpha m)) *
          (-(1 / (2 * Real.sqrt Real.pi))) * (alpha m)⁻¹ ^ 2 *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) * (alpha m)⁻¹ ^ n) =
      Real.sqrt (alpha m * Fx m (alpha m) (alpha m)⁻¹ /
        (2 * Real.pi * Fyy (alpha m))) *
          (n : ℝ) ^ (-(3 / 2 : ℝ)) * (alpha m)⁻¹ ^ n
    rw [← target_constant_eq m]
    have hα0 : alpha m ≠ 0 := hαpos.ne'
    have hπ0 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp
    ring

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
