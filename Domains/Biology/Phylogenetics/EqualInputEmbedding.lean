/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import MathlibExt.LinearAlgebra.Matrix.MatrixExpDetTrace
import Mathlib.Topology.UniformSpace.Matrix
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Equal-input embeddability in every dimension

`equalInput_embeddability` proves the embeddability criteria for equal-input Markov matrices,
including the logarithm formula, the dimension parity distinction, closure under multiplication,
and the characterization of equal-input generators.

Reference: M. Baake and J. Sumner, *Notes on Markov embedding*,
Linear Algebra Appl. 594 (2020), 262–299, Proposition 2.1 and Section 4.
-/

@[expose] public section

namespace WantedExt.Biology.EqualInputEmbeddingWanted

open ProbabilityTheory Polynomial

/-- **Embeddable Markov matrix.** A real $d \times d$ matrix $M$ is *embeddable* if $M = e^Q$ for
a Markov generator $Q$: a real $d \times d$ matrix whose off-diagonal entries are nonnegative and
whose rows sum to $0$. Then $M$ is the transition matrix at time $1$ of the time-homogeneous
continuous-time Markov chain with generator $Q$, whose transition matrix at time $t \ge 0$ is
$e^{tQ}$.

Source: M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra Appl. 594 (2020),
262–299 (not read); numbering of arXiv:1903.08736v2 (the version read), Section 2, p. 2. -/
def IsEmbeddable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ Q : Matrix (Fin d) (Fin d) ℝ, IsRateMatrix Q ∧ NormedSpace.exp Q = M

/-- **Equal-input matrix of a row.** For a row $(c_1, \dots, c_d)$ of real numbers with parameter
sum $c = c_1 + \dots + c_d$, the real $d \times d$ matrix $M_C = (1 - c)\,\mathbb{1} + C$, where
$\mathbb{1}$ is the identity matrix and $C$ is the matrix whose $d$ rows all equal
$(c_1, \dots, c_d)$.

Source: M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra Appl. 594 (2020),
262–299 (not read); numbering of arXiv:1903.08736v2 (the version read), Section 4, Eq. (8). -/
def equalInputMatrix {d : ℕ} (c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - ∑ i, c i) • (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.of fun _ j => c j

open Matrix Finset NormedSpace
open scoped BigOperators

variable {d : ℕ}

private def rowSum (c : Fin d → ℝ) : ℝ := ∑ i, c i

private def constantRows (c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun _ j => c j

private def generator (b : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  constantRows b - rowSum b • 1

private lemma rowSum_nonneg {c : Fin d → ℝ} (hc : ∀ i, 0 ≤ c i) : 0 ≤ rowSum c :=
  sum_nonneg fun i _ => hc i

private lemma rowSum_smul (a : ℝ) (b : Fin d → ℝ) : rowSum (a • b) = a * rowSum b := by
  simp [rowSum, mul_sum]

private lemma constantRows_smul (a : ℝ) (b : Fin d → ℝ) :
    constantRows (a • b) = a • constantRows b := by
  ext i j
  rfl

private lemma constantRows_mul (b c : Fin d → ℝ) :
    constantRows b * constantRows c = rowSum b • constantRows c := by
  ext i j
  simp [constantRows, rowSum, Matrix.mul_apply, sum_mul]

private lemma equalInput_eq (c : Fin d → ℝ) :
    equalInputMatrix c = (1 - rowSum c) • 1 + constantRows c := rfl

private lemma equalInput_offDiag (c : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) :
    equalInputMatrix c i j = c j := by
  simp [equalInput_eq, constantRows, Matrix.one_apply_ne hij]

private lemma equalInput_stochastic (c : Fin d → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hdiag : ∀ i, rowSum c ≤ 1 + c i) :
    equalInputMatrix c ∈ Matrix.rowStochastic ℝ (Fin d) := by
  apply Matrix.mem_rowStochastic_iff_sum.mpr
  constructor
  · intro i j
    rcases eq_or_ne i j with rfl | hij
    · simpa [equalInput_eq, constantRows] using (show 0 ≤ (1 - rowSum c) + c i by
        linarith [hdiag i])
    · rw [equalInput_offDiag c hij]
      exact hc j
  · intro i
    simp [equalInput_eq, constantRows, Matrix.one_apply, sum_add_distrib, rowSum]

private lemma generator_isRateMatrix (b : Fin d → ℝ) (hb : ∀ i, 0 ≤ b i) :
    IsRateMatrix (generator b) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simpa [generator, constantRows, Matrix.one_apply_ne hij] using hb j
  · simp [generator, constantRows, rowSum, sum_sub_distrib, Matrix.one_apply]

private lemma constantRows_shift_charpoly (b : Fin d → ℝ) (t : ℝ) (hd : 1 ≤ d) :
    (t • (1 : Matrix (Fin d) (Fin d) ℝ) + constantRows b).charpoly =
      (X - C (t + rowSum b)) * (X - C t) ^ (d - 1) := by
  have hrows : constantRows b = vecMulVec (1 : Fin d → ℝ) b := by
    ext i j
    simp [constantRows, vecMulVec]
  have hshift : t • (1 : Matrix (Fin d) (Fin d) ℝ) + constantRows b =
      constantRows b - Matrix.scalar _ (-t) := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    simp only [neg_smul, sub_neg_eq_add, add_comm]
  have hpow : ∀ x : ℝ[X], x ^ d = x * x ^ (d - 1) := fun x => by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  rw [hshift, Matrix.charpoly_sub_scalar, hrows, Matrix.charpoly_vecMulVec]
  simp only [Fintype.card_fin, dotProduct, Pi.one_apply, one_mul,
    Polynomial.smul_eq_C_mul, sub_comp, pow_comp, X_comp, mul_comp, C_comp, map_neg,
    ← sub_eq_add_neg, hpow (X - C t), ← sub_mul]
  congr 1
  rw [map_add]
  simp only [rowSum]
  ring

private lemma equalInput_charpoly (c : Fin d → ℝ) (hd : 1 ≤ d) :
    (equalInputMatrix c).charpoly = (X - C 1) * (X - C (1 - rowSum c)) ^ (d - 1) := by
  rw [equalInput_eq, constantRows_shift_charpoly _ _ hd, sub_add_cancel]

private lemma equalInput_injective (hd : 2 ≤ d) :
    Function.Injective (equalInputMatrix (d := d)) := by
  intro b c h
  funext j
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨i, hi⟩ := exists_ne j
  simpa only [equalInput_offDiag _ hi] using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) h

private lemma pow_succ_of_mul_self {A : Matrix (Fin d) (Fin d) ℝ} {s : ℝ}
    (hA : A * A = s • A) (k : ℕ) : A ^ (k + 1) = s ^ k • A := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, smul_mul_assoc, hA, smul_smul, pow_succ]

open scoped Matrix.Norms.Operator in
private lemma exp_smul_of_mul_self
    {𝕜 : Type*} [RCLike 𝕜] (P : Matrix (Fin d) (Fin d) 𝕜)
    (hP : P * P = P) (x : 𝕜) :
    exp (x • P) = 1 + (exp x - 1) • P := by
  have hp (k : ℕ) : P ^ (k + 1) = P := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hP]
  have hx := exp_series_hasSum_exp' (𝕂 := 𝕜) x
  have hs := (hasSum_nat_add_iff' 1).mpr hx
  have hs' : HasSum (fun k : ℕ => ((Nat.factorial (k + 1) : 𝕜)⁻¹ • x ^ (k + 1)) • P)
      ((exp x - 1) • P) := by
    simpa using hs.smul_const P
  have hterm (k : ℕ) : (Nat.factorial (k + 1) : 𝕜)⁻¹ • (x • P) ^ (k + 1) =
      ((Nat.factorial (k + 1) : 𝕜)⁻¹ • x ^ (k + 1)) • P := by
    rw [smul_pow, hp, smul_assoc]
  have hm := (hasSum_nat_add_iff' 1).mpr (exp_series_hasSum_exp' (𝕂 := 𝕜) (x • P))
  simp only [hterm] at hm
  have h := hm.unique hs'
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul] at h
  rw [← h, add_comm 1, sub_add_cancel]
  rfl

private lemma row_eq_zero {b : Fin d → ℝ} (hb : ∀ i, 0 ≤ b i) (hs : rowSum b = 0) :
    b = 0 := by
  funext i
  have hi : b i ≤ rowSum b := single_le_sum (fun j _ => hb j) (mem_univ i)
  exact le_antisymm (hi.trans_eq hs) (hb i)

private lemma constantRows_zero : constantRows (0 : Fin d → ℝ) = 0 := rfl

private lemma exp_generator {b : Fin d → ℝ} (hb : ∀ i, 0 ≤ b i) :
    exp (generator b) =
      equalInputMatrix (((1 - Real.exp (-rowSum b)) / rowSum b) • b) := by
  by_cases hs : rowSum b = 0
  · simp [row_eq_zero hb hs, generator, equalInput_eq, rowSum, constantRows_zero]
  · set s := rowSum b
    set P := s⁻¹ • constantRows b
    have hP : P * P = P := by
      dsimp only [P]
      rw [smul_mul_assoc, mul_smul_comm, constantRows_mul, smul_smul s⁻¹ (rowSum b)]
      rw [show s⁻¹ * rowSum b = 1 from inv_mul_cancel₀ hs, one_smul]
    have hG : generator b = (-s) • (1 - P) := by
      rw [smul_sub, show (-s) • P = -constantRows b by
        rw [show P = s⁻¹ • constantRows b from rfl, smul_smul, neg_mul,
          mul_inv_cancel₀ hs, neg_one_smul]]
      simp [generator, s, sub_eq_add_neg, add_comm]
    have hcompl : (1 - P) * (1 - P) = 1 - P := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hP, sub_self, sub_zero]
    rw [hG, exp_smul_of_mul_self _ hcompl, ← Real.exp_eq_exp_ℝ, equalInput_eq, rowSum_smul,
      constantRows_smul, div_mul_cancel₀ _ hs, smul_sub,
      show P = s⁻¹ • constantRows b from rfl]
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = (1 : ℝ) • 1 := (one_smul ℝ _).symm
    nth_rw 1 [h1]
    module

private lemma exp_log_generator {c : Fin d → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hp : 0 < rowSum c) (hs : rowSum c < 1) :
    let b := -(Real.log (1 - rowSum c) / rowSum c) • c
    (∀ i, 0 ≤ b i) ∧ exp (generator b) = equalInputMatrix c := by
  dsimp only
  have hz := hp.ne'
  set a := -(Real.log (1 - rowSum c) / rowSum c)
  have ha : 0 < a := neg_pos.mpr (div_neg_of_neg_of_pos
    (Real.log_neg (by linarith) (by linarith)) hp)
  have hn : ∀ i, 0 ≤ (a • c) i := fun i => mul_nonneg ha.le (hc i)
  refine ⟨hn, ?_⟩
  have htotal : rowSum (a • c) = -Real.log (1 - rowSum c) := by
    rw [rowSum_smul, show a = - (Real.log (1 - rowSum c) / rowSum c) from rfl,
      neg_mul, div_mul_cancel₀ _ hz]
  rw [exp_generator hn, htotal, neg_neg, Real.exp_log (by linarith), sub_sub_cancel, smul_smul]
  have hprod : rowSum c / (-Real.log (1 - rowSum c)) * a = 1 := by
    rw [show -Real.log (1 - rowSum c) = a * rowSum c by
      simpa only [rowSum_smul] using htotal.symm, div_mul_eq_mul_div, mul_comm (rowSum c) a,
      div_self (mul_ne_zero ha.ne' hz)]
  rw [hprod, one_smul]

private lemma equalInput_exists {c : Fin d → ℝ} (hc : ∀ i, 0 ≤ c i) (hs : rowSum c < 1) :
    ∃ b : Fin d → ℝ, (∀ i, 0 ≤ b i) ∧ exp (generator b) = equalInputMatrix c := by
  by_cases hz : rowSum c = 0
  · exact ⟨c, hc, by simp [row_eq_zero hc hz, generator, equalInput_eq, rowSum, constantRows_zero]⟩
  · exact ⟨_, exp_log_generator hc (lt_of_le_of_ne (rowSum_nonneg hc) (Ne.symm hz)) hs⟩

private lemma generator_determines (hd : 2 ≤ d) {b c : Fin d → ℝ}
    (hb : ∀ i, 0 ≤ b i) (he : exp (generator b) = equalInputMatrix c) :
    ((1 - Real.exp (-rowSum b)) / rowSum b) • b = c ∧
      rowSum c = 1 - Real.exp (-rowSum b) := by
  have hrow := equalInput_injective hd ((exp_generator hb).symm.trans he)
  refine ⟨hrow, ?_⟩
  by_cases hs : rowSum b = 0
  · rw [← hrow, rowSum_smul, hs]
    simp
  · rw [← hrow, rowSum_smul, div_mul_cancel₀ _ hs]

private lemma generator_unique (hd : 2 ≤ d) {c b b' : Fin d → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, 0 ≤ b' i)
    (he : exp (generator b) = equalInputMatrix c)
    (he' : exp (generator b') = equalInputMatrix c) : generator b = generator b' := by
  obtain ⟨hr, hs⟩ := generator_determines hd hb he
  obtain ⟨hr', hs'⟩ := generator_determines hd hb' he'
  have hsum : rowSum b = rowSum b' := by
    have h := Real.exp_injective (show Real.exp (-rowSum b) = Real.exp (-rowSum b') by linarith)
    exact neg_injective h
  by_cases hz : rowSum b = 0
  · rw [row_eq_zero hb hz, row_eq_zero hb' (hsum ▸ hz)]
  · have hf : (1 - Real.exp (-rowSum b)) / rowSum b ≠ 0 := by
      have hp := lt_of_le_of_ne (rowSum_nonneg hb) (Ne.symm hz)
      exact div_ne_zero (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp)).ne') hz
    rw [← hsum] at hr'
    exact congrArg generator ((smul_right_injective (Fin d → ℝ) hf) (hr.trans hr'.symm))

private lemma generator_log_sum (c : Fin d → ℝ) (hp : 0 < rowSum c) (hs : rowSum c < 1) :
    HasSum (fun k : ℕ => ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) • (equalInputMatrix c - 1) ^ (k + 1))
      (-(Real.log (1 - rowSum c) / rowSum c) • generator c) := by
  have hM : equalInputMatrix c - 1 = generator c := by
    rw [equalInput_eq, sub_smul, one_smul]
    unfold generator
    abel
  have hG : generator c * generator c = -rowSum c • generator c := by
    simp only [generator, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      constantRows_mul, neg_smul, smul_sub]
    abel
  have hlog := ((Real.hasSum_pow_div_log_of_abs_lt_one
    (show |rowSum c| < 1 by rwa [abs_of_pos hp])).mul_left (rowSum c)⁻¹).smul_const (generator c)
  have hterm (k : ℕ) : (-1 : ℝ) ^ k / ((k : ℝ) + 1) * (-rowSum c) ^ k =
      (rowSum c)⁻¹ * (rowSum c ^ (k + 1) / ((k : ℝ) + 1)) := by
    rw [show -rowSum c = (-1) * rowSum c by ring, mul_pow, pow_succ']
    field_simp
    ring_nf
    simp
  simp only [hM, pow_succ_of_mul_self hG, smul_smul, hterm]
  convert hlog using 1
  congr 1
  ring

private lemma equalInput_mul (b c : Fin d → ℝ) :
    equalInputMatrix b * equalInputMatrix c =
      equalInputMatrix (c + (1 - rowSum c) • b) := by
  have hadd : rowSum (c + (1 - rowSum c) • b) =
      rowSum c + (1 - rowSum c) * rowSum b := by
    simp [rowSum, sum_add_distrib, mul_sum]
  have hrows : constantRows (c + (1 - rowSum c) • b) =
      constantRows c + (1 - rowSum c) • constantRows b := rfl
  simp only [equalInput_eq, hadd, hrows, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, constantRows_mul]
  module

private lemma generator_characterization (hd : 2 ≤ d) (Q : Matrix (Fin d) (Fin d) ℝ) (s : ℝ)
    (hQ : IsRateMatrix Q) (hs : 0 < s) (hquad : Q * Q = -s • Q) :
    Q.charpoly.rootMultiplicity 0 = 1 ↔
      ∃ b : Fin d → ℝ, (∀ i, 0 ≤ b i) ∧ rowSum b = s ∧ Q = constantRows b - s • 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  classical
  constructor
  · intro hroot
    let f : Module.End ℝ (Fin d → ℝ) := Matrix.toLin' Q
    let W := Submodule.span ℝ ({(1 : Fin d → ℝ)} : Set (Fin d → ℝ))
    have h1 : (1 : Fin d → ℝ) ≠ 0 := by
      intro h
      simpa using congrFun h (Classical.choice inferInstance : Fin d)
    have hsub : W ≤ f.eigenspace 0 := by
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact Module.End.mem_eigenspace_iff.mpr (by simpa [f] using hQ.mulVec_one)
    have hdim := f.finrank_eigenspace_le 0
    rw [show f.charpoly = Q.charpoly from Matrix.charpoly_toLin' Q, hroot] at hdim
    have heq : W = f.eigenspace 0 :=
      Submodule.eq_of_le_of_finrank_le hsub (by rwa [finrank_span_singleton h1])
    let B := Q + s • 1
    have hQB : Q * B = 0 := by
      rw [mul_add, mul_smul_comm, mul_one, hquad, neg_smul, neg_add_cancel]
    let i₀ : Fin d := Classical.choice inferInstance
    let b : Fin d → ℝ := B i₀
    have hrows : B = constantRows b := by
      ext i j
      have hcol : B.col j ∈ f.eigenspace 0 := by
        apply Module.End.mem_eigenspace_iff.mpr
        ext k
        simpa [f, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col] using
          congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k j) hQB
      rw [← heq] at hcol
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hcol
      have hentry (k : Fin d) : a = B k j := by
        simpa [Matrix.col] using congrFun ha k
      exact (hentry i).symm.trans (hentry i₀)
    have htotal : rowSum b = s := by
      have hsum : ∑ j, B i₀ j = s := by
        simp [B, sum_add_distrib, Matrix.one_apply, hQ.sum_row]
      simpa [rowSum, b] using hsum
    refine ⟨b, fun j => ?_, htotal, ?_⟩
    · have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
      obtain ⟨i, hi⟩ := exists_ne j
      have hij : B i j = b j := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) hrows
      rw [← hij]
      simpa [B, Matrix.one_apply_ne hi] using hQ.nonneg_of_ne hi
    · rw [← hrows]
      simp [B]
  · rintro ⟨b, -, hb, rfl⟩
    rw [sub_eq_add_neg, ← neg_smul, add_comm, constantRows_shift_charpoly _ _ (by omega), hb,
      neg_add_cancel, ← count_roots,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero _))),
      roots_X_sub_C, roots_pow, roots_X_sub_C]
    simp [hs.ne']

open scoped Matrix.Norms.Operator in
private lemma map_exp_complex (A : Matrix (Fin d) (Fin d) ℝ) :
    (exp A).map Complex.ofReal = exp (A.map Complex.ofReal) := by
  let f := Complex.ofRealHom.mapMatrix (m := Fin d)
  have hf : Continuous f :=
    continuous_pi fun i => continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (continuous_apply i))
  exact NormedSpace.map_exp f hf A

private lemma diagonal_exp_of_upperTriangular (T : Matrix (Fin d) (Fin d) ℂ)
    (hT : T.IsUpperTriangular) (i : Fin d) : exp T i i = Complex.exp (T i i) := by
  let := Matrix.linftyOpNormedRing (n := Fin d) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := Fin d) (α := ℂ)
  have hpow (k : ℕ) : (T ^ k) i i = (T i i) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with h | h
        · rw [hT.pow k h, zero_mul]
        · rw [hT h, mul_zero]
      · simp
  have h₁ := Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℂ) T) i) i
  have h₂ := exp_series_hasSum_exp' (𝕂 := ℂ) (T i i)
  simp only [Matrix.smul_apply, hpow] at h₁
  rw [Complex.exp_eq_exp_ℂ]
  exact h₁.unique h₂

-- The quotient induction is adapted from the ATLAS triangularization proof.
private lemma exists_upperTriangular_basis
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (f : Module.End ℂ V)
    (hdim : Module.finrank ℂ V = n) :
    ∃ b : Module.Basis (Fin n) ℂ V,
      (LinearMap.toMatrix b b f).IsUpperTriangular := by
  induction n generalizing V with
  | zero =>
      let b := Module.finBasisOfFinrankEq ℂ V hdim
      refine ⟨b, ?_⟩
      intro i
      exact Fin.elim0 i
  | succ n ih =>
      have hfin : 0 < Module.finrank ℂ V := by omega
      let nontrivialV : Nontrivial V := Module.finrank_pos_iff.mp hfin
      obtain ⟨μ, hμ⟩ := f.exists_eigenvalue
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hμ
      have hfv : f v = μ • v := Module.End.mem_eigenspace_iff.mp hv
      let W : Submodule ℂ V := ℂ ∙ v
      have hfW : W ≤ W.comap f := by
        change ℂ ∙ v ≤ (ℂ ∙ v).comap f
        rw [Submodule.span_singleton_le_iff_mem]
        change f v ∈ ℂ ∙ v
        rw [hfv]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
      let fQ : Module.End ℂ (V ⧸ W) := W.mapQ W f hfW
      have hWdim : Module.finrank ℂ W = 1 := by
        simpa only [W] using finrank_span_singleton hv0
      have hQdim : Module.finrank ℂ (V ⧸ W) = n := by
        have hrank := W.finrank_quotient_add_finrank
        omega
      obtain ⟨bQ, hbQ⟩ := ih fQ hQdim
      let bW : Module.Basis (Fin 1) ℂ W := Module.finBasisOfFinrankEq ℂ W hWdim
      let bS : Module.Basis (Fin 1 ⊕ Fin n) ℂ V := bW.sumQuot bQ
      let e : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) :=
        finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
      refine ⟨bS.reindex e, ?_⟩
      intro i j hji
      obtain ⟨i | i, rfl⟩ := e.surjective i
      · obtain ⟨j | j, rfl⟩ := e.surjective j
        · have : i = j := Subsingleton.elim _ _
          subst j
          exact (lt_irrefl _ hji).elim
        · change 1 + j.val < i.val at hji
          omega
      · obtain ⟨j | j, rfl⟩ := e.surjective j
        · simp only [LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
            Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
          dsimp only [bS]
          rw [Module.Basis.sumQuot_inl]
          exact bW.sumQuot_repr_inr_of_mem bQ _ (hfW (bW j).property) i
        · have hji' : j < i := by
            change 1 + j.val < 1 + i.val at hji
            omega
          simp only [LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
            Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
          dsimp only [bS]
          rw [Module.Basis.sumQuot_repr_inr, Submodule.mkQ_apply]
          have hmap :
              Submodule.Quotient.mk (f ((bW.sumQuot bQ) (Sum.inr j))) =
                fQ (Submodule.Quotient.mk ((bW.sumQuot bQ) (Sum.inr j))) := by
            simpa only [fQ] using
              (Submodule.mapQ_apply W W f ((bW.sumQuot bQ) (Sum.inr j))).symm
          rw [hmap, Module.Basis.sumQuot_inr]
          simpa only [LinearMap.toMatrix_apply] using hbQ hji'

private lemma roots_exp (A : Matrix (Fin d) (Fin d) ℂ) :
    (exp A).charpoly.roots = A.charpoly.roots.map Complex.exp := by
  let e := Pi.basisFun ℂ (Fin d)
  let f : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' A
  obtain ⟨b, hb⟩ := exists_upperTriangular_basis (n := d) f (by simp)
  let T := LinearMap.toMatrix b b f
  have hT : T.IsUpperTriangular := hb
  let u : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
    ⟨e.toMatrix b, b.toMatrix e, e.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip e⟩
  have hchange : (u : Matrix (Fin d) (Fin d) ℂ) * T * (↑(u⁻¹) : Matrix (Fin d) (Fin d) ℂ) = A := by
    change e.toMatrix b * LinearMap.toMatrix b b f * b.toMatrix e = A
    rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact LinearMap.toMatrix'_toLin' A
  rw [← hchange, Matrix.exp_units_conj, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj, Matrix.charpoly_units_conj]
  have hroots (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsUpperTriangular) :
      M.charpoly.roots = univ.val.map (fun i => M i i) := by
    rw [Matrix.charpoly_of_isUpperTriangular M hM,
      roots_prod _ _ (prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero (M i i))]
    simp_rw [roots_X_sub_C, Multiset.bind_singleton]
  rw [hroots _ hT.exp, hroots _ hT, Multiset.map_map]
  simp only [Function.comp_def, diagonal_exp_of_upperTriangular T hT]

private lemma spectrum_exp_complex (A : Matrix (Fin d) (Fin d) ℂ) :
    spectrum ℂ (exp A) = Complex.exp '' spectrum ℂ A := by
  ext μ
  simp only [Set.mem_image, Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, roots_exp, Multiset.mem_map]

private lemma det_exp_real (Q : Matrix (Fin d) (Fin d) ℝ) :
    (exp Q).det = Real.exp Q.trace := by
  apply Complex.ofReal_injective
  change Complex.ofRealHom (exp Q).det = _
  rw [Complex.ofRealHom.map_det]
  change ((exp Q).map Complex.ofReal).det = _
  rw [map_exp_complex,
    MathlibExt.LinearAlgebra.Matrix.MatrixExpDetTraceWanted.matrix_det_exp_eq_exp_trace,
    Complex.ofReal_exp]
  congr 1
  exact (map_sum Complex.ofRealHom _ _).symm

private lemma rate_spectrum_re_neg {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsRateMatrix Q) {z : ℂ} (hz : z ∈ spectrum ℂ (Q.map Complex.ofReal)) (hn : z ≠ 0) :
    z.re < 0 := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  change ‖z - (Q i i : ℂ)‖ ≤ ∑ j ∈ univ.erase i, ‖(Q i j : ℂ)‖ at hi
  simp_rw [Complex.norm_real, Real.norm_eq_abs] at hi
  have hsum : ∑ j ∈ univ.erase i, |Q i j| = -Q i i := by
    rw [hQ.diag_eq i, neg_neg]
    exact sum_congr rfl fun j hj => abs_of_nonneg (hQ.nonneg_of_ne (ne_of_mem_erase hj).symm)
  rw [hsum] at hi
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hsq
  have hdiag := hQ.diag_nonpos i
  by_contra! hre
  have hzr : z.re = 0 := by nlinarith [mul_nonneg hre (neg_nonneg.mpr hdiag), sq_nonneg z.im]
  have hzi : z.im = 0 := by rw [hzr] at hsq; nlinarith
  exact hn (Complex.ext (by simpa using hzr) (by simpa using hzi))

-- Conjugation pairs the logarithms of a negative root, with their multiplicities.
private lemma even_negative_rootMultiplicity (Q : Matrix (Fin d) (Fin d) ℝ)
    {μ : ℝ} (hμ : μ < 0) : Even ((exp Q).charpoly.rootMultiplicity μ) := by
  classical
  let p := (Q.map Complex.ofReal).charpoly
  let r := p.roots.filter (fun z => (μ : ℂ) = Complex.exp z)
  have hmult : (exp Q).charpoly.rootMultiplicity μ = r.card := by
    rw [eq_rootMultiplicity_map (f := Complex.ofRealHom) Complex.ofReal_injective,
      ← Matrix.charpoly_map (exp Q) Complex.ofRealHom]
    change (exp Q |>.map Complex.ofReal).charpoly.rootMultiplicity (μ : ℂ) = _
    rw [map_exp_complex, ← count_roots, roots_exp, Multiset.count_eq_card_filter_eq,
      Multiset.filter_map, Multiset.card_map]
    rfl
  have hp : p.map (starRingEnd ℂ) = p := by
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j
    exact Complex.conj_ofReal (Q i j)
  have hroots : p.roots.map (starRingEnd ℂ) = p.roots :=
    ((IsAlgClosed.splits p).roots_map_of_injective (starRingEnd ℂ).injective).symm.trans
      (congrArg Polynomial.roots hp)
  have hconj (z : ℂ) :
      ((μ : ℂ) = Complex.exp ((starRingEnd ℂ) z)) ↔ (μ : ℂ) = Complex.exp z := by
    rw [Complex.exp_conj]
    conv_lhs => lhs; rw [← Complex.conj_ofReal μ]
    exact (starRingEnd ℂ).injective.eq_iff
  have hr : r.map (starRingEnd ℂ) = r := by
    have h := congrArg (Multiset.filter (fun z => (μ : ℂ) = Complex.exp z)) hroots
    rw [Multiset.filter_map] at h
    have hfilter : p.roots.filter ((fun z => (μ : ℂ) = Complex.exp z) ∘ starRingEnd ℂ) = r :=
      Multiset.filter_congr fun z _ => hconj z
    rwa [hfilter] at h
  have him (z : ℂ) (hz : z ∈ r) : z.im ≠ 0 := by
    intro hi
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
    have he := (Multiset.mem_filter.mp hz).2
    rw [hz', ← Complex.ofReal_exp] at he
    exact (not_lt_of_ge (Real.exp_pos z.re).le) ((Complex.ofReal_injective he) ▸ hμ)
  have hcard : (r.filter (fun z => 0 < z.im)).card =
      (r.filter (fun z => ¬0 < z.im)).card := by
    calc
      _ = ((r.map (starRingEnd ℂ)).filter (fun z => 0 < z.im)).card := by rw [hr]
      _ = _ := by
        rw [Multiset.filter_map, Multiset.card_map]
        congr 1
        apply Multiset.filter_congr
        intro z hz
        change 0 < -(z.im) ↔ ¬0 < z.im
        constructor <;> intro h
        · exact fun h' => by linarith
        · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (him z hz))
  rw [hmult]
  refine ⟨(r.filter (fun z => 0 < z.im)).card, ?_⟩
  nth_rw 2 [hcard]
  rw [← Multiset.card_add, Multiset.filter_add_not]

private lemma rate_exp_conditions (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : IsRateMatrix Q) :
    spectrum ℂ ((exp Q).map Complex.ofReal) = Complex.exp '' spectrum ℂ (Q.map Complex.ofReal) ∧
      0 < (exp Q).det ∧ (exp Q).det ≤ 1 ∧ ((exp Q).det = 1 → exp Q = 1) ∧
      (∀ μ ∈ spectrum ℂ ((exp Q).map Complex.ofReal), μ ≠ 1 → ‖μ‖ < 1) ∧
      ∀ μ : ℝ, μ < 0 → Even ((exp Q).charpoly.rootMultiplicity μ) := by
  have hspec := (congrArg (spectrum ℂ) (map_exp_complex Q)).trans (spectrum_exp_complex _)
  have ht : Q.trace ≤ 0 := sum_nonpos fun i _ => hQ.diag_nonpos i
  refine ⟨hspec, ?_, ?_, ?_, ?_, fun μ hμ => even_negative_rootMultiplicity Q hμ⟩
  · rw [det_exp_real]
    exact Real.exp_pos _
  · rw [det_exp_real]
    exact Real.exp_le_one_iff.mpr ht
  · rw [det_exp_real, Real.exp_eq_one_iff]
    intro ht0
    have hd (i : Fin d) : Q i i = 0 := by
      have hle : -Q i i ≤ ∑ j, -Q j j :=
        single_le_sum (fun j _ => neg_nonneg.mpr (hQ.diag_nonpos j)) (mem_univ i)
      rw [sum_neg_distrib] at hle
      change -Q i i ≤ -Q.trace at hle
      rw [ht0, neg_zero] at hle
      linarith [hQ.diag_nonpos i]
    have hzero : Q = 0 := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · exact hd i
      · have hle : Q i j ≤ ∑ k ∈ univ.erase i, Q i k :=
          single_le_sum (fun k hk => hQ.nonneg_of_ne (ne_of_mem_erase hk).symm)
            (mem_erase.mpr ⟨hij.symm, mem_univ _⟩)
        change Q i j = 0
        linarith [hQ.diag_eq i, hd i, hQ.nonneg_of_ne hij]
    rw [hzero, exp_zero]
  · intro μ hμ hne
    rw [hspec] at hμ
    obtain ⟨z, hz, rfl⟩ := hμ
    rw [Complex.norm_exp]
    refine Real.exp_lt_one_iff.mpr (rate_spectrum_re_neg hQ hz fun h => hne ?_)
    simp [h]

private def pairRotation (k : ℕ) : Module.End ℝ (Fin (k + k) → ℝ) where
  toFun x i := match (finSumFinEquiv (m := k) (n := k)).symm i with
    | Sum.inl j => -x (finSumFinEquiv (Sum.inr j))
    | Sum.inr j => x (finSumFinEquiv (Sum.inl j))
  map_add' x y := by
    ext i
    dsimp
    split <;> simp [add_comm]
  map_smul' a x := by
    ext i
    dsimp
    split <;> simp

private lemma pairRotation_sq (k : ℕ) (x : Fin (k + k) → ℝ) :
    pairRotation k (pairRotation k x) = -x := by
  funext i
  let e := finSumFinEquiv (m := k) (n := k)
  have hi := e.apply_symm_apply i
  change (match e.symm i with
    | Sum.inl j => -pairRotation k x (e (Sum.inr j))
    | Sum.inr j => pairRotation k x (e (Sum.inl j))) = -x i
  cases h : e.symm i with
  | inl j =>
    change - (match e.symm (e (Sum.inr j)) with
      | Sum.inl l => -x (e (Sum.inr l))
      | Sum.inr l => x (e (Sum.inl l))) = -x i
    rw [e.symm_apply_apply]
    simpa only [h] using congrArg (fun l => -x l) hi
  | inr j =>
    change (match e.symm (e (Sum.inl j)) with
      | Sum.inl l => -x (e (Sum.inr l))
      | Sum.inr l => x (e (Sum.inl l))) = -x i
    rw [e.symm_apply_apply]
    simpa only [h] using congrArg (fun l => -x l) hi

private def zeroSumLift (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ where
  toFun x := Fin.cons (-∑ i, x i) x
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sum_add_distrib, add_comm]
    · simp
  map_smul' a x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [mul_sum, Pi.smul_apply, smul_eq_mul]
    · simp

private lemma sum_zeroSumLift (n : ℕ) (x : Fin n → ℝ) : rowSum (zeroSumLift n x) = 0 := by
  simp [rowSum, zeroSumLift, Fin.sum_univ_succ]

private lemma zeroSumLift_tail {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : rowSum x = 0) :
    zeroSumLift n (fun i => x i.succ) = x := by
  have h := hx
  simp only [rowSum, Fin.sum_univ_succ] at h
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [zeroSumLift] using (neg_eq_of_add_eq_zero_left h)
  · simp [zeroSumLift]

-- Pair the tail coordinates of the zero-sum subspace, then restore its first coordinate.
private lemma uniformProjection_rotation (k : ℕ) :
    let n := k + k + 1
    let P := constantRows (fun _ : Fin n => (n : ℝ)⁻¹)
    ∃ J : Matrix (Fin n) (Fin n) ℝ,
      J * J = -(1 - P) ∧ (1 - P) * J = J ∧ J * (1 - P) = J ∧ J *ᵥ 1 = 0 := by
  dsimp only
  let n := k + k + 1
  let P := constantRows (fun _ : Fin n => (n : ℝ)⁻¹)
  let D : Matrix (Fin n) (Fin n) ℝ := 1 - P
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hconst (x : Fin n → ℝ) : P *ᵥ x = fun _ => (n : ℝ)⁻¹ * rowSum x := by
    funext i
    simp [P, constantRows, Matrix.mulVec, dotProduct, rowSum, mul_sum]
  have hones : D *ᵥ 1 = 0 := by
    ext i
    simp [D, sub_mulVec, hconst, rowSum, hn]
  have hD (x : Fin n → ℝ) : rowSum (D *ᵥ x) = 0 := by
    simp only [D, sub_mulVec, one_mulVec, hconst, rowSum, Pi.sub_apply, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self]
  have hfix (x : Fin n → ℝ) (hx : rowSum x = 0) : D *ᵥ x = x := by
    rw [show D = 1 - P from rfl, sub_mulVec, one_mulVec, hconst, hx, mul_zero]
    exact sub_zero x
  let tail : (Fin n → ℝ) →ₗ[ℝ] Fin (k + k) → ℝ :=
    LinearMap.funLeft ℝ ℝ Fin.succ
  let f : Module.End ℝ (Fin n → ℝ) :=
    (zeroSumLift (k + k)).comp ((pairRotation k).comp (tail.comp (Matrix.toLin' D)))
  let J := Matrix.toLinAlgEquiv'.symm f
  have hJ (x : Fin n → ℝ) :
      J *ᵥ x = zeroSumLift (k + k) (pairRotation k (fun i => (D *ᵥ x) i.succ)) := by
    change Matrix.toLinAlgEquiv' J x = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  have hJsum (x : Fin n → ℝ) : rowSum (J *ᵥ x) = 0 := by
    rw [hJ, sum_zeroSumLift]
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec, neg_mulVec, hJ, hfix _ (hJsum x), hJ]
    simp only [zeroSumLift, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ]
    change zeroSumLift (k + k) (pairRotation k (pairRotation k (fun i => (D *ᵥ x) i.succ))) =
      -(D *ᵥ x)
    rw [pairRotation_sq, map_neg, zeroSumLift_tail (hD x)]
  · exact Matrix.mulVec_injective (funext fun x => by
      rw [← mulVec_mulVec, hfix _ (hJsum x)])
  · exact Matrix.mulVec_injective (funext fun x => by
      rw [← mulVec_mulVec, hJ, hfix _ (hD x), ← hJ])
  · rw [hJ, hones]
    change zeroSumLift (k + k) (pairRotation k 0) = 0
    rw [map_zero, map_zero]

private lemma exp_pi_rotation (D J : Matrix (Fin d) (Fin d) ℂ) (hD : D * D = D)
    (hJ : J * J = -D) (hDJ : D * J = J) (hJD : J * D = J) :
    exp ((Real.pi : ℂ) • J) = 1 - (2 : ℂ) • D := by
  -- The two complementary projections resolve the rotation into its two complex eigenvalues.
  let K := (-Complex.I) • J
  have hK : K * K = D := by
    rw [show K = (-Complex.I) • J from rfl, smul_mul_assoc, mul_smul_comm, hJ,
      smul_smul, neg_mul_neg, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  have hDK : D * K = K := by simp [K, hDJ]
  have hKD : K * D = K := by simp [K, hJD]
  have hIK : Complex.I • K = J := by
    rw [show K = (-Complex.I) • J from rfl, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  let U := (1 / 2 : ℂ) • (D + K)
  let V := (1 / 2 : ℂ) • (D - K)
  have hU : U * U = U := by
    simp only [U, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hD, hDK, hKD, hK]
    module
  have hV : V * V = V := by
    simp only [V, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hD, hDK, hKD, hK]
    module
  have hUV : U * V = 0 := by
    simp only [U, V, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, hD, hDK, hKD, hK]
    module
  have hVU : V * U = 0 := by
    simp only [U, V, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, hD, hDK, hKD, hK]
    module
  let x : ℂ := Real.pi * Complex.I
  have hx : exp x = -1 := by
    rw [← Complex.exp_eq_exp_ℂ]
    exact Complex.exp_pi_mul_I
  have hnx : exp (-x) = -1 := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_neg, Complex.exp_eq_exp_ℂ, hx, inv_neg, inv_one]
  have hsplit : x • U + (-x) • V = (Real.pi : ℂ) • J := by
    rw [← hIK, smul_smul]
    dsimp only [U, V, x]
    module
  have huv : Commute U V := hUV.trans hVU.symm
  rw [← hsplit, Matrix.exp_add_of_commute _ _ ((huv.smul_left x).smul_right _),
    exp_smul_of_mul_self _ hU, exp_smul_of_mul_self _ hV, hx, hnx]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  rw [hUV, smul_zero, add_zero]
  dsimp only [U, V]
  module

private lemma odd_equalInput_exists (hd : 2 ≤ d) (hodd : Odd d) :
    ∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, rowSum c ≤ 1 + c i) ∧
      1 ≤ rowSum c ∧ IsEmbeddable (equalInputMatrix c) := by
  obtain ⟨k, hk⟩ := hodd
  have he : d = k + k + 1 := by omega
  clear hk
  subst d
  let n := k + k + 1
  let P := constantRows (fun _ : Fin n => (n : ℝ)⁻¹)
  let D : Matrix (Fin n) (Fin n) ℝ := 1 - P
  obtain ⟨J, hJ, hDJ, hJD, hJone⟩ := uniformProjection_rotation k
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hPinv : rowSum (fun _ : Fin n => (n : ℝ)⁻¹) = 1 := by simp [rowSum, hn.ne']
  have hPP : P * P = P := by
    calc
      P * P = rowSum (fun _ : Fin n => (n : ℝ)⁻¹) • P := constantRows_mul _ _
      _ = P := by rw [hPinv, one_smul]
  have hDD : D * D = D := by
    dsimp only [D]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hPP, sub_self, sub_zero]
  have hD1 : D *ᵥ 1 = 0 := by
    ext i
    simp [D, P, constantRows, Matrix.mulVec, dotProduct, Matrix.one_apply, hn.ne']
  let s : ℝ := n * (∑ i : Fin n, ∑ j : Fin n, |Real.pi * J i j|)
  have hrate (i j : Fin n) : |Real.pi * J i j| ≤ s * (n : ℝ)⁻¹ := by
    have hinner (i : Fin n) : 0 ≤ ∑ j : Fin n, |Real.pi * J i j| :=
      sum_nonneg fun j _ => abs_nonneg _
    have h₁ := single_le_sum (fun (l : Fin n) _ => abs_nonneg (Real.pi * J i l)) (mem_univ j)
    have h₂ := single_le_sum (fun (l : Fin n) _ => hinner l) (mem_univ i)
    have hs : s * (n : ℝ)⁻¹ = ∑ i : Fin n, ∑ j : Fin n, |Real.pi * J i j| := by
      dsimp only [s]
      rw [mul_comm (n : ℝ), mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
    rw [hs]
    exact h₁.trans h₂
  let Q := (-s) • D + Real.pi • J
  have hQ : IsRateMatrix Q := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simp only [Q, D, P, constantRows, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, Matrix.of_apply, smul_eq_mul, zero_sub, neg_mul_neg]
      linarith [hrate i j, neg_abs_le (Real.pi * J i j)]
    · have hzero : Q *ᵥ 1 = 0 := by rw [show Q = (-s) • D + Real.pi • J from rfl,
        add_mulVec, smul_mulVec, smul_mulVec, hD1, hJone, smul_zero, smul_zero, add_zero]
      simpa [Matrix.mulVec, dotProduct] using congrFun hzero i
  have hrot : exp (Real.pi • J) = 1 - (2 : ℝ) • D := by
    let f := Complex.ofRealHom.mapMatrix (m := Fin n)
    have hf : Function.Injective f := fun A B h => by
      ext i j
      exact Complex.ofReal_injective (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h)
    apply hf
    change (exp (Real.pi • J)).map Complex.ofReal = f (1 - (2 : ℝ) • D)
    have hsmul (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : f (a • A) = (a : ℂ) • f A := by
      ext i j
      exact Complex.ofReal_mul _ _
    rw [map_exp_complex]
    change exp (f (Real.pi • J)) = f (1 - (2 : ℝ) • D)
    rw [hsmul, map_sub, map_one, hsmul, Complex.ofReal_ofNat]
    apply exp_pi_rotation
    · rw [← map_mul, hDD]
    · rw [← map_mul, hJ, map_neg]
    · rw [← map_mul, hDJ]
    · rw [← map_mul, hJD]
  have hexp : exp Q = 1 - (1 + Real.exp (-s)) • D := by
    rw [show Q = (-s) • D + Real.pi • J from rfl, Matrix.exp_add_of_commute _ _
      (((show Commute D J from hDJ.trans hJD.symm).smul_left (-s)).smul_right Real.pi),
      hrot, exp_smul_of_mul_self D hDD, ← Real.exp_eq_exp_ℝ]
    simp only [add_mul, mul_sub, one_mul, smul_mul_assoc, mul_smul_comm, mul_one, hDD]
    module
  let c : Fin n → ℝ := (1 + Real.exp (-s)) • (fun _ : Fin n => (n : ℝ)⁻¹)
  have hc : rowSum c = 1 + Real.exp (-s) := by
    rw [rowSum_smul, hPinv, mul_one]
  have heq : exp Q = equalInputMatrix c := by
    rw [hexp, equalInput_eq, hc, show c = _ from rfl, constantRows_smul, show D = 1 - P from rfl]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = (1 : ℝ) • 1 := (one_smul ℝ _).symm
    nth_rw 1 [h1]
    change (1 : ℝ) • 1 - (1 + Real.exp (-s)) • (1 - P) =
      (1 - (1 + Real.exp (-s))) • 1 + (1 + Real.exp (-s)) • P
    module
  refine ⟨c, fun i => mul_nonneg (by linarith [Real.exp_pos (-s)]) (inv_nonneg.mpr hn.le),
    fun i => ?_, ?_, ⟨Q, hQ, heq⟩⟩
  · have hi := hQ.ctmcTransition_nonneg (t := 1) zero_le_one i i
    rw [ctmcTransition, one_smul, heq, equalInput_eq] at hi
    simp only [constantRows, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at hi
    linarith
  · rw [hc]
    linarith [Real.exp_pos (-s)]

private lemma generator_smul (a : ℝ) (b : Fin d → ℝ) :
    generator (a • b) = a • generator b := by
  simp only [generator, rowSum_smul, constantRows_smul, smul_sub, smul_smul]

private lemma equalInput_zero : equalInputMatrix (0 : Fin d → ℝ) = 1 := by
  simp [equalInput_eq, rowSum, constantRows_zero]

private lemma equalInput_embeddable_of_sum_lt_one {c : Fin d → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hs : rowSum c < 1) : IsEmbeddable (equalInputMatrix c) := by
  obtain ⟨b, hb, he⟩ := equalInput_exists hc hs
  exact ⟨generator b, generator_isRateMatrix b hb, he⟩

private lemma equalInput_nonunit_of_sum_one (hd : 2 ≤ d) {c : Fin d → ℝ} (hc : rowSum c = 1) :
    ¬IsEmbeddable (equalInputMatrix c) := by
  rintro ⟨Q, -, he⟩
  have hunit := spectrum.zero_notMem ℝ (Matrix.isUnit_exp Q)
  apply hunit
  rw [he, Matrix.mem_spectrum_iff_isRoot_charpoly, equalInput_charpoly _ (by omega), hc]
  simp [Polynomial.IsRoot, show d - 1 ≠ 0 by omega]

private lemma equalInput_multiplicity (hd : 1 ≤ d) {c : Fin d → ℝ} (hc : rowSum c ≠ 0) :
    (equalInputMatrix c).charpoly.rootMultiplicity (1 - rowSum c) = d - 1 := by
  classical
  have hne : 1 - rowSum c ≠ 1 := by intro he; apply hc; linarith
  rw [equalInput_charpoly c hd, ← count_roots,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero _))),
    roots_X_sub_C, roots_pow, roots_X_sub_C]
  simp [hne]

private lemma even_embeddable_iff (hd : 2 ≤ d) (hEven : Even d) {c : Fin d → ℝ}
    (hc : ∀ i, 0 ≤ c i) : IsEmbeddable (equalInputMatrix c) ↔ rowSum c < 1 := by
  refine ⟨fun he => ?_, equalInput_embeddable_of_sum_lt_one hc⟩
  by_contra! h
  rcases eq_or_lt_of_le h with hs | hs
  · exact equalInput_nonunit_of_sum_one hd hs.symm he
  · obtain ⟨Q, -, hQ⟩ := he
    have hm := even_negative_rootMultiplicity Q (show 1 - rowSum c < 0 by linarith)
    rw [hQ, equalInput_multiplicity (by omega) (show rowSum c ≠ 0 by linarith)] at hm
    exact (Nat.not_even_iff_odd.mpr (Nat.Even.sub_odd (by omega) hEven odd_one)) hm

private lemma odd_embeddable_multiplicity (hd : 2 ≤ d) {c : Fin d → ℝ}
    (he : IsEmbeddable (equalInputMatrix c)) (hs : 1 ≤ rowSum c) :
    1 < rowSum c ∧ 1 - rowSum c < 0 ∧
      (equalInputMatrix c).charpoly.rootMultiplicity (1 - rowSum c) = d - 1 ∧
      Even ((equalInputMatrix c).charpoly.rootMultiplicity (1 - rowSum c)) := by
  have hp : 1 < rowSum c :=
    lt_of_le_of_ne hs fun h => equalInput_nonunit_of_sum_one hd h.symm he
  obtain ⟨Q, -, hQ⟩ := he
  have hn : 1 - rowSum c < 0 := by linarith
  exact ⟨hp, hn, equalInput_multiplicity (by omega) (by linarith),
    hQ ▸ even_negative_rootMultiplicity Q hn⟩

private def embeddableEqualInput (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {M | IsEmbeddable M ∧ ∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ rowSum c < 1 ∧ M = equalInputMatrix c}

private def positiveEqualInput (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {M | M ∈ embeddableEqualInput d ∧ ∀ i j, 0 < M i j}

private lemma equalInput_monoid (d : ℕ) :
    1 ∈ embeddableEqualInput d ∧
      (∀ M ∈ embeddableEqualInput d, ∀ N ∈ embeddableEqualInput d, M * N ∈ embeddableEqualInput d) ∧
      (∀ M ∈ positiveEqualInput d, ∀ N ∈ positiveEqualInput d, M * N ∈ positiveEqualInput d) ∧
      ∀ M ∈ positiveEqualInput d, ∀ N ∈ embeddableEqualInput d,
        M * N ∈ positiveEqualInput d ∧ N * M ∈ positiveEqualInput d := by
  have hm (M : Matrix (Fin d) (Fin d) ℝ) (hM : M ∈ embeddableEqualInput d) :
      (∀ i j, 0 ≤ M i j) ∧ ∀ i, 0 < M i i := by
    obtain ⟨-, b, hb, hs, rfl⟩ := hM
    have hS := equalInput_stochastic b hb (fun i => by linarith [hb i])
    refine ⟨Matrix.mem_rowStochastic.mp hS |>.1, fun i => ?_⟩
    simp only [equalInput_eq, constantRows, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul, mul_one]
    linarith [hb i]
  have hmul (M : Matrix (Fin d) (Fin d) ℝ) (hM : M ∈ embeddableEqualInput d)
      (N : Matrix (Fin d) (Fin d) ℝ) (hN : N ∈ embeddableEqualInput d) :
      M * N ∈ embeddableEqualInput d := by
    obtain ⟨-, b, hb, hbs, rfl⟩ := hM
    obtain ⟨-, c, hc, hcs, rfl⟩ := hN
    rw [equalInput_mul]
    have hn (i : Fin d) : 0 ≤ (c + (1 - rowSum c) • b) i :=
      add_nonneg (hc i) (mul_nonneg (sub_pos.mpr hcs).le (hb i))
    have hs : rowSum (c + (1 - rowSum c) • b) < 1 := by
      have hsum : rowSum (c + (1 - rowSum c) • b) =
          rowSum c + (1 - rowSum c) * rowSum b := by
        simp [rowSum, sum_add_distrib, mul_sum]
      rw [hsum]
      nlinarith [mul_pos (sub_pos.mpr hcs) (sub_pos.mpr hbs)]
    exact ⟨equalInput_embeddable_of_sum_lt_one hn hs, _, hn, hs, rfl⟩
  have hpos (M : Matrix (Fin d) (Fin d) ℝ) (hM : M ∈ positiveEqualInput d)
      (N : Matrix (Fin d) (Fin d) ℝ) (hN : N ∈ embeddableEqualInput d) :
      M * N ∈ positiveEqualInput d ∧ N * M ∈ positiveEqualInput d := by
    have ⟨hMe, hMp⟩ := hM
    have ⟨hNn, hNd⟩ := hm N hN
    refine ⟨⟨hmul M hMe N hN, fun i j => ?_⟩, ⟨hmul N hN M hMe, fun i j => ?_⟩⟩
    · rw [Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos (hMp i j) (hNd j))
        (single_le_sum (fun k _ => mul_nonneg (hMp i k).le (hNn k j)) (mem_univ j))
    · rw [Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos (hNd i) (hMp i j))
        (single_le_sum (fun k _ => mul_nonneg (hNn i k) (hMp k j).le) (mem_univ i))
  refine ⟨?_, hmul, fun M hM N hN => (hpos M hM N hN.1).1, hpos⟩
  have h0 (i : Fin d) : 0 ≤ (0 : Fin d → ℝ) i := le_rfl
  have hs : rowSum (0 : Fin d → ℝ) < 1 := by simp [rowSum]
  exact ⟨equalInput_zero (d := d) ▸ equalInput_embeddable_of_sum_lt_one h0 hs,
    0, h0, hs, equalInput_zero.symm⟩

/-- **Equal-input embeddability in every dimension.** Matrices are real and $d \times d$; for a
row $(c_1, \dots, c_d)$, $C$ is the matrix whose rows all equal it, $c = c_1 + \dots + c_d$ is its
parameter sum, and $M_C = (1 - c)\,\mathbb{1} + C$ (`equalInputMatrix`). A Markov matrix has
nonnegative entries and rows summing to $1$; a Markov generator has nonnegative off-diagonal
entries and rows summing to $0$; an equal-input generator is a matrix $B - b\,\mathbb{1}$ with $B$
the matrix whose rows all equal a row $(b_1, \dots, b_d)$ of nonnegative numbers and
$b = b_1 + \dots + b_d$. Spectra are those of the matrices as complex matrices, and the algebraic
multiplicity of a real number is its multiplicity as a root of the characteristic polynomial.

*Necessary conditions.* For every $d$ and every Markov generator $Q$, the matrix $M = e^Q$
satisfies: $\sigma(M) = e^{\sigma(Q)}$; $0 < \det M \le 1$, and $\det M = 1$ only for
$M = \mathbb{1}$; every eigenvalue $\lambda \ne 1$ of $M$ has $|\lambda| < 1$; and every negative
real number has even algebraic multiplicity for $M$.

*Equal-input matrices.* For every $d$ and every row of nonnegative numbers, $C^2 = cC$; $M_C$ is a
Markov matrix when $c \le 1 + c_i$ for all $i$; the entry of $M_C$ in row $i$ and column $j \ne i$
is $c_j$, which depends only on $j$; and for $d \ge 1$ the characteristic polynomial of $M_C$ is
$(X - 1)(X - (1 - c))^{d-1}$, so its spectrum is $\{1, 1 - c, \dots, 1 - c\}$.

*Theorem.* Let $d \ge 2$, and let $M_C$ be a Markov matrix ($c_i \ge 0$ and $c \le 1 + c_i$ for
all $i$).

1. $M_C = e^Q$ for an equal-input generator $Q$ if and only if $c < 1$. Two equal-input generators
   $Q$, $Q'$ with $e^Q = e^{Q'} = M_C$ are equal; for $c = 0$ such a $Q$ is $0$, and for
   $0 < c < 1$ the logarithm series $\sum_{k \ge 1} (-1)^{k+1} (M_C - \mathbb{1})^k / k$ converges
   to $-\frac{\log(1 - c)}{c}\,(C - c\,\mathbb{1})$, which is such a $Q$.
2. For $d$ even, $M_C$ is embeddable if and only if $c < 1$.
3. For $d$ odd, some $M_C$ with $c \ge 1$ is embeddable, and every embeddable $M_C$ with $c \ge 1$
   has $c > 1$, and $1 - c$ is a negative eigenvalue of $M_C$ of algebraic multiplicity $d - 1$,
   which is even.
4. The embeddable matrices $M_C$ with $c_i \ge 0$ and $c < 1$ form a monoid under multiplication:
   it contains $\mathbb{1}$ and is closed under products. Its positive elements, those with all
   entries positive, are closed under products and form a two-sided ideal in it: $MN$ and $NM$ are
   positive for $M$ positive and $N$ in the monoid.

Moreover, for $d \ge 2$, a Markov generator $Q$ with $Q^2 = -sQ$ for some $s > 0$ has $0$ as a
simple root of its characteristic polynomial if and only if $Q = B - s\,\mathbb{1}$ with $B$ the
matrix whose rows all equal a row $(b_1, \dots, b_d)$ of nonnegative numbers with
$b_1 + \dots + b_d = s$, an equal-input generator with parameter sum $s$.

Source: M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra Appl. 594 (2020),
262–299 (not read); numbering of arXiv:1903.08736v2 (the version read): Proposition 2.1 (1)–(4)
(p. 2); Section 4 (pp. 13–17): Fact 4.1, Eqs. (8)–(11), Proposition 4.2, Lemma 4.5, Theorem 4.6,
Corollaries 4.7 and 4.9.

Source's version: the source states the characteristic polynomial through the spectrum
$\{0, \dots, 0, c\}$ of $C$, and states item 3 in Theorem 4.6 for odd $d$, exhibiting an
embeddable $M_C$ with $c > 1$ for $d = 3$ only (Example 4.3). -/
public theorem equalInput_embeddability (d : ℕ) :
    (∀ Q : Matrix (Fin d) (Fin d) ℝ, IsRateMatrix Q →
      spectrum ℂ ((NormedSpace.exp Q).map Complex.ofReal) =
          Complex.exp '' spectrum ℂ (Q.map Complex.ofReal) ∧
        0 < (NormedSpace.exp Q).det ∧ (NormedSpace.exp Q).det ≤ 1 ∧
        ((NormedSpace.exp Q).det = 1 → NormedSpace.exp Q = 1) ∧
        (∀ μ ∈ spectrum ℂ ((NormedSpace.exp Q).map Complex.ofReal), μ ≠ 1 → ‖μ‖ < 1) ∧
        ∀ μ : ℝ, μ < 0 → Even ((NormedSpace.exp Q).charpoly.rootMultiplicity μ)) ∧
    (∀ c : Fin d → ℝ, (∀ i, 0 ≤ c i) →
      (Matrix.of fun (_ : Fin d) j => c j) * (Matrix.of fun (_ : Fin d) j => c j) =
          (∑ i, c i) • (Matrix.of fun (_ : Fin d) j => c j) ∧
        ((∀ i, ∑ j, c j ≤ 1 + c i) → equalInputMatrix c ∈ Matrix.rowStochastic ℝ (Fin d)) ∧
        (∀ i j, i ≠ j → equalInputMatrix c i j = c j) ∧
        (1 ≤ d → (equalInputMatrix c).charpoly = (X - C 1) * (X - C (1 - ∑ i, c i)) ^ (d - 1))) ∧
    (2 ≤ d →
      (∀ c : Fin d → ℝ, (∀ i, 0 ≤ c i) → (∀ i, ∑ j, c j ≤ 1 + c i) →
        ((∃ b : Fin d → ℝ, (∀ i, 0 ≤ b i) ∧
            NormedSpace.exp ((Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1) =
              equalInputMatrix c) ↔ ∑ i, c i < 1) ∧
        (∀ b b' : Fin d → ℝ, (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ b' i) →
          NormedSpace.exp ((Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1) =
            equalInputMatrix c →
          NormedSpace.exp ((Matrix.of fun (_ : Fin d) j => b' j) - (∑ i, b' i) • 1) =
            equalInputMatrix c →
          (Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1 =
            (Matrix.of fun (_ : Fin d) j => b' j) - (∑ i, b' i) • 1) ∧
        (∑ i, c i = 0 → ∀ b : Fin d → ℝ, (∀ i, 0 ≤ b i) →
          NormedSpace.exp ((Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1) =
            equalInputMatrix c →
          (Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1 = 0) ∧
        (0 < ∑ i, c i → ∑ i, c i < 1 →
          HasSum (fun k : ℕ => ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) • (equalInputMatrix c - 1) ^ (k + 1))
              (-(Real.log (1 - ∑ i, c i) / ∑ i, c i) •
                ((Matrix.of fun (_ : Fin d) j => c j) - (∑ i, c i) • 1)) ∧
            ∀ b : Fin d → ℝ, (∀ i, 0 ≤ b i) →
              NormedSpace.exp ((Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1) =
                equalInputMatrix c →
              (Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1 =
                -(Real.log (1 - ∑ i, c i) / ∑ i, c i) •
                  ((Matrix.of fun (_ : Fin d) j => c j) - (∑ i, c i) • 1))) ∧
      (Even d → ∀ c : Fin d → ℝ, (∀ i, 0 ≤ c i) → (∀ i, ∑ j, c j ≤ 1 + c i) →
        (IsEmbeddable (equalInputMatrix c) ↔ ∑ i, c i < 1)) ∧
      (Odd d →
        (∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, ∑ j, c j ≤ 1 + c i) ∧ 1 ≤ ∑ i, c i ∧
          IsEmbeddable (equalInputMatrix c)) ∧
        ∀ c : Fin d → ℝ, (∀ i, 0 ≤ c i) → (∀ i, ∑ j, c j ≤ 1 + c i) →
          IsEmbeddable (equalInputMatrix c) → 1 ≤ ∑ i, c i →
          1 < ∑ i, c i ∧ 1 - ∑ i, c i < 0 ∧
            (equalInputMatrix c).charpoly.rootMultiplicity (1 - ∑ i, c i) = d - 1 ∧
            Even ((equalInputMatrix c).charpoly.rootMultiplicity (1 - ∑ i, c i))) ∧
      (let E : Set (Matrix (Fin d) (Fin d) ℝ) := {M | IsEmbeddable M ∧
          ∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i < 1 ∧ M = equalInputMatrix c}
        let P : Set (Matrix (Fin d) (Fin d) ℝ) := {M | M ∈ E ∧ ∀ i j, 0 < M i j}
        1 ∈ E ∧ (∀ M ∈ E, ∀ N ∈ E, M * N ∈ E) ∧ (∀ M ∈ P, ∀ N ∈ P, M * N ∈ P) ∧
          ∀ M ∈ P, ∀ N ∈ E, M * N ∈ P ∧ N * M ∈ P) ∧
      ∀ (Q : Matrix (Fin d) (Fin d) ℝ) (s : ℝ), IsRateMatrix Q → 0 < s → Q * Q = -s • Q →
        (Q.charpoly.rootMultiplicity 0 = 1 ↔
          ∃ b : Fin d → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i = s ∧
            Q = (Matrix.of fun (_ : Fin d) j => b j) - s • 1))
    := by
  refine ⟨rate_exp_conditions, fun c hc => ?_, fun hd => ?_⟩
  · exact ⟨constantRows_mul c c, equalInput_stochastic c hc,
      fun _ _ hij => equalInput_offDiag c hij, equalInput_charpoly c⟩
  · refine ⟨fun c hc _ => ?_, fun he c hc _ => even_embeddable_iff hd he hc,
      fun ho => ⟨odd_equalInput_exists hd ho,
        fun _ _ _ he hs => odd_embeddable_multiplicity hd he hs⟩,
      equalInput_monoid d, generator_characterization hd⟩
    refine ⟨⟨?_, equalInput_exists hc⟩, fun _ _ => generator_unique hd, ?_, ?_⟩
    · rintro ⟨b, hb, he⟩
      change rowSum c < 1
      rw [(generator_determines hd hb he).2]
      linarith [Real.exp_pos (-rowSum b)]
    · intro hz b hb he
      have he0 : exp (generator (0 : Fin d → ℝ)) = equalInputMatrix c := by
        simp [row_eq_zero hc hz, generator, equalInput_zero, rowSum, constantRows_zero]
      have h := generator_unique hd hb (fun _ => le_rfl) he he0
      have hg : generator (0 : Fin d → ℝ) = 0 := by
        simp [generator, rowSum, constantRows_zero]
      exact h.trans hg
    · intro hp hs
      refine ⟨generator_log_sum c hp hs, fun b hb he => ?_⟩
      obtain ⟨hn, hlog⟩ := exp_log_generator hc hp hs
      exact (generator_unique hd hb hn he hlog).trans (generator_smul _ c)

end WantedExt.Biology.EqualInputEmbeddingWanted
