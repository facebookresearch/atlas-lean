/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Equal-input Markov embeddings and a non-identifiable four-state kernel

A generator of a transition matrix `M` is a rate matrix `Q` with `exp Q = M`.
The equal-input kernel with persistence `x` and redraw distribution `p` is
`x • 1 + (1 - x) • equalInput p`; the parameter sum of Baake and Sumner is `1 - x`.
Their Corollary 5.1 distinguishes equal-input generators from arbitrary generators.
The explicit family below disproves its assertion of finiteness for the latter.
-/

@[expose] public section

namespace ProbabilityTheory

open Matrix NormedSpace

private theorem det_exp_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    0 < (exp Q).det := by
  let H := (1 / 2 : ℝ) • Q
  have h : H + H = Q := by dsimp [H]; module
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp H)
  rw [← h, Matrix.exp_add_of_commute _ _ (Commute.refl H), Matrix.det_mul]
  exact mul_self_pos.mpr hn.ne_zero

private theorem exp_equalInputRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∑ i, p i = 1) (k : ℝ) :
    exp (equalInputRate p k) = stickyKernel p (Real.exp (-k)) := by
  simpa [ctmcTransition] using ctmcTransition_equalInputRate hp k 1

/-- For a finite probability row `p` and persistence `0 < x ≤ 1`, the equal-input generator
of `M = x I + (1-x)P` is `-log x / (1-x) • (M-I)`. This also gives zero at `x=1`
with totalized division. It is a rate matrix and its exponential is exactly `M`.

Sources: Baake and Sumner, *Embedding of Markov matrices for d ≤ 4*, Corollary 5.1;
the scalar calculation is independent of the number of states. -/
theorem stickyKernel_log_generator {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    let M := stickyKernel p x
    let Q := (-Real.log x / (1 - x)) • (M - 1)
    Q = equalInputRate p (-Real.log x) ∧ IsRateMatrix Q ∧ exp Q = M := by
  dsimp only
  have hf : (-Real.log x / (1-x)) • (stickyKernel p x - 1) = equalInputRate p (-Real.log x) := by
    by_cases h : x = 1
    · simp [h, equalInputRate]
    have hn : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, stickyKernel_apply,
      equalInputRate, equalInput_apply, Matrix.one_apply]
    split_ifs <;> field_simp <;> ring
  rw [hf]
  exact ⟨rfl, isRateMatrix_equalInputRate hp₀ hp (neg_nonneg.mpr (Real.log_nonpos hx.le hx')),
    by rw [exp_equalInputRate hp, neg_neg, Real.exp_log hx]⟩

private theorem exists_generator_sticky {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) {x : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1) :
    ∃ Q, IsRateMatrix Q ∧ exp Q = stickyKernel p x :=
  ⟨_, (stickyKernel_log_generator hp₀ hp hx hx').2⟩

/-- For a four-state probability row `p` and real persistence `x ≤ 1`, the equal-input matrix
`x I + (1 - x) P`, with every row of `P` equal to `p`, is the exponential of a rate matrix
exactly when `0 < x`. Equivalently the parameter sum `c = 1 - x` belongs to `[0,1)`.

Sources: M. Baake and J. Sumner, *Embedding of Markov matrices for d ≤ 4*, Corollary 5.1. -/
theorem fourState_stickyKernel_embeddable_iff {p : Fin 4 → ℝ} (hp₀ : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) {x : ℝ} (hx : x ≤ 1) :
    (∃ Q, IsRateMatrix Q ∧ exp Q = stickyKernel p x) ↔ 0 < x := by
  refine ⟨?_, fun h => exists_generator_sticky hp₀ hp h hx⟩
  rintro ⟨Q, _, h⟩
  have hdet := det_exp_pos Q
  rw [h] at hdet
  have rankOne : (1 - x) • equalInput p = vecMulVec (fun _ : Fin 4 => (1 : ℝ))
      (fun j => (1 - x) * p j) := by ext i j; simp [vecMulVec_apply]
  have hd : (stickyKernel p x).det = x ^ 3 := by
    rw [stickyKernel, rankOne, det_add_vecMulVec, det_smul, adjugate_smul, adjugate_one,
      smul_mulVec, one_mulVec, dotProduct]
    simp only [Fintype.card_fin, det_one, mul_one, Pi.smul_apply, smul_eq_mul]
    have ht (i : Fin 4) : (1 - x) * p i * x ^ (4 - 1 : ℕ) = ((1-x)*x^3) * p i := by ring
    simp_rw [ht]
    rw [← Finset.mul_sum, hp]
    ring
  rw [hd] at hdet
  contrapose! hdet
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg hdet (sq_nonneg x)]

/-- On a finite state space with at least two states, let `p` and `q` be real rows each summing
to one, and let `k` and `l` be arbitrary real scalars. Write `P` and `R` for the matrices with
every row equal to `p` and `q`, respectively. If `k(P-I)` and `l(R-I)` have the same matrix
exponential, then these matrices are equal. No sign assumption on the rows or scalars is needed.

When `p` and `q` are probability rows and `k,l ≥ 0`, these are equal-input rate matrices: a
transition matrix has at most one such generator, including the zero generator.

Sources: Baake and Sumner, *Embedding of Markov matrices for d ≤ 4*, Corollary 5.1
(four states); the finite-state version follows by subtracting two entries in one column. -/
theorem equalInputRate_eq_of_exp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {p q : ι → ℝ} (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) {k l : ℝ}
    (he : exp (equalInputRate p k) = exp (equalInputRate q l)) :
    equalInputRate p k = equalInputRate q l := by
  rw [exp_equalInputRate hp, exp_equalInputRate hq] at he
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have h1 := congrArg (fun M : Matrix ι ι ℝ => M i i) he
  have h2 := congrArg (fun M : Matrix ι ι ℝ => M j i) he
  simp [stickyKernel_apply, hij.symm] at h1 h2
  have hkl : Real.exp (-k) = Real.exp (-l) := by linarith
  have : k = l := neg_injective (Real.exp_injective hkl)
  subst l
  by_cases hk : k = 0
  · simp [hk, equalInputRate]
  have hc : 1 - Real.exp (-k) ≠ 0 := by
    intro h
    apply hk
    have : Real.exp (-k) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    simpa using Real.exp_injective this
  congr 1
  funext a
  obtain ⟨b, hb⟩ := exists_ne a
  have hh := congrArg (fun M : Matrix ι ι ℝ => M b a) he
  simpa [stickyKernel_apply, hb, hc] using hh

/-- For `a,b ∈ [0,1]` the two-state Markov matrix with off-diagonal entries `a,b` has a
rate-matrix logarithm iff its determinant is positive, equivalently iff its trace exceeds one.

Sources: Baake and Sumner, *Embedding of Markov matrices for d ≤ 4*, Theorem 2.4 (Kendall). -/
theorem twoState_embeddable_iff {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    let M := !![1 - a, a; b, 1 - b]
    ((∃ Q, IsRateMatrix Q ∧ exp Q = M) ↔ 0 < M.det) ∧ (0 < M.det ↔ 1 < M.trace) := by
  dsimp only
  have hd : (!![1-a, a; b, 1-b]).det = 1 - (a+b) := by rw [det_fin_two_of]; ring
  constructor
  · refine ⟨fun ⟨Q, _, h⟩ => h ▸ det_exp_pos Q, ?_⟩
    rw [hd]
    intro hx
    by_cases hz : a + b = 0
    · have h₀ : a = 0 := by linarith [ha.1, hb.1]
      have h₁ : b = 0 := by linarith
      refine ⟨0, ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩, ?_⟩
      rw [exp_zero, h₀, h₁]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
    · let p : Fin 2 → ℝ := ![b / (a+b), a / (a+b)]
      have hs : 0 < a+b := lt_of_le_of_ne (add_nonneg ha.1 hb.1) (Ne.symm hz)
      have hp₀ : ∀ i, 0 ≤ p i := by
        intro i; fin_cases i <;> simp [p, div_nonneg, ha.1, hb.1, hs.le]
      have hp : ∑ i, p i = 1 := by simp [p, Fin.sum_univ_two]; field_simp; ring
      obtain ⟨Q, hQ, he⟩ := exists_generator_sticky hp₀ hp hx (by linarith : 1-(a+b) ≤ 1)
      refine ⟨Q, hQ, he.trans ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [stickyKernel_apply, p] <;> field_simp <;> ring
  · rw [hd, Matrix.trace, Fin.sum_univ_two]
    change 0 < 1 - (a + b) ↔ 1 < (1 - a) + (1 - b)
    constructor <;> intro h <;> linarith

private theorem exp_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    exp (diagonal v) = diagonal (fun i => Real.exp (v i)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  simpa only [Pi.evalRingHom_apply, Real.exp_eq_exp_ℝ] using
    (NormedSpace.map_exp (Pi.evalRingHom (fun _ : ι => ℝ) i) (continuous_apply i) v)

private theorem diagonal_log_of_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : Function.Injective d) {L : Matrix ι ι ℝ} (hL : exp L = diagonal d) :
    (∀ i, 0 < d i) ∧ L = diagonal (fun i => Real.log (d i)) := by
  have hcomm : Commute L (diagonal d) := hL ▸ (Commute.refl L).exp_right
  have hdiag : L = diagonal (fun i => L i i) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · rw [diagonal_apply_ne _ h]
      have hh := congr_fun (congr_fun hcomm.eq i) j
      rw [mul_diagonal, diagonal_mul] at hh
      exact (mul_eq_zero.mp (show L i j * (d j - d i) = 0 by linear_combination hh)).resolve_right
        (sub_ne_zero.mpr (hd.ne (Ne.symm h)))
  have hex (i : ι) : Real.exp (L i i) = d i := by
    have h := (congrArg exp hdiag).symm.trans hL
    rw [exp_diagonal_real] at h
    exact (by simpa using congr_fun (congr_fun h i) i)
  refine ⟨fun i => hex i ▸ Real.exp_pos _, hdiag.trans ?_⟩
  congr 1
  funext i
  rw [← hex, Real.log_exp]

/-- Let a real matrix have a real eigenbasis `U` and pairwise distinct eigenvalues `d i`.
It has a rate-matrix logarithm iff all eigenvalues are positive and conjugating the diagonal
of their real logarithms by `U` gives a rate matrix. This includes the real simple-spectrum
cases in dimensions three and four; repeated eigenvalues are not covered.

Sources: Baake and Sumner, *Embedding of Markov matrices for d ≤ 4*, Proposition 3.10
and Proposition 4.8 (real simple spectrum); the dimension-independent version is derived here. -/
theorem simpleRealSpectrum_embeddable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : (Matrix ι ι ℝ)ˣ) {d : ι → ℝ} (hd : Function.Injective d) :
    (∃ Q : Matrix ι ι ℝ, IsRateMatrix Q ∧
      exp Q = (U : Matrix ι ι ℝ) * diagonal d * (↑U⁻¹ : Matrix ι ι ℝ)) ↔
      (∀ i, 0 < d i) ∧ IsRateMatrix ((U : Matrix ι ι ℝ) * diagonal (fun i => Real.log (d i)) *
        (↑U⁻¹ : Matrix ι ι ℝ)) := by
  constructor
  · rintro ⟨Q, hQ, he⟩
    have h := Matrix.exp_units_conj' U Q
    rw [he] at h
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] at h
    obtain ⟨hp, hl⟩ := diagonal_log_of_exp hd h
    refine ⟨hp, ?_⟩
    rw [← hl]
    simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using hQ
  · rintro ⟨hp, hQ⟩
    refine ⟨_, hQ, ?_⟩
    rw [Matrix.exp_units_conj, exp_diagonal_real]
    simp only [Real.exp_log (hp _)]

/-- For real `t`, the twist `tuvᵀ - t⁻¹vuᵀ`, with `u=(1,-1,0,0)ᵀ`, `v=(0,0,1,-1)ᵀ`
and the totalized real inverse.

Sources: derived here for the counterexample to Baake and Sumner, Corollary 5.1. -/
noncomputable def fourStateTwist (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, t, -t; 0, 0, -t, t; -t⁻¹, t⁻¹, 0, 0; t⁻¹, -t⁻¹, 0, 0]

/-- For real `t`, put `u=(1,-1,0,0)ᵀ`, `v=(0,0,1,-1)ᵀ`, and let `P` have every entry `1/4`.
This matrix is `Q(t) = 12π(P-I) + π(tuvᵀ - t⁻¹vuᵀ)` (inverse totalized at zero).

Sources: construction derived here for the equal-input setting of Baake and Sumner,
*Embedding of Markov matrices for d ≤ 4*, Corollary 5.1. -/
noncomputable def fourStateGenerator (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  equalInputRate (fun _ => 1 / 4) (12 * Real.pi) + Real.pi • fourStateTwist t

private theorem uniform_sum : ∑ _i : Fin 4, (1 / 4 : ℝ) = 1 := by norm_num

/-- For every real `1 ≤ t ≤ 2`, the matrix `Q(t)` has zero row sums and nonnegative
 off-diagonal entries.

Sources: derived here for the equal-input setting of Baake and Sumner, Corollary 5.1. -/
theorem isRateMatrix_fourStateGenerator {t : ℝ} (ht : t ∈ Set.Icc 1 2) :
    IsRateMatrix (fourStateGenerator t) := by
  have hpos : 0 < t := by linarith [ht.1]
  have hi : t⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr ht.1
  have hpi := Real.pi_pos
  constructor
  · intro i j hij
    have hj : -2 ≤ fourStateTwist t i j := by
      fin_cases i <;> fin_cases j <;> simp [fourStateTwist] <;>
        linarith [ht.1, ht.2, inv_pos.mpr hpos]
    simp [fourStateGenerator, equalInputRate, Matrix.sub_apply, hij]
    nlinarith [mul_le_mul_of_nonneg_left hj hpi.le]
  · intro i
    have hb : ∑ j, fourStateTwist t i j = 0 := by
      fin_cases i <;> simp [fourStateTwist, Fin.sum_univ_succ]
    simpa [fourStateGenerator, Finset.sum_add_distrib, ← Finset.mul_sum, hb] using
      (isRateMatrix_equalInputRate (fun _ : Fin 4 => by norm_num : ∀ _ : Fin 4, 0 ≤ (1/4 : ℝ))
        uniform_sum (show 0 ≤ 12 * Real.pi by positivity)).sum_row i

private theorem exp_full_turn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (hJ : J ^ 3 = -J) : exp ((2 * Real.pi) • J) = 1 := by
  let x := 2 * Real.pi
  have ho (n : ℕ) : J ^ (2*n+1) = ((-1 : ℝ)^n) • J := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, pow_add, ih, smul_mul_assoc,
        ← pow_succ', hJ, pow_succ]
      simp
  have he (n : ℕ) : J ^ (2*n+1+1) = ((-1 : ℝ)^n) • J^2 := by
    rw [pow_succ, ho, smul_mul_assoc, pow_two]
  let f (n : ℕ) := ((n.factorial : ℝ)⁻¹) • (x • J)^n
  have hs : HasSum (fun n => f (2*n+1)) 0 := by
    have h := (Real.hasSum_sin x).smul_const J
    rw [show Real.sin x = 0 from Real.sin_two_pi, zero_smul] at h
    convert h using 1
    funext n
    simp only [f, smul_pow, ho, smul_smul]
    congr 1
    ring
  have hc : HasSum (fun n => f (2*n+1+1)) 0 := by
    have h : HasSum (fun n : ℕ => -(((-1 : ℝ)^(n+1) * x^(2*(n+1)) /
        ((2*(n+1)).factorial : ℝ)) • J^2)) 0 := by
      simpa [x, Real.cos_two_pi] using
        ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos x)).neg.smul_const (J^2)
    convert h using 1
    funext n
    simp only [f, smul_pow, he, smul_smul, pow_succ (-1 : ℝ)]
    rw [show 2*(n+1) = 2*n+1+1 by omega, ← neg_smul]
    congr 1
    ring
  have ht : HasSum (fun n => f (n+1)) (0+0) := hs.even_add_odd hc
  have h := ht.zero_add (f := f)
  simpa [exp_eq_tsum ℝ, f, x] using h.tsum_eq

private theorem exp_fourStateTwist {t : ℝ} (ht : t ≠ 0) : exp (Real.pi • fourStateTwist t) = 1 := by
  let J := (1/2 : ℝ) • fourStateTwist t
  let D : Matrix (Fin 4) (Fin 4) ℝ := !![-2,2,0,0; 2,-2,0,0; 0,0,-2,2; 0,0,2,-2]
  have hs : fourStateTwist t ^ 2 = D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, fourStateTwist, D, Matrix.mul_apply, Fin.sum_univ_succ, ht] <;> ring
  have h3 : J ^ 3 = -J := by
    change ((1/2 : ℝ) • fourStateTwist t)^3 = _
    rw [smul_pow, pow_succ (fourStateTwist t) 2, hs]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, D, fourStateTwist] <;> ring
  have h := exp_full_turn J h3
  simpa only [J, smul_smul, show 2 * Real.pi * (1/2) = Real.pi by ring] using h

/-- For `1 ≤ t ≤ 2`, `Q(t)` exponentiates to `x I + (1-x)P`, where `P` has every entry `1/4`
and `x = exp(-12π)`. Thus the transition matrix is independent of `t`.

Sources: derived here as a counterexample to the finiteness clause of Baake and Sumner,
*Embedding of Markov matrices for d ≤ 4*, Corollary 5.1. -/
theorem exp_fourStateGenerator {t : ℝ} (ht : t ∈ Set.Icc 1 2) :
    exp (fourStateGenerator t) = stickyKernel (fun _ => 1 / 4) (Real.exp (-(12 * Real.pi))) := by
  have hP : Commute (equalInput (fun _ : Fin 4 => 1 / 4)) (fourStateTwist t) := by
    change _ * _ = _ * _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, fourStateTwist]
  have hC : Commute (equalInputRate (fun _ => 1/4) (12 * Real.pi)) (Real.pi • fourStateTwist t) :=
    ((hP.sub_left (Commute.one_left _)).smul_left (12 * Real.pi)).smul_right Real.pi
  rw [fourStateGenerator, Matrix.exp_add_of_commute _ _ hC, exp_fourStateTwist (by linarith [ht.1]),
    mul_one, exp_equalInputRate uniform_sum]

/-- The four-state generator family indexed by a real parameter is injective: the entry in its
first row and third column is `π(3+t)`.

Sources: derived here for the counterexample to Baake and Sumner, Corollary 5.1. -/
theorem fourStateGenerator_injective : Function.Injective fourStateGenerator := by
  intro t s h
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 2) h
  simpa [fourStateGenerator, fourStateTwist] using he

/-- The four-state matrix `x I + (1-x)P`, with `P` uniform and `x = exp(-12π)`, has
uncountably many distinct rate-matrix logarithms, although its equal-input generator is unique.

Sources: counterexample derived here to the finiteness assertion of Baake and Sumner,
*Embedding of Markov matrices for d ≤ 4*, Corollary 5.1. -/
theorem not_countable_fourState_generators :
    ¬ {Q : Matrix (Fin 4) (Fin 4) ℝ | IsRateMatrix Q ∧
      exp Q = stickyKernel (fun _ => 1 / 4) (Real.exp (-(12 * Real.pi)))}.Countable := by
  intro hc
  have hm : Set.MapsTo fourStateGenerator (Set.Icc 1 2)
      {Q | IsRateMatrix Q ∧ exp Q = stickyKernel (fun _ => 1 / 4) (Real.exp (-(12 * Real.pi)))} :=
    fun _ ht => ⟨isRateMatrix_fourStateGenerator ht, exp_fourStateGenerator ht⟩
  have h := hm.countable_of_injOn fourStateGenerator_injective.injOn hc
  norm_num at h

end ProbabilityTheory
