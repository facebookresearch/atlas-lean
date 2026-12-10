/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Minimum error correction as structured low-rank factorization

Hashemi, Zhu and Vikalo (2018) encode the haplotype assembly of a `k`-ploid genome from `n`
reads over `m` variant sites with binary tensors. Each allele is a standard basis vector of
`{0, 1}^4`; read `i` gives the fibre `𝓡_{ij:}` at the sites `j` it covers and the zero fibre
elsewhere, and the haplotypes form a tensor `𝓥 ∈ {0, 1}^{m × k × 4}` whose fibres `𝓥_{jp:}` are
standard basis vectors. The set `Ω` of covered fibres is the set of pairs `(i, j)` such that read
`i` covers site `j`, `P_Ω` keeps the entries of the fibres in `Ω` and zeroes the others, and
`d(a₁, a₂)` is `1` when both fibres are nonzero and differ, `0` otherwise. With the mode-1
unfoldings `R̄ ∈ {0, 1}^{n × 4m}` and `V̄ ∈ {0, 1}^{4m × k}`, the minimum error correction score
`MEC = ∑ᵢ min_p ∑ⱼ d(𝓡_{ij:}, 𝓥_{jp:})` of the haplotypes is a masked rank-`k` factorization
`min_U ½ ‖P_Ω(R̄ - U V̄ᵀ)‖_F²` over the matrices `U` whose rows are standard basis vectors.

Here an allele is an element of `Fin 4`, and its basis vector is the indicator of that element.
A read matrix is `R : Fin n → Fin m → Option (Fin 4)`, with `R i j = some a` when read `i` shows
allele `a` at site `j` and `none` when it does not cover `j`; it stands for the tensor `𝓡` with
fibres `𝓡_{ij:} = e_a` and `0`. A haplotype tensor is `V : Fin m → Fin k → Fin 4`, the allele of
haplotype `p` at site `j`. The `4m` columns of `R̄` and rows of `V̄` are indexed by the pairs
`(j, c)` of a site and an allele rather than by `1, …, 4m`; the squared Frobenius norm and the
product `U V̄ᵀ` do not depend on how the pairs are numbered.

## Main definitions

* `mismatch`: the dissimilarity `d` of two covered-or-empty fibres.
* `mecScore`: the MEC score of a haplotype tensor.
* `readMatrix`, `haplotypeMatrix`: the unfoldings `R̄` and `V̄`.
* `mask`: the projection `P_Ω`.
* `objective`: `f(U, V̄) = ½ ‖P_Ω(R̄ - U V̄ᵀ)‖_F²`.

## Main results

* `mecScore_lowRankFactorization`: for `k ≥ 1`, the MEC score of every haplotype tensor `V` is
  the least value of `f(U, V̄)` over the matrices `U` whose rows are standard basis vectors, and
  the least MEC score over all `V` is the least value of `f(U, V̄)` over all such `U` and all
  unfoldings `V̄` of haplotype tensors; `f` is convex in `U` for fixed `V̄` and in `V̄` for fixed
  `U`; and one round of the alternation of Eqs. (9) and (10) does not increase `f`: for `U`
  whose rows are standard basis vectors, every real `V̄`, every `U'` whose rows are standard
  basis vectors and which minimizes `f(·, V̄)` over all such matrices (as the exhaustive row
  update of Eq. (9) gives), and every `C ∈ (0, 2)`, the projected gradient step
  `V̄' = Π_{[0,1]}(V̄ - α ∇f(V̄))` at `U'` (Eq. (10)), with `∇f(V̄) = -P_Ω(R̄ - U' V̄ᵀ)ᵀ U'` and
  `α = C ‖∇f(V̄)‖_F² / ‖P_Ω(U' ∇f(V̄)ᵀ)‖_F²` (Eq. (11)), satisfies `f(U', V̄') ≤ f(U, V̄)`.

## References

* A. Hashemi, B. Zhu and H. Vikalo, *Sparse tensor decomposition for haplotype assembly of
  diploids and polyploids*, BMC Genomics 19 (Suppl 4) (2018) 191, Methods, Eqs. (1)–(11).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.TensorHaplotypeAssembly

open Finset Matrix

variable {n m k : ℕ}

/-- **Dissimilarity of two fibres** (Hashemi, Zhu and Vikalo, *BMC Genomics* 19 (Suppl 4)
(2018) 191, Eq. (3)). For fibres $a_1, a_2 \in \mathcal A \cup \{0\}$, where $\mathcal A$ is the
set of standard basis vectors of $\{0, 1\}^4$, $d(a_1, a_2) = 1$ if $a_1, a_2 \ne 0$ and
$a_1 \ne a_2$, and $d(a_1, a_2) = 0$ otherwise. A basis vector is written `some a` for an allele
`a : Fin 4`, and the zero fibre `none`. -/
def mismatch (a₁ a₂ : Option (Fin 4)) : ℕ :=
  if a₁.isSome ∧ a₂.isSome ∧ a₁ ≠ a₂ then 1 else 0

/-- **Minimum error correction score** (Hashemi, Zhu and Vikalo, *BMC Genomics* 19 (Suppl 4)
(2018) 191, Eq. (4)). For reads `R` (`R i j = some a` when read $i$ shows allele $a$ at site $j$,
`none` when it does not cover $j$) and haplotypes `V` (`V j p` the allele of haplotype $p$ at
site $j$), with $k \ge 1$ haplotypes,
$$\mathrm{MEC} = \sum_{i=1}^n \min_{p \in [k]} \sum_{j=1}^m d(\mathcal R_{ij:}, \mathcal V_{jp:}),$$
the number of covered fibres to change so that every read agrees with one haplotype. -/
def mecScore [NeZero k] (R : Fin n → Fin m → Option (Fin 4)) (V : Fin m → Fin k → Fin 4) : ℕ :=
  ∑ i, univ.inf' univ_nonempty fun p => ∑ j, mismatch (R i j) (some (V j p))

/-- **Unfolded read tensor** (Hashemi, Zhu and Vikalo, *BMC Genomics* 19 (Suppl 4) (2018) 191,
Methods). The mode-1 unfolding $\bar R \in \{0, 1\}^{n \times 4m}$ of the read tensor
$\mathcal R \in \{0, 1\}^{n \times m \times 4}$: its entry in row $i$ and column $(j, c)$ is the
$c$-th coordinate of the fibre $\mathcal R_{ij:}$, which is $1$ when read $i$ shows allele $c$ at
site $j$ and $0$ otherwise, in particular when read $i$ does not cover site $j$. -/
noncomputable def readMatrix (R : Fin n → Fin m → Option (Fin 4)) :
    Matrix (Fin n) (Fin m × Fin 4) ℝ :=
  of fun i e => if R i e.1 = some e.2 then 1 else 0

/-- **Unfolded haplotype tensor** (Hashemi, Zhu and Vikalo, *BMC Genomics* 19 (Suppl 4) (2018)
191, Methods). The mode-1 unfolding $\bar V \in \{0, 1\}^{4m \times k}$ of the haplotype tensor
$\mathcal V \in \{0, 1\}^{m \times k \times 4}$ whose fibre $\mathcal V_{jp:}$ is the standard
basis vector of the allele `V j p`: its entry in row $(j, c)$ and column $p$ is $1$ when haplotype
$p$ carries allele $c$ at site $j$ and $0$ otherwise. -/
noncomputable def haplotypeMatrix (V : Fin m → Fin k → Fin 4) : Matrix (Fin m × Fin 4) (Fin k) ℝ :=
  of fun e p => if V e.1 p = e.2 then 1 else 0

/-- **Projection onto the covered fibres** (Hashemi, Zhu and Vikalo, *BMC Genomics* 19 (Suppl 4)
(2018) 191, Eq. (1)). $P_\Omega$ keeps the entry of an $n \times 4m$ matrix in row $i$ and column
$(j, c)$ when read $i$ covers site $j$, that is when the fibre $(i, j)$ lies in the set $\Omega$ of
covered fibres, and replaces it by $0$ otherwise. -/
noncomputable def mask (R : Fin n → Fin m → Option (Fin 4))
    (X : Matrix (Fin n) (Fin m × Fin 4) ℝ) : Matrix (Fin n) (Fin m × Fin 4) ℝ :=
  of fun i e => if (R i e.1).isSome then X i e else 0

/-- **Masked factorization objective** (Hashemi, Zhu and Vikalo, *BMC Genomics* 19 (Suppl 4)
(2018) 191, Eqs. (7) and (8)). For real matrices $U \in \mathbb R^{n \times k}$ and
$\bar V \in \mathbb R^{4m \times k}$,
$$f(U, \bar V) = \tfrac12 \big\|P_\Omega\big(\bar R - U \bar V^\top\big)\big\|_F^2,$$
half the sum of the squares of the entries of $P_\Omega(\bar R - U \bar V^\top)$. -/
noncomputable def objective (R : Fin n → Fin m → Option (Fin 4)) (U : Matrix (Fin n) (Fin k) ℝ)
    (W : Matrix (Fin m × Fin 4) (Fin k) ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ e, mask R (readMatrix R - U * Wᵀ) i e ^ 2

/-! ### Auxiliary lemmas -/

/-- A row that is a standard basis vector picks one column of `Wᵀ`. -/
private theorem mul_transpose_apply_of_single {U : Matrix (Fin n) (Fin k) ℝ}
    {W : Matrix (Fin m × Fin 4) (Fin k) ℝ} {i : Fin n} {p : Fin k}
    (hU : U i = Pi.single p 1) (e : Fin m × Fin 4) : (U * Wᵀ) i e = W e p := by
  rw [Matrix.mul_apply]
  simp [hU, Pi.single_apply]

/-- Two basis vectors of `ℝ⁴` are at squared distance `2` when they differ. -/
private theorem sum_sq_indicator_sub (a b : Fin 4) :
    ∑ c : Fin 4, ((if a = c then (1 : ℝ) else 0) - if b = c then 1 else 0) ^ 2 =
      2 * (mismatch (some a) (some b) : ℝ) := by
  fin_cases a <;> fin_cases b <;> simp [mismatch, Fin.sum_univ_four] <;> norm_num

/-- The masked squared distance of a fibre to a basis vector is twice their dissimilarity. -/
private theorem half_sum_sq_mask (x : Option (Fin 4)) (b : Fin 4) :
    (1 / 2 : ℝ) * ∑ c : Fin 4, (if x.isSome then
        (if x = some c then (1 : ℝ) else 0) - (if b = c then 1 else 0) else 0) ^ 2 =
      (mismatch x (some b) : ℝ) := by
  cases x with
  | none => simp [mismatch]
  | some a =>
    simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
    rw [sum_sq_indicator_sub a b]
    ring

/-- For an assignment `σ` of the reads to the haplotypes, `f` is the number of mismatches. -/
private theorem objective_haplotypeMatrix (R : Fin n → Fin m → Option (Fin 4))
    (V : Fin m → Fin k → Fin 4) {U : Matrix (Fin n) (Fin k) ℝ} (σ : Fin n → Fin k)
    (hσ : ∀ i, U i = Pi.single (σ i) 1) :
    objective R U (haplotypeMatrix V) =
      ∑ i, ∑ j, (mismatch (R i j) (some (V j (σ i))) : ℝ) := by
  unfold objective
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mask, of_apply, Matrix.sub_apply, mul_transpose_apply_of_single (hσ i), readMatrix,
    haplotypeMatrix]
  exact half_sum_sq_mask (R i j) (V j (σ i))

/-- A matrix whose rows are standard basis vectors comes from an assignment of the rows. -/
private theorem exists_assignment {U : Matrix (Fin n) (Fin k) ℝ}
    (hU : ∀ i, ∃ p, U i = Pi.single p 1) : ∃ σ : Fin n → Fin k, ∀ i, U i = Pi.single (σ i) 1 :=
  ⟨fun i => (hU i).choose, fun i => (hU i).choose_spec⟩

/-- The square of a function that is affine along segments is convex. -/
private theorem convexOn_half_sum_sq {E ι κ : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    [Fintype κ] (g : ι → κ → E → ℝ)
    (hg : ∀ i j x y (a b : ℝ), a + b = 1 → g i j (a • x + b • y) = a * g i j x + b * g i j y) :
    ConvexOn ℝ Set.univ fun x => (1 / 2 : ℝ) * ∑ i, ∑ j, g i j x ^ 2 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, hg _ _ x y a b hab]
  have key : ∀ i j, (a * g i j x + b * g i j y) ^ 2 ≤ a * g i j x ^ 2 + b * g i j y ^ 2 := by
    intro i j
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [sq_nonneg (g i j x - g i j y), mul_nonneg ha hb]
  calc (1 / 2 : ℝ) * ∑ i, ∑ j, (a * g i j x + b * g i j y) ^ 2
      ≤ (1 / 2) * ∑ i, ∑ j, (a * g i j x ^ 2 + b * g i j y ^ 2) := by
        gcongr with i _ j _
        exact key i j
    _ = (1 / 2) * (a * ∑ i, ∑ j, g i j x ^ 2 + b * ∑ i, ∑ j, g i j y ^ 2) := by
        rw [mul_sum _ _ a, mul_sum _ _ b, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib]
    _ = a * ((1 / 2) * ∑ i, ∑ j, g i j x ^ 2) + b * ((1 / 2) * ∑ i, ∑ j, g i j y ^ 2) := by
        ring

/-- Clamping to `[0, 1]` moves a real number closer to every point of `[0, 1]`. -/
private theorem sq_sub_clamp_le {r y : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    (r - max 0 (min 1 y)) ^ 2 ≤ (r - y) ^ 2 := by
  rcases le_total y 0 with hy | hy
  · rw [min_eq_right (hy.trans zero_le_one), max_eq_left hy]
    nlinarith
  · rcases le_total y 1 with hy₁ | hy₁
    · rw [min_eq_right hy₁, max_eq_right hy]
    · rw [min_eq_left hy₁, max_eq_right zero_le_one]
      nlinarith

/-- The entries of `R̄` lie in `[0, 1]`. -/
private theorem readMatrix_mem_Icc (R : Fin n → Fin m → Option (Fin 4)) (i : Fin n)
    (e : Fin m × Fin 4) : 0 ≤ readMatrix R i e ∧ readMatrix R i e ≤ 1 := by
  simp only [readMatrix, of_apply]
  split_ifs <;> norm_num

/-- Exact second-order expansion of `f` in `V̄`. -/
private theorem objective_add (R : Fin n → Fin m → Option (Fin 4)) (U : Matrix (Fin n) (Fin k) ℝ)
    (W D : Matrix (Fin m × Fin 4) (Fin k) ℝ) :
    objective R U (W + D) = objective R U W -
        ∑ e, ∑ p, D e p * ((mask R (readMatrix R - U * Wᵀ))ᵀ * U) e p +
      (1 / 2) * ∑ i, ∑ e, mask R (U * Dᵀ) i e ^ 2 := by
  have hcross : ∑ i, ∑ e, mask R (readMatrix R - U * Wᵀ) i e * mask R (U * Dᵀ) i e =
      ∑ e, ∑ p, D e p * ((mask R (readMatrix R - U * Wᵀ))ᵀ * U) e p := by
    simp only [mask, of_apply, Matrix.mul_apply, transpose_apply, Matrix.sub_apply]
    calc ∑ i, ∑ e, (if (R i e.1).isSome then readMatrix R i e - ∑ p, U i p * W e p else 0) *
          (if (R i e.1).isSome then ∑ p, U i p * D e p else 0)
        = ∑ i, ∑ e, ∑ p, (if (R i e.1).isSome then readMatrix R i e - ∑ q, U i q * W e q
            else 0) * U i p * D e p := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun e _ => ?_
          split_ifs
          · rw [mul_sum]
            exact sum_congr rfl fun p _ => by ring
          · simp
      _ = ∑ e, ∑ p, D e p * ∑ i, (if (R i e.1).isSome then readMatrix R i e -
            ∑ q, U i q * W e q else 0) * U i p := by
          rw [sum_comm]
          refine sum_congr rfl fun e _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
  have hsplit : ∀ i e, mask R (readMatrix R - U * (W + D)ᵀ) i e =
      mask R (readMatrix R - U * Wᵀ) i e - mask R (U * Dᵀ) i e := by
    intro i e
    simp only [mask, of_apply, transpose_add, Matrix.mul_add, Matrix.sub_apply, Matrix.add_apply]
    split_ifs <;> ring
  unfold objective
  simp only [hsplit, sub_sq]
  rw [← hcross]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun e _ => by ring

/-- Clamping `V̄` entrywise to `[0, 1]` does not increase `f` when the rows of `U` are standard
basis vectors. -/
private theorem objective_clamp_le (R : Fin n → Fin m → Option (Fin 4))
    {U : Matrix (Fin n) (Fin k) ℝ} (σ : Fin n → Fin k) (hσ : ∀ i, U i = Pi.single (σ i) 1)
    (Y : Matrix (Fin m × Fin 4) (Fin k) ℝ) :
    objective R U (of fun e p => max 0 (min 1 (Y e p))) ≤ objective R U Y := by
  unfold objective
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun e _ => ?_) (by norm_num)
  simp only [mask, of_apply, Matrix.sub_apply, mul_transpose_apply_of_single (hσ i), of_apply]
  split_ifs
  · exact sq_sub_clamp_le (readMatrix_mem_Icc R i e).1 (readMatrix_mem_Icc R i e).2
  · simp

/-- When the rows of `U` are standard basis vectors, the projected gradient step with the step
size of Eq. (11) and `C ∈ (0, 2)` does not increase `f`. When the denominator of the step size is
`0`, so is the gradient, and the step does not depend on the step size. -/
private theorem objective_projectedGradientStep_le (R : Fin n → Fin m → Option (Fin 4))
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : ∀ i, ∃ p, U i = Pi.single p 1)
    (W : Matrix (Fin m × Fin 4) (Fin k) ℝ) {C : ℝ} (hC : C ∈ Set.Ioo 0 2) :
    let G := -((mask R (readMatrix R - U * Wᵀ))ᵀ * U)
    let α := C * (∑ e, ∑ p, G e p ^ 2) / ∑ i, ∑ e, mask R (U * Gᵀ) i e ^ 2
    objective R U (of fun e p => max 0 (min 1 ((W - α • G) e p))) ≤ objective R U W := by
  intro G α
  obtain ⟨σ, hσ⟩ := exists_assignment hU
  refine (objective_clamp_le R σ hσ (W - α • G)).trans ?_
  set s := ∑ e, ∑ p, G e p ^ 2 with hs
  set q := ∑ i, ∑ e, mask R (U * Gᵀ) i e ^ 2 with hq
  have hstep : ∀ a : ℝ, objective R U (W - a • G) = objective R U W - a * s + a ^ 2 / 2 * q := by
    intro a
    rw [sub_eq_add_neg, objective_add]
    have hG : (mask R (readMatrix R - U * Wᵀ))ᵀ * U = -G := by simp [G]
    have h1 : ∑ e, ∑ p, (-(a • G)) e p * (-G) e p = a * s := by
      rw [hs, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h2 : ∑ i, ∑ e, mask R (U * (-(a • G))ᵀ) i e ^ 2 = a ^ 2 * q := by
      rw [hq, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      simp only [mask, of_apply, transpose_neg, transpose_smul, Matrix.mul_neg,
        Matrix.mul_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hG, h1, h2]
    ring
  have hα : α = C * s / q := rfl
  have hs0 : 0 ≤ s := by positivity
  have hq0 : 0 ≤ q := by positivity
  rcases hq0.eq_or_lt with hq0 | hq0
  · -- `q = 0` forces `s = 0`, since `f` stays nonnegative along `-G`
    have hs' : s = 0 := by
      by_contra hne
      have hpos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
      have hf : 0 ≤ objective R U (W - ((objective R U W + 1) / s) • G) := by
        unfold objective
        positivity
      rw [hstep, ← hq0, div_mul_cancel₀ _ hpos.ne', mul_zero, add_zero] at hf
      linarith
    rw [hstep, hs', ← hq0]
    simp
  · rw [hstep, hα]
    have ht : 0 ≤ C * s / q := div_nonneg (mul_nonneg hC.1.le hs0) hq0.le
    have htq : C * s / q * q = C * s := div_mul_cancel₀ _ hq0.ne'
    have hsq : (C * s / q) ^ 2 / 2 * q = C * s / q * (C * s) / 2 := by
      rw [show (C * s / q) ^ 2 / 2 * q = C * s / q * (C * s / q * q) / 2 by ring, htq]
    rw [hsq]
    nlinarith [mul_nonneg (mul_nonneg ht hs0) (sub_nonneg.2 hC.2.le)]

/-! ### Main result -/

/-- **Minimum error correction as structured low-rank factorization** (Hashemi, Zhu and Vikalo,
*BMC Genomics* 19 (Suppl 4) (2018) 191, Methods, Eqs. (1)–(11) and the paragraphs that follow
them). Let $k \ge 1$, let `R` be the reads, with unfolding $\bar R$ (`readMatrix`), let $P_\Omega$
(`mask`) keep the entries of the covered fibres, and let
$f(U, \bar V) = \frac12 \|P_\Omega(\bar R - U \bar V^\top)\|_F^2$ (`objective`) for real
$U \in \mathbb R^{n \times k}$ and $\bar V \in \mathbb R^{4m \times k}$.

1. For every haplotype tensor $\mathcal V$ with unfolding $\bar V$ (`haplotypeMatrix`), since a
mismatching pair of basis vectors has squared distance $2$, $\mathrm{MEC}$ (`mecScore`) is the least
value of $f(U, \bar V)$ over the matrices $U \in \{0, 1\}^{n \times k}$ whose rows are standard
basis vectors, each assigning a read to one haplotype.
2. Hence the least MEC score over all haplotype tensors is the least value of $f(U, \bar V)$ over
all such $U$ and all unfoldings $\bar V$ of haplotype tensors.
3. $f$ is convex in $U$ for every fixed $\bar V$, and convex in $\bar V$ for every fixed $U$.
4. One round of the alternation of Eqs. (9) and (10) does not increase $f$. Let the rows of $U$
be standard basis vectors, let $\bar V \in \mathbb R^{4m \times k}$, and let $U'$ be a matrix
whose rows are standard basis vectors and which minimizes $f(\cdot, \bar V)$ over all such
matrices, as the exhaustive update of each row of $U$ over the standard basis vectors (Eq. (9))
gives, since each row enters $f$ through terms of its own. Let $C \in (0, 2)$, and at the updated
$U'$ let $\nabla f(\bar V) = -P_\Omega(\bar R - U' \bar V^\top)^\top U'$ and
$\alpha = C \|\nabla f(\bar V)\|_F^2 / \|P_\Omega(U' \nabla f(\bar V)^\top)\|_F^2$ (Eq. (11)).
Then the projected gradient step $\bar V' = \Pi_{[0,1]}(\bar V - \alpha \nabla f(\bar V))$
(Eq. (10)), where $\Pi_{[0,1]}$ replaces each entry $x$ by $\max(0, \min(1, x))$, satisfies
$f(U', \bar V') \le f(U, \bar V)$. The denominator of $\alpha$ is $0$ only when
$\nabla f(\bar V) = 0$, and then $\bar V' = \Pi_{[0,1]}(\bar V)$ whatever $\alpha$ is, so
Lean's convention $x / 0 = 0$ for the quotient there does not change the statement. -/
theorem mecScore_lowRankFactorization [NeZero k] (R : Fin n → Fin m → Option (Fin 4)) :
    (∀ V : Fin m → Fin k → Fin 4, IsLeast {x | ∃ U : Matrix (Fin n) (Fin k) ℝ,
        (∀ i, ∃ p, U i = Pi.single p 1) ∧ objective R U (haplotypeMatrix V) = x}
        (mecScore R V : ℝ)) ∧
    (∃ x : ℝ, IsLeast (Set.range fun V : Fin m → Fin k → Fin 4 => (mecScore R V : ℝ)) x ∧
      IsLeast {y | ∃ (U : Matrix (Fin n) (Fin k) ℝ) (V : Fin m → Fin k → Fin 4),
        (∀ i, ∃ p, U i = Pi.single p 1) ∧ objective R U (haplotypeMatrix V) = y} x) ∧
    (∀ W : Matrix (Fin m × Fin 4) (Fin k) ℝ, ConvexOn ℝ Set.univ fun U => objective R U W) ∧
    (∀ U : Matrix (Fin n) (Fin k) ℝ, ConvexOn ℝ Set.univ fun W => objective R U W) ∧
    ∀ U : Matrix (Fin n) (Fin k) ℝ, (∀ i, ∃ p, U i = Pi.single p 1) →
      ∀ (W : Matrix (Fin m × Fin 4) (Fin k) ℝ) (U' : Matrix (Fin n) (Fin k) ℝ),
        (∀ i, ∃ p, U' i = Pi.single p 1) →
        IsMinOn (fun X => objective R X W) {X | ∀ i, ∃ p, X i = Pi.single p 1} U' →
        ∀ C : ℝ, C ∈ Set.Ioo 0 2 →
          let G := -((mask R (readMatrix R - U' * Wᵀ))ᵀ * U')
          let α := C * (∑ e, ∑ p, G e p ^ 2) / ∑ i, ∑ e, mask R (U' * Gᵀ) i e ^ 2
          objective R U' (of fun e p => max 0 (min 1 ((W - α • G) e p))) ≤
            objective R U W := by
  -- 1. the factorization identity for a fixed haplotype tensor
  have h1 : ∀ V : Fin m → Fin k → Fin 4, IsLeast {x | ∃ U : Matrix (Fin n) (Fin k) ℝ,
      (∀ i, ∃ p, U i = Pi.single p 1) ∧ objective R U (haplotypeMatrix V) = x}
      (mecScore R V : ℝ) := by
    intro V
    constructor
    · choose σ hσ using fun i => exists_mem_eq_inf' (univ_nonempty (α := Fin k))
        fun p => ∑ j, mismatch (R i j) (some (V j p))
      refine ⟨of fun i => Pi.single (σ i) 1, fun i => ⟨σ i, rfl⟩, ?_⟩
      rw [objective_haplotypeMatrix R V (U := of fun i => Pi.single (σ i) 1) σ fun i => rfl,
        mecScore]
      push_cast
      refine sum_congr rfl fun i _ => ?_
      rw [(hσ i).2]
      push_cast
      rfl
    · rintro x ⟨U, hU, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_assignment hU
      rw [objective_haplotypeMatrix R V σ hσ, mecScore]
      push_cast
      gcongr with i _
      exact_mod_cast inf'_le _ (mem_univ (σ i))
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  -- 2. the joint minimum
  · obtain ⟨V₀, hV₀⟩ := exists_min_image (univ : Finset (Fin m → Fin k → Fin 4))
      (fun V => mecScore R V) univ_nonempty
    refine ⟨mecScore R V₀, ⟨⟨V₀, rfl⟩, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro _ ⟨V, rfl⟩
      exact Nat.cast_le.2 (hV₀.2 V (mem_univ V))
    · obtain ⟨U, hU, hx⟩ := (h1 V₀).1
      exact ⟨U, V₀, hU, hx⟩
    · rintro y ⟨U, V, hU, rfl⟩
      exact (Nat.cast_le.2 (hV₀.2 V (mem_univ V))).trans ((h1 V).2 ⟨U, hU, rfl⟩)
  -- 3. convexity in each factor
  · intro W
    refine convexOn_half_sum_sq (fun i e U => mask R (readMatrix R - U * Wᵀ) i e) ?_
    intro i e U U' a b hab
    simp only [mask, of_apply, Matrix.sub_apply, Matrix.add_mul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · linear_combination (readMatrix R i e) * hab.symm
    · simp
  · intro U
    refine convexOn_half_sum_sq (fun i e W => mask R (readMatrix R - U * Wᵀ) i e) ?_
    intro i e W W' a b hab
    simp only [mask, of_apply, Matrix.sub_apply, transpose_add, transpose_smul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · linear_combination (readMatrix R i e) * hab.symm
    · simp
  -- 4. one round: the step at `U'` does not increase `f(U', ·)`, and `U'` minimizes `f(·, W)`
  · intro U hU W U' hU' hmin C hC
    exact (objective_projectedGradientStep_le R hU' W hC).trans (isMinOn_iff.1 hmin U hU)

end Domains.Biology.ComputationalBiology.TensorHaplotypeAssembly
