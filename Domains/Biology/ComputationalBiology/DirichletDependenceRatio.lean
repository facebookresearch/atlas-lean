/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MutualInformation
public import MathlibExt.Probability.Distributions.DirichletMultinomialMarginal
import Mathlib.Tactic

/-!
# Dirichlet-marginal dependence ratio of alignment columns

Two columns of a multiple alignment of `N` sequences over a finite alphabet `A` (the 20 amino
acids in the source) are maps `x y : Fin N → Option A`, where `none` is a gap. Sequences with a
gap in either column are discarded. Among the `n` remaining sequences (`gapFreeCount`),
`pairCount x y (a, b)` counts the residue pairs `(a, b)`, and `firstCount`, `secondCount` count
the residues of each column. With a symmetric Dirichlet prior of parameter `λ` on the residue
distribution of one column and `λ'` on the joint distribution of a pair, the probabilities of
the column data and of the pair data are Dirichlet–multinomial marginal likelihoods
(`ProbabilityTheory.dirichletMarginal`), and the dependence of the two columns is
`R = P(D_ij) / (P(D_i) P(D_j))` (`dependenceRatio`).

## Main results

* `dependenceRatio_eq`: the Gamma-function formulas for `P(D_i)`, `P(D_j)` and `P(D_ij)`, with
  `|A|` and `|A|²` in place of 20 and 20².
* `ofReal_dependenceRatio_eq_lintegral`: each of the three probabilities is the integral of its
  multinomial likelihood against the Dirichlet prior.
* `exists_abs_log_dependenceRatio_sub_le`: `log R = n I + O(log n)` uniformly over alignments
  with `n ≥ 2`, where `I` (`empiricalMI`) is the mutual information of the empirical joint
  distribution of the gap-free residue pairs (`empiricalJoint`), in nats.
* `sum_dirichletMarginal_pair`, `sum_dirichletMarginal_pair_eq_iff`: summing the pair model's
  probability of an ordered gap-free pair sample over the residues of the second column gives
  the single-column marginal likelihood with parameter `|A| λ'`; so for `|A| ≥ 2` the pair model
  and the single-column model give every sample of one column the same probability exactly when
  `λ = |A| λ'`.

The source's observation that treating gaps as a 21st letter creates spurious dependence between
nearby columns is empirical and is not formalized; gaps are only excluded from the counts. Nor is
the reading of `R` as a finite-sample version of `e^{n I}` that penalizes the free parameters of
a joint distribution, beyond the `O(log n)` bound.

## References

* L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in
  protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
  <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
  equations (2)–(5).
-/

@[expose] public section

set_option autoImplicit false

open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.ComputationalBiology.DirichletDependenceRatio

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

/-- **Gap-free residue-pair counts.** For two alignment columns `x y : Fin N → Option A` (`none`
a gap) and residues `(a, b)`, the number of sequences `k` with `x k = some a` and `y k = some b`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the counts `n^{ij}_{αβ}` of equation (3). -/
def pairCount (x y : Fin N → Option A) (p : A × A) : ℕ :=
  #{k | x k = some p.1 ∧ y k = some p.2}

/-- **First-column residue counts.** For two alignment columns `x y : Fin N → Option A` and a
residue `a`, the number of sequences `k` with `x k = some a` and no gap at `y k`. Sequences with a
gap in the second column are excluded.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the counts `n^i_α` of equation (2), with the pairs that contain a gap discarded. -/
def firstCount (x y : Fin N → Option A) (a : A) : ℕ :=
  #{k | x k = some a ∧ (y k).isSome}

/-- **Second-column residue counts.** For two alignment columns `x y : Fin N → Option A` and a
residue `b`, the number of sequences `k` with no gap at `x k` and `y k = some b`. Sequences with a
gap in the first column are excluded.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the counts `n^j_β` of equation (2), with the pairs that contain a gap discarded. -/
def secondCount (x y : Fin N → Option A) (b : A) : ℕ :=
  #{k | (x k).isSome ∧ y k = some b}

/-- **Number of gap-free sequences.** For two alignment columns `x y : Fin N → Option A`, the
number `n` of sequences `k` with a residue, not a gap, in both columns.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the number `n` of equations (2)–(5), with the pairs that contain a gap discarded. -/
def gapFreeCount (x y : Fin N → Option A) : ℕ :=
  #{k | (x k).isSome ∧ (y k).isSome}

/-- **Dirichlet-marginal dependence ratio.** For Dirichlet parameters `λ` (one column) and `λ'`
(a pair of columns) and two alignment columns `x y : Fin N → Option A`,
`R = P(D_ij) / (P(D_i) P(D_j))`, where `P(D_ij)` is the Dirichlet–multinomial marginal
likelihood of the gap-free pair counts with parameter `λ'` on every pair of residues, and
`P(D_i)`, `P(D_j)` are those of the residue counts of each column with parameter `λ` on every
residue.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equations (2), (3) and (4). -/
noncomputable def dependenceRatio (lam lam' : ℝ) (x y : Fin N → Option A) : ℝ :=
  dirichletMarginal (fun _ : A × A => lam') (pairCount x y) /
    (dirichletMarginal (fun _ : A => lam) (firstCount x y) *
      dirichletMarginal (fun _ : A => lam) (secondCount x y))

/-- **Summing pair counts over the second residue.** For alignment columns `x y` and a residue
`a`, `∑_b pairCount x y (a, b) = firstCount x y a`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equations (2) and (3). -/
theorem sum_pairCount_left (x y : Fin N → Option A) (a : A) :
    ∑ b, pairCount x y (a, b) = firstCount x y a := by
  simp only [pairCount, firstCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases x k with _ | a' <;> rcases y k with _ | b' <;> simp
  by_cases hab : a' = a <;> simp [hab, Finset.filter_eq]

/-- **Summing pair counts over the first residue.** For alignment columns `x y` and a residue
`b`, `∑_a pairCount x y (a, b) = secondCount x y b`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equations (2) and (3). -/
theorem sum_pairCount_right (x y : Fin N → Option A) (b : A) :
    ∑ a, pairCount x y (a, b) = secondCount x y b := by
  simp only [pairCount, secondCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases x k with _ | a' <;> rcases y k with _ | b' <;> simp
  by_cases hab : b' = b <;> simp [hab, Finset.filter_eq]

/-- **Total of the first-column counts.** For alignment columns `x y`,
`∑_a firstCount x y a = gapFreeCount x y`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (2). -/
theorem sum_firstCount (x y : Fin N → Option A) :
    ∑ a, firstCount x y a = gapFreeCount x y := by
  simp only [firstCount, gapFreeCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases x k with _ | a' <;> rcases y k with _ | b' <;> simp

/-- **Total of the second-column counts.** For alignment columns `x y`,
`∑_b secondCount x y b = gapFreeCount x y`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (2). -/
theorem sum_secondCount (x y : Fin N → Option A) :
    ∑ b, secondCount x y b = gapFreeCount x y := by
  simp only [secondCount, gapFreeCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases x k with _ | a' <;> rcases y k with _ | b' <;> simp

/-- **Total of the pair counts.** For alignment columns `x y`,
`∑_p pairCount x y p = gapFreeCount x y`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (3). -/
theorem sum_pairCount (x y : Fin N → Option A) : ∑ p, pairCount x y p = gapFreeCount x y := by
  rw [Fintype.sum_prod_type, ← sum_firstCount]
  exact Finset.sum_congr rfl fun a _ => sum_pairCount_left x y a

/-- **Empirical joint distribution of two columns.** For two alignment columns with `n > 0`
gap-free sequences, the probability mass function on residue pairs that gives `(a, b)` the mass
`pairCount x y (a, b) / n`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the empirical joint distribution of the columns in equation (5). -/
noncomputable def empiricalJoint (x y : Fin N → Option A) (h : 0 < gapFreeCount x y) :
    PMF (A × A) :=
  PMF.ofFintype (fun p => (pairCount x y p : ℝ≥0∞) / gapFreeCount x y) (by
    rw [← ENNReal.sum_div, ← Nat.cast_sum, sum_pairCount]
    exact ENNReal.div_self (by exact_mod_cast h.ne') (ENNReal.natCast_ne_top _))

/-- **Empirical mutual information of two columns.** For two alignment columns with `n > 0`
gap-free sequences, the mutual information in nats (`InformationTheory.mutualInfo`) of their
empirical joint distribution `empiricalJoint x y h`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the mutual information `I_ij` of equation (5). -/
noncomputable def empiricalMI (x y : Fin N → Option A) (h : 0 < gapFreeCount x y) : ℝ :=
  InformationTheory.mutualInfo (empiricalJoint x y h)

/-- **Masses of the empirical joint distribution.** For alignment columns with `n > 0`
gap-free sequences, the empirical joint distribution gives the pair `p` the real mass
`pairCount x y p / n`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (5). -/
theorem toReal_empiricalJoint (x y : Fin N → Option A) (h : 0 < gapFreeCount x y) (p : A × A) :
    (empiricalJoint x y h p).toReal = pairCount x y p / gapFreeCount x y := by
  rw [empiricalJoint, PMF.ofFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- **Gamma-function formula for the dependence ratio.** For all real `λ`, `λ'` and alignment
columns with `n` gap-free sequences over an alphabet of `q = |A|` residues, the dependence ratio
is `P(D_ij) / (P(D_i) P(D_j))` with
`P(D_i) = Γ(q λ) / Γ(n + q λ) · ∏_a Γ(n^i_a + λ) / Γ(λ)` and
`P(D_ij) = Γ(q² λ') / Γ(n + q² λ') · ∏_{ab} Γ(n^{ij}_{ab} + λ') / Γ(λ')`, and `P(D_j)` like
`P(D_i)`, where `n^i_a`, `n^j_b` and `n^{ij}_{ab}` are `firstCount`, `secondCount` and
`pairCount`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equations (2), (3) and (4) with `q = 20`. -/
theorem dependenceRatio_eq (lam lam' : ℝ) (x y : Fin N → Option A) :
    dependenceRatio lam lam' x y =
      (Gamma (Fintype.card A ^ 2 * lam') / Gamma (gapFreeCount x y + Fintype.card A ^ 2 * lam') *
          ∏ p, Gamma (pairCount x y p + lam') / Gamma lam') /
        ((Gamma (Fintype.card A * lam) / Gamma (gapFreeCount x y + Fintype.card A * lam) *
            ∏ a, Gamma (firstCount x y a + lam) / Gamma lam) *
          (Gamma (Fintype.card A * lam) / Gamma (gapFreeCount x y + Fintype.card A * lam) *
            ∏ b, Gamma (secondCount x y b + lam) / Gamma lam)) := by
  have h1 : ∑ p, (pairCount x y p : ℝ) = gapFreeCount x y := by
    exact_mod_cast sum_pairCount x y
  have h2 : ∑ a, (firstCount x y a : ℝ) = gapFreeCount x y := by
    exact_mod_cast sum_firstCount x y
  have h3 : ∑ b, (secondCount x y b : ℝ) = gapFreeCount x y := by
    exact_mod_cast sum_secondCount x y
  simp only [dependenceRatio, dirichletMarginal, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, nsmul_eq_mul, h1, h2, h3]
  push_cast
  simp only [sq, add_comm (gapFreeCount x y : ℝ), add_comm (lam : ℝ), add_comm (lam' : ℝ)]

/-- **The dependence ratio as a ratio of Dirichlet integrals.** For enumerations
`e : A ≃ Fin (m + 1)` of the residues and `e₂ : A × A ≃ Fin (m₂ + 1)` of the residue pairs and
`λ, λ' > 0`, the dependence ratio, as an extended nonnegative real, is the integral of the pair
likelihood `∏_{ab} w_{ab} ^ n^{ij}_{ab}` against `Dir(λ', …, λ')` divided by the product of the
integrals of the column likelihoods `∏_a w_a ^ n^i_a` and `∏_b w_b ^ n^j_b` against
`Dir(λ, …, λ)`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equations (2), (3) and (4), "integrating over all possible distributions". -/
theorem ofReal_dependenceRatio_eq_lintegral {m m₂ : ℕ} (e : A ≃ Fin (m + 1))
    (e₂ : A × A ≃ Fin (m₂ + 1)) {lam lam' : ℝ} (hlam : 0 < lam) (hlam' : 0 < lam')
    (x y : Fin N → Option A) :
    ENNReal.ofReal (dependenceRatio lam lam' x y) =
      (∫⁻ θ, ∏ p, ENNReal.ofReal (θ (e₂ p)) ^ pairCount x y p ∂dirichletMeasure fun _ => lam') /
        ((∫⁻ θ, ∏ a, ENNReal.ofReal (θ (e a)) ^ firstCount x y a
            ∂dirichletMeasure fun _ => lam) *
          (∫⁻ θ, ∏ b, ENNReal.ofReal (θ (e b)) ^ secondCount x y b
            ∂dirichletMeasure fun _ => lam)) := by
  have : Nonempty A := ⟨e.symm 0⟩
  have hP : ∫⁻ θ, ∏ p, ENNReal.ofReal (θ (e₂ p)) ^ pairCount x y p ∂dirichletMeasure
      (fun _ => lam') = ENNReal.ofReal (dirichletMarginal (fun _ => lam') (pairCount x y)) :=
    lintegral_prod_pow_dirichletMeasure_equiv e₂ (fun _ => hlam') _
  have hF : ∀ c : A → ℕ, ∫⁻ θ, ∏ a, ENNReal.ofReal (θ (e a)) ^ c a ∂dirichletMeasure
      (fun _ => lam) = ENNReal.ofReal (dirichletMarginal (fun _ => lam) c) := fun c =>
    lintegral_prod_pow_dirichletMeasure_equiv e (fun _ => hlam) c
  rw [hP, hF, hF, dependenceRatio,
    ← ENNReal.ofReal_mul (dirichletMarginal_pos (fun _ => hlam) _).le,
    ENNReal.ofReal_div_of_pos (mul_pos (dirichletMarginal_pos (fun _ => hlam) _)
      (dirichletMarginal_pos (fun _ => hlam) _))]

-- `n I` as a combination of the three maximized log-likelihoods.
private theorem mul_empiricalMI (x y : Fin N → Option A) (h : 0 < gapFreeCount x y) :
    (gapFreeCount x y : ℝ) * empiricalMI x y h =
      ∑ p, (pairCount x y p : ℝ) * log (pairCount x y p / gapFreeCount x y) -
        ∑ a, (firstCount x y a : ℝ) * log (firstCount x y a / gapFreeCount x y) -
          ∑ b, (secondCount x y b : ℝ) * log (secondCount x y b / gapFreeCount x y) := by
  set n : ℝ := (gapFreeCount x y : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast h
  have hl : ∀ a, ∑ b, (pairCount x y (a, b) : ℝ) / n = firstCount x y a / n := fun a => by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_pairCount_left]
  have hr : ∀ b, ∑ a, (pairCount x y (a, b) : ℝ) / n = secondCount x y b / n := fun b => by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_pairCount_right]
  have hterm : ∀ a b, n * ((pairCount x y (a, b) : ℝ) / n *
      log ((pairCount x y (a, b) : ℝ) / n / (firstCount x y a / n * (secondCount x y b / n)))) =
      (pairCount x y (a, b) : ℝ) * log (pairCount x y (a, b) / n) -
        (pairCount x y (a, b) : ℝ) * log (firstCount x y a / n) -
          (pairCount x y (a, b) : ℝ) * log (secondCount x y b / n) := by
    intro a b
    rcases Nat.eq_zero_or_pos (pairCount x y (a, b)) with h0 | hpos
    · simp [h0]
    have hle1 : pairCount x y (a, b) ≤ firstCount x y a := by
      rw [← sum_pairCount_left]
      exact Finset.single_le_sum (f := fun j => pairCount x y (a, j))
        (fun j _ => Nat.zero_le _) (mem_univ b)
    have hle2 : pairCount x y (a, b) ≤ secondCount x y b := by
      rw [← sum_pairCount_right]
      exact Finset.single_le_sum (f := fun j => pairCount x y (j, b))
        (fun j _ => Nat.zero_le _) (mem_univ a)
    have hc : (0 : ℝ) < pairCount x y (a, b) := by exact_mod_cast hpos
    have hc1 : (0 : ℝ) < firstCount x y a := by exact_mod_cast lt_of_lt_of_le hpos hle1
    have hc2 : (0 : ℝ) < secondCount x y b := by exact_mod_cast lt_of_lt_of_le hpos hle2
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
    field_simp
    ring
  rw [empiricalMI, InformationTheory.mutualInfo_eq_sum]
  simp only [toReal_empiricalJoint, ← hn, hl, hr, Finset.mul_sum, hterm]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_pairCount_left]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_pairCount_right]

/-- **Log dependence ratio versus mutual information.** For positive
Dirichlet parameters `λ` and `λ'` over a nonempty alphabet `A` there is a constant `K` such that
for all alignment columns `x y : Fin N → Option A` with `n ≥ 2` gap-free sequences,
`|log R - n I| ≤ K log n`, where `R` is the dependence ratio and `I` the empirical mutual
information. `K` depends only on `λ`, `λ'` and the alphabet, not on the alignment.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (5), `R_ij ≈ e^{n I_ij}` for large `n`. -/
theorem exists_abs_log_dependenceRatio_sub_le [Nonempty A] {lam lam' : ℝ} (hlam : 0 < lam)
    (hlam' : 0 < lam') :
    ∃ K, ∀ (N : ℕ) (x y : Fin N → Option A) (h : 2 ≤ gapFreeCount x y),
      |log (dependenceRatio lam lam' x y) - gapFreeCount x y * empiricalMI x y (by omega)| ≤
        K * log (gapFreeCount x y) := by
  obtain ⟨K₁, hK₁, h₁⟩ :=
    exists_abs_log_dirichletMarginal_sub_le (α := fun _ : A × A => lam') fun _ => hlam'
  obtain ⟨K₂, hK₂, h₂⟩ := exists_abs_log_dirichletMarginal_sub_le (α := fun _ : A => lam)
    fun _ => hlam
  refine ⟨(K₁ + 2 * K₂) * (1 / log 2 + 1), fun N x y h => ?_⟩
  have hpos : 0 < gapFreeCount x y := by omega
  set n : ℝ := (gapFreeCount x y : ℝ) with hn
  have hn2 : (2 : ℝ) ≤ n := by rw [hn]; exact_mod_cast h
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hlogn : log 2 ≤ log n := Real.log_le_log (by norm_num) hn2
  have h1 : ∑ p, (pairCount x y p : ℝ) = n := by rw [hn]; exact_mod_cast sum_pairCount x y
  have h2 : ∑ a, (firstCount x y a : ℝ) = n := by rw [hn]; exact_mod_cast sum_firstCount x y
  have h3 : ∑ b, (secondCount x y b : ℝ) = n := by rw [hn]; exact_mod_cast sum_secondCount x y
  have e₁ := h₁ (pairCount x y)
  have e₂ := h₂ (firstCount x y)
  have e₃ := h₂ (secondCount x y)
  rw [h1] at e₁
  rw [h2] at e₂
  rw [h3] at e₃
  have hP := dirichletMarginal_pos (fun _ : A × A => hlam') (pairCount x y)
  have hF := dirichletMarginal_pos (fun _ : A => hlam) (firstCount x y)
  have hS := dirichletMarginal_pos (fun _ : A => hlam) (secondCount x y)
  have hlogR : log (dependenceRatio lam lam' x y) =
      log (dirichletMarginal (fun _ : A × A => lam') (pairCount x y)) -
        log (dirichletMarginal (fun _ : A => lam) (firstCount x y)) -
          log (dirichletMarginal (fun _ : A => lam) (secondCount x y)) := by
    rw [dependenceRatio, log_div hP.ne' (mul_pos hF hS).ne', log_mul hF.ne' hS.ne']
    ring
  rw [hlogR, mul_empiricalMI x y hpos, ← hn]
  have hone : 1 + log n ≤ (1 / log 2 + 1) * log n := by
    rw [add_mul, one_div, inv_mul_eq_div, one_mul, add_le_add_iff_right, le_div_iff₀ hlog2,
      one_mul]
    exact hlogn
  calc _ ≤ K₁ * (1 + log n) + K₂ * (1 + log n) + K₂ * (1 + log n) := by
        rw [abs_le] at e₁ e₂ e₃ ⊢
        constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2]
    _ = (K₁ + 2 * K₂) * (1 + log n) := by ring
    _ ≤ (K₁ + 2 * K₂) * ((1 / log 2 + 1) * log n) :=
        mul_le_mul_of_nonneg_left hone (by positivity)
    _ = _ := by ring

/-- **Pair-model marginal of one column.** For a nonempty alphabet `A`, `λ' > 0` and a sequence
`s` of `N` residues, summing over all sequences `t` of second residues the pair model's
probability (parameter `λ'` on every pair) of the ordered pair sample `(s k, t k)` gives the
single-column marginal likelihood of `s` with parameter `|A| λ'` on every residue.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the consistency condition `λ = 20 λ'` stated after equation (3). -/
theorem sum_dirichletMarginal_pair [Nonempty A] {lam' : ℝ} (hlam' : 0 < lam') (s : Fin N → A) :
    ∑ t : Fin N → A, dirichletMarginal (fun _ : A × A => lam') (fun p => #{k | (s k, t k) = p}) =
      dirichletMarginal (fun _ : A => Fintype.card A * lam') (fun a => #{k | s k = a}) := by
  rw [sum_dirichletMarginal_prod (fun _ => hlam') s]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

-- The marginal likelihood of a constant sample of size two.
private theorem dirichletMarginal_const_two [Nonempty A] {μ : ℝ} (hμ : 0 < μ) (a₀ : A) :
    dirichletMarginal (fun _ : A => μ) (fun a => #{k : Fin 2 | (fun _ => a₀) k = a}) =
      (μ + 1) / (Fintype.card A * (Fintype.card A * μ + 1)) := by
  have hc : (fun a => #{k : Fin 2 | (fun _ => a₀) k = a}) = fun a => if a = a₀ then 2 else 0 := by
    funext a
    by_cases ha : a = a₀
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  rw [hc, dirichletMarginal_eq_prod_ascPochhammer (fun _ => hμ)]
  have hprod : ∏ a, (ascPochhammer ℝ (if a = a₀ then 2 else 0)).eval μ = μ * (μ + 1) := by
    rw [Finset.prod_eq_single a₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp [ascPochhammer_succ_eval]
  have hsum : ∑ a : A, (if a = a₀ then 2 else 0) = 2 := by simp
  rw [hprod, hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ascPochhammer_succ_eval,
    ascPochhammer_zero, Polynomial.eval_one]
  have hq : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  field_simp
  push_cast
  ring

/-- **Consistency of the column and pair priors.** Let `A` have at least two residues and
`λ, λ' > 0`. Summing the pair model's probability of an ordered gap-free pair sample over the
residues of the second column gives the single-column model's probability of the first column's
sample for every sample size `N` and every sample exactly when `λ = |A| λ'`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the consistency condition `λ = 20 λ'` stated after equation (3). -/
theorem sum_dirichletMarginal_pair_eq_iff [Nonempty A] (hA : 2 ≤ Fintype.card A) {lam lam' : ℝ}
    (hlam : 0 < lam) (hlam' : 0 < lam') :
    (∀ (N : ℕ) (s : Fin N → A),
        ∑ t : Fin N → A, dirichletMarginal (fun _ : A × A => lam')
          (fun p => #{k | (s k, t k) = p}) =
        dirichletMarginal (fun _ : A => lam) (fun a => #{k | s k = a})) ↔
      lam = Fintype.card A * lam' := by
  constructor
  · intro H
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have h := H 2 fun _ => a₀
    rw [sum_dirichletMarginal_pair hlam',
      dirichletMarginal_const_two (by positivity) a₀, dirichletMarginal_const_two hlam a₀] at h
    have hq : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hA
    have hq0 : (0 : ℝ) < Fintype.card A := by linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have : (Fintype.card A - 1 : ℝ) * (Fintype.card A * (lam - Fintype.card A * lam')) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · linarith
  · rintro rfl N s
    exact sum_dirichletMarginal_pair hlam' s

end Domains.Biology.ComputationalBiology.DirichletDependenceRatio
