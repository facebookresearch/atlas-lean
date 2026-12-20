/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Ensemble
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.States.Pure.Qubit
import QuantumInfo.States.Entanglement
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Pairwise overlaps and the entropy of a pure-state ensemble

At fixed priors, larger pairwise overlaps cannot raise the entropy of a pure qubit ensemble;
for qutrits they can.

## i. Overview

Purity is a weighted sum of squared overlap magnitudes. In dimension two it determines
the larger eigenvalue, which in turn determines the entropy.

Lifting a planar trine into a third coordinate gives a common component to each state.
The pairwise overlaps and the entropy can then both increase, despite unchanged priors.

## ii. Key results

- `qubit_entropy_antitone`: for two pure qubit ensembles with the same priors, if every pairwise
  overlap magnitude is at least as large in the second, its average state has no larger von
  Neumann entropy.
- `exists_qutrit_reversal`: two uniform qutrit ensembles whose pairwise overlap magnitudes all
  rise from $1/2$ to $5/8$ while the entropy of the average state strictly increases.

## iii. Table of contents

- The qubit comparison: `qubit_entropy_antitone`.
- Three states in three dimensions: `exists_qutrit_reversal`.

## iv. References

- R. Jozsa and J. Schlienz, *Distinguishability of States and von Neumann Entropy*,
  Phys. Rev. A 62 (2000), 012301, read in quant-ph/9911009v1 (1999).
-/

noncomputable section
open Matrix Ensemble
open scoped InnerProductSpace
namespace PhyslibExt.QuantumInfo.EnsembleOverlapEntropy

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
/-- The density state obtained by forgetting the ensemble label. -/
private abbrev avg (e : PEnsemble d ι) := Ensemble.mix (Ensemble.toMEnsemble e)
private lemma sum_proj (e : PEnsemble d ι) :
    (avg e).M = ∑ i, (e.distr i : ℝ) • (MState.pure (e.states i)).M := by
  apply Subtype.ext
  change (avg e).m = (∑ i, (e.distr i : ℝ) • (MState.pure (e.states i)).M).mat
  rw [HermitianMat.mat_finset_sum]; exact mix_of (Ensemble.toMEnsemble e)
private lemma purity_pairs (e : PEnsemble d ι) : ((avg e).purity : ℝ)=
    ∑ i, ∑ j, (e.distr i : ℝ) * (e.distr j : ℝ) * ‖Braket.dot (e.states i) (e.states j)‖ ^ 2 := by
  change inner ℝ (avg e).M (avg e).M = _; rw [sum_proj]
  rw [sum_inner]; apply Finset.sum_congr rfl; intro i _
  rw [inner_sum]; apply Finset.sum_congr rfl; intro j _
  rw [real_inner_smul_left, real_inner_smul_right]
  have eq := MState.pure_inner (ψ := e.states i) (φ := e.states j)
  change inner ℝ (MState.pure (e.states i)).M (MState.pure (e.states j)).M = _ at eq; rw [eq]; ring
/-- The larger of the two eigenvalues, without an ordering assumption on spectral indices. -/
private abbrev top (ρ : MState Qubit) := max (ρ.spectrum 0 : ℝ) (ρ.spectrum 1 : ℝ)
private lemma qubit_shape (ρ : MState Qubit) :
    top ρ ∈ Set.Icc (2 : ℝ)⁻¹ 1 ∧ Sᵥₙ ρ = Real.binEntropy (top ρ) ∧
    (ρ.purity : ℝ) = (top ρ) ^ 2 + (1 - top ρ) ^ 2 := by
  let a : ℝ := ρ.spectrum 0; let b : ℝ := ρ.spectrum 1
  have sum : a + b = 1 := by have q := ρ.spectrum.normalized; rwa [Fin.sum_univ_two] at q
  have ent : Sᵥₙ ρ = Real.negMulLog a + Real.negMulLog b := by
    change (∑ i, Real.negMulLog (ρ.spectrum i)) = _
    rw [Fin.sum_univ_two]
  have pur : (ρ.purity : ℝ) = a ^ 2 + b ^ 2 := by
    change inner ℝ ρ.M ρ.M = _
    rw [real_inner_self_eq_norm_sq, HermitianMat.norm_eq_sum_eigenvalues_sq, Fin.sum_univ_two]
    rfl
  have ap : a ≤ 1 := (ρ.spectrum 0).2.2; have bp : b ≤ 1 := (ρ.spectrum 1).2.2
  change max a b ∈ _ ∧ _ = Real.binEntropy (max a b) ∧ _ = _
  rcases le_total a b with h|h
  · rw [top, max_eq_right h, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - b = a by linarith, ent, pur]
    exact ⟨⟨by linarith, bp⟩, add_comm .., add_comm ..⟩
  · rw [top, max_eq_left h, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - a = b by linarith, ent, pur]
    exact ⟨⟨by linarith, ap⟩, rfl, rfl⟩
private lemma entropy_of_purity (ρ σ : MState Qubit) (h : (ρ.purity : ℝ) ≤ σ.purity) :
    Sᵥₙ σ ≤ Sᵥₙ ρ := by
  obtain ⟨ar, er, pr⟩:=qubit_shape ρ; obtain ⟨as, es, ps⟩:=qubit_shape σ
  rw [er, es]; apply Real.binEntropy_strictAntiOn.antitoneOn ar as
  rw [pr, ps] at h
  by_contra! z
  nlinarith [mul_pos (sub_pos.mpr z) (show 0 < top ρ + top σ - 1 by linarith [as.1])]
/-- **Pure qubit ensembles: larger overlaps cannot increase entropy.** Compare two finite
ensembles of unit kets with identical priors. If every pair of distinct labels has at least
as large an overlap magnitude in the second ensemble as in the first, its average state's
von Neumann entropy is no larger. Zero priors and repeated kets are allowed.

Source: R. Jozsa and J. Schlienz, *Distinguishability of States and von Neumann Entropy*,
Phys. Rev. A 62 (2000), 012301, [DOI](https://doi.org/10.1103/PhysRevA.62.012301), read in
[quant-ph/9911009v1, Lemma 3 and (7), pp. 5–6](https://arxiv.org/pdf/quant-ph/9911009v1#page=5). -/
public theorem qubit_entropy_antitone (e f : PEnsemble Qubit ι) (hp : e.distr = f.distr)
    (h : ∀ i j, i ≠ j → ‖Braket.dot (e.states i) (e.states j)‖ ≤
      ‖Braket.dot (f.states i) (f.states j)‖) :
    Sᵥₙ (Ensemble.mix (Ensemble.toMEnsemble f)) ≤ Sᵥₙ (Ensemble.mix (Ensemble.toMEnsemble e)) := by
  apply entropy_of_purity; rw [purity_pairs, purity_pairs, hp]
  apply Finset.sum_le_sum
  intro i _; apply Finset.sum_le_sum; intro j _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (f.distr i).2.1 (f.distr j).2.1)
  apply pow_le_pow_left₀ (norm_nonneg _); by_cases z : i = j
  · subst j; simp
  · exact h i j z

/-- Coordinates for a planar triple and a lifted triple, one unit ket per row. -/
private def amp (lifted : Bool) : Fin 3 → Fin 3 → ℝ :=
  let r := Real.sqrt 3 / 2
  if lifted then ![![1 / 2, 0, r], ![-1 / 4, r / 2, r], ![-1 / 4, -r / 2, r]]
  else ![![1, 0, 0], ![1 / 2, r, 0], ![-1 / 2, r, 0]]
private lemma amp_norm (b : Bool) (i : Fin 3) : ∑ k, amp b i k ^ 2 = 1 := by
  cases b <;> fin_cases i <;> norm_num [amp, Fin.sum_univ_three, div_pow, Real.sq_sqrt]
/-- Finite equiprobable ensemble built from the displayed coordinates. -/
private def triple (b : Bool) : PEnsemble (Fin 3) (Fin 3) :=
  ⟨fun i ↦ ⟨fun k ↦ (amp b i k : ℂ), by
    simpa [Complex.sq_norm, Complex.normSq_ofReal, pow_two] using amp_norm b i⟩,
    ProbDistribution.uniform⟩
private lemma triple_dot (b : Bool) (i j : Fin 3) :
    Braket.dot ((triple b).states i) ((triple b).states j) =
      ((∑ k, amp b i k * amp b j k : ℝ) : ℂ) := by
  change (∑ k, star (amp b i k : ℂ) * (amp b j k : ℂ)) = _; push_cast; simp [RCLike.star_def]
private lemma overlaps (b : Bool) (i j : Fin 3) (h : i ≠ j) :
    ‖Braket.dot ((triple b).states i) ((triple b).states j)‖ = if b then 5 / 8 else 1 / 2 := by
  rw [triple_dot, Complex.norm_real, Real.norm_eq_abs]
  cases b <;> fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals norm_num [amp, Fin.sum_univ_three]
  all_goals ring_nf
  all_goals norm_num [Real.sq_sqrt]
/-- Diagonal weights of the two average states. -/
private def weights (b : Bool) : Fin 3 → ℝ :=
  if b then ![1 / 8, 1 / 8, 3 / 4] else ![1 / 2, 1 / 2, 0]
/-- Probability distribution of the explicitly diagonal average. -/
private def law (b : Bool) : ProbDistribution (Fin 3) := ProbDistribution.mk' (weights b)
  (fun i ↦ by cases b <;> fin_cases i <;> norm_num [weights])
  (by cases b <;> norm_num [weights, Fin.sum_univ_three])
private lemma real_entry (b : Bool) (a c : Fin 3) : ∑ i, (1 / 3 : ℝ) * amp b i a * amp b i c=
    if a = c then weights b a else 0 := by
  cases b <;> fin_cases a <;> fin_cases c <;>
    norm_num [weights, amp, Fin.sum_univ_three] <;>
    ring_nf <;> norm_num [Real.sq_sqrt]
private lemma avg_diag (b : Bool) : avg (triple b) = MState.ofClassical (law b) := by
  apply MState.ext_m; rw [mix_of]; ext a c; rw [Matrix.sum_apply]
  have term (i : Fin 3) :
      ((↑((toMEnsemble (triple b)).distr i) : ℝ) • ((toMEnsemble (triple b)).states i).m) a c =
      (((1 / 3 : ℝ) * amp b i a * amp b i c : ℝ) : ℂ) := by
    change ((1 / (Finset.univ.card (α := Fin 3)) : ℝ) •
      ((amp b i a : ℂ) * star (amp b i c : ℂ))) = _
    push_cast; norm_num [Complex.real_smul, RCLike.star_def]; ring
  simp_rw [term]
  rw [← Complex.ofReal_sum, real_entry]
  change _ = (diagonal fun k ↦ ((weights b k : ℝ) : ℂ)) a c
  by_cases e : a = c <;> simp [e]
private lemma entropy_pair : Sᵥₙ (avg (triple false)) = Real.log 2 ∧
    Sᵥₙ (avg (triple true)) = (9 * Real.log 2 - 3 * Real.log 3) / 4 := by
  have ent (b) : Sᵥₙ (avg (triple b)) = ∑ k, Real.negMulLog (weights b k) := by
    rw [avg_diag, Sᵥₙ_ofClassical]; rfl
  have four : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have eight : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  constructor <;> rw [ent, Fin.sum_univ_three] <;>
    norm_num [weights, Real.negMulLog, Real.log_div, four, eight] <;> ring
private lemma cert : Real.log 2 < (9 * Real.log 2 - 3 * Real.log 3) / 4 := by
  have cmp := Real.log_lt_log (show (0 : ℝ) < 3 ^ 3 by norm_num)
    (show (3 : ℝ) ^ 3 < 2 ^ 5 by norm_num)
  rw [Real.log_pow, Real.log_pow] at cmp; norm_num at cmp; linarith

/-- **Three qutrit states can reverse the qubit entropy comparison.** There are two
triples of pure states in a three-dimensional system, each sampled uniformly, whose
pairwise overlap magnitudes all increase from $1/2$ to $5/8$ while the average state's
von Neumann entropy strictly increases. The entropies use natural logarithms.

Source: R. Jozsa and J. Schlienz, *Distinguishability of States and von Neumann Entropy*,
Phys. Rev. A 62 (2000), 012301, [DOI](https://doi.org/10.1103/PhysRevA.62.012301), read in
[quant-ph/9911009v1, (D1), p. 6](https://arxiv.org/pdf/quant-ph/9911009v1#page=6) and
[Example 1, pp. 8–9](https://arxiv.org/pdf/quant-ph/9911009v1#page=8).
The explicit triples and exact logarithmic certificate are proved here. -/
public theorem exists_qutrit_reversal : ∃ e f : PEnsemble (Fin 3) (Fin 3),
    e.distr = ProbDistribution.uniform ∧ f.distr = ProbDistribution.uniform ∧
    (∀ i j, i ≠ j → ‖Braket.dot (e.states i) (e.states j)‖ = 1 / 2 ∧
      ‖Braket.dot (f.states i) (f.states j)‖ = 5 / 8) ∧
    let a := Sᵥₙ (Ensemble.mix (Ensemble.toMEnsemble e))
    let b := Sᵥₙ (Ensemble.mix (Ensemble.toMEnsemble f))
    a = Real.log 2 ∧ b = (9 * Real.log 2 - 3 * Real.log 3) / 4 ∧ a < b := by
  refine ⟨triple false, triple true, rfl, rfl,
    fun i j h ↦ ⟨overlaps false i j h, overlaps true i j h⟩,
    entropy_pair.1, entropy_pair.2, ?_⟩
  change Sᵥₙ (avg (triple false)) < Sᵥₙ (avg (triple true))
  rw [entropy_pair.1, entropy_pair.2]
  exact cert

end PhyslibExt.QuantumInfo.EnsembleOverlapEntropy
