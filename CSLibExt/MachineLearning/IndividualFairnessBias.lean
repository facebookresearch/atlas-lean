/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.IndividualFairness
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# Individual fairness: maximal bias and the earthmover distance

The worst-case statistical-parity bias of individually fair classifiers, in the sense of
Dwork, Hardt, Pitassi, Reingold and Zemel, "Fairness through awareness", and its comparison
with the earthmover distance.

For a task metric `d` on a finite set `V` of individuals and weight vectors `S T : V → ℝ`,
`maximalBias d S T` is the supremum of `μ_S(0) - μ_T(0)` over all binary randomized
classifiers `M : V → Fin 2 → ℝ` that are Lipschitz from `d` to total variation distance
(`IsLipschitzFair d M`). Here `μ_S = S ᵥ* Matrix.of M`, with entries `∑ x, S x * M x o`, is
the weighted outcome mass of `M` under the weights `S` — the outcome distribution on the
population `S` when `S` is a probability distribution — and the outcome `0 : Fin 2` plays the
role of the paper's outcome `0`.

Correspondence with the paper (arXiv:1104.3913v2):

* `maximalBias` is the bias `bias_{D, d}(S, T)` of Definition 3.2 for `D = D_tv`, and
  `maximalBias_mem_Icc` is the remark after Definition 3.2 that it lies in `[0, 1]`.
* `tvDist_vecMul_le_maximalBias` is Lemma 3.1 for `D = D_tv`: every individually fair
  classifier on a finite outcome set satisfies statistical parity (Definition 3.1) between
  `S` and `T` up to `maximalBias d S T`.
* `maximalBias_le_earthmover` is inequality (9) of Theorem 3.3, `earthmover_le_maximalBias`
  is its inequality (10), which needs `d x y ≤ 1`, and `maximalBias_eq_earthmover` combines
  the two.

Inequality (9) is proved here from the fixed-classifier bound
`tvDist_vecMul_le_earthmover` of `CSLibExt.MachineLearning.IndividualFairness` (the coupling
argument of the paper's Remark 3.1);
inequality (10) is a statement about the maximum over all classifiers and has no
fixed-classifier form. The paper assumes that `d` is a metric. Inequality (9) here assumes
only `0 ≤ d`, and inequality (10) assumes `d x x = 0`, symmetry and the triangle inequality
(a pseudometric) together with `d ≤ 1`. The relative `ℓ∞` distance `D_∞` (Lemma 3.1 for
`D = D_∞`, Lemma 3.4 and Corollary 3.5) and the linear programs of Figure 1 and Lemmas 2.1
and 2.2 are not treated here.

## Main definitions

* `maximalBias d S T`: the supremum of the statistical-parity differences of individually
  fair binary classifiers (Definition 3.2).

## Main results

* `maximalBias_mem_Icc`: `maximalBias d S T ∈ [0, 1]` for probability distributions `S`, `T`.
* `tvDist_vecMul_le_maximalBias`: Lemma 3.1 for total variation distance.
* `maximalBias_le_earthmover`: Theorem 3.3, inequality (9).
* `earthmover_le_maximalBias`, `maximalBias_eq_earthmover`: Theorem 3.3, inequality (10),
  and equality for a pseudometric bounded by `1`.

## References

* C. Dwork, M. Hardt, T. Pitassi, O. Reingold and R. Zemel, *Fairness through awareness*,
  Proceedings of the 3rd Innovations in Theoretical Computer Science Conference (ITCS 2012),
  214–226; arXiv:1104.3913v2, Definitions 3.1–3.3, Lemma 3.1 and Theorem 3.3.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace Cslib.MachineLearning.IndividualFairness

@[expose] public section

noncomputable section

open MathlibExt.Probability.FiniteTransport
open MathlibExt.Probability.MarkovMixing (tvDist)

/-- Each statistical-parity value of a fair binary classifier between two probability
distributions is at most `1`. -/
private theorem biasVal_le_one {V : Type*} [Fintype V] (d : V → V → ℝ)
    {S T : V → ℝ} (hS : IsDist S) (hT : IsDist T)
    (M : {M : V → Fin 2 → ℝ // IsLipschitzFair d M}) :
    (S ᵥ* Matrix.of M.1) 0 - (T ᵥ* Matrix.of M.1) 0 ≤ 1 := by
  have hμ := isDist_vecMul hS M.2.1
  have hν := isDist_vecMul hT M.2.1
  have h1 : (S ᵥ* Matrix.of M.1) 0 ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := (S ᵥ* Matrix.of M.1)) (fun i _ => hμ.1 i) (Finset.mem_univ 0)
    rwa [hμ.2] at h
  have h0 : 0 ≤ (T ᵥ* Matrix.of M.1) 0 := hν.1 0
  linarith

/-- The family of statistical-parity values is bounded above. -/
private theorem bddAbove_range_biasVal {V : Type*} [Fintype V] (d : V → V → ℝ)
    {S T : V → ℝ} (hS : IsDist S) (hT : IsDist T) :
    BddAbove (Set.range (fun M : {M : V → Fin 2 → ℝ // IsLipschitzFair d M} =>
      (S ᵥ* Matrix.of M.1) 0 - (T ᵥ* Matrix.of M.1) 0)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨M, rfl⟩
  exact biasVal_le_one d hS hT M

/-- Total variation between binary distributions is the first-entry gap. -/
private theorem tvDist_binary_eq {p q : Fin 2 → ℝ} (hp : IsDist p)
    (hq : IsDist q) : tvDist p q = |p 0 - q 0| := by
  obtain ⟨_, hpsum⟩ := hp
  obtain ⟨_, hqsum⟩ := hq
  unfold tvDist
  rw [Fin.sum_univ_two]
  have h1 : p 1 - q 1 = -(p 0 - q 0) := by
    rw [Fin.sum_univ_two] at hpsum hqsum
    linarith
  rw [h1, abs_neg]
  ring

/-- The constant-`1/2` binary distribution. -/
private theorem constHalf_isDist : IsDist (fun _ : Fin 2 => (1 / 2 : ℝ)) :=
  ⟨fun o => by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩

/-- For a nonnegative task metric, fair binary classifiers exist. -/
private theorem nonempty_fairSubtype {V : Type*} (d : V → V → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) :
    Nonempty {M : V → Fin 2 → ℝ // IsLipschitzFair d M} :=
  ⟨⟨_, isLipschitzFair_const hd _ constHalf_isDist⟩⟩

/-- **Maximal statistical-parity bias.** For a task metric `d : V → V → ℝ` on a finite set of
individuals and weight vectors `S T : V → ℝ`, `maximalBias d S T` is the supremum, over all
binary randomized classifiers `M : V → Fin 2 → ℝ` that are individually fair with respect to
`d` (`IsLipschitzFair d M`: every row a probability distribution on `Fin 2` and
`tvDist (M x) (M y) ≤ d x y`), of the difference `(S ᵥ* Matrix.of M) 0 - (T ᵥ* Matrix.of M) 0`
between the weighted outcome-`0` masses under `S` and `T` — probabilities of outcome `0` when
`S` and `T` are probability distributions — that is of
`∑ x, S x * M x 0 - ∑ x, T x * M x 0`. This is the bias `bias_{D_tv, d}(S, T)` of Dwork et al.
(2012), Definition 3.2. For a nonnegative `d` the family is nonempty (it contains the
constant classifiers), and for probability distributions `S` and `T` it is bounded above by
`1` and the supremum is the quantity the paper writes as a maximum (attainment is not proved
here); boundedness for general weights is not proved here. When some `d x y < 0` no classifier
is individually fair
and the value is the junk value `sSup ∅ = 0`. -/
def maximalBias {V : Type*} [Fintype V] (d : V → V → ℝ) (S T : V → ℝ) : ℝ :=
  ⨆ M : {M : V → Fin 2 → ℝ // IsLipschitzFair d M},
    (S ᵥ* Matrix.of M.1) 0 - (T ᵥ* Matrix.of M.1) 0

/-- **The maximal bias lies in `[0, 1]`.** For any task metric `d` and probability
distributions `S` and `T` on a finite set of individuals (nonnegative entries summing to `1`),
`0 ≤ maximalBias d S T ≤ 1` (Dwork et al. (2012), the remark after Definition 3.2). No
hypothesis on `d` is needed: if some binary classifier is individually fair, then `0 ≤ d` and
the constant classifiers give the value `0`, and otherwise the value is the junk value `0`. -/
theorem maximalBias_mem_Icc {V : Type*} [Fintype V] (d : V → V → ℝ) {S T : V → ℝ}
    (hS : IsDist S) (hT : IsDist T) :
    maximalBias d S T ∈ Set.Icc 0 1 := by
  by_cases hne : Nonempty {M : V → Fin 2 → ℝ // IsLipschitzFair d M}
  · obtain ⟨M₀, hM₀⟩ := hne
    have hd : ∀ x y, 0 ≤ d x y :=
      fun x y => (tvDist_nonneg _ _).trans (hM₀.2 x y)
    have hMc : IsLipschitzFair d (fun _ : V => fun _ : Fin 2 => (1 / 2 : ℝ)) :=
      isLipschitzFair_const hd _ constHalf_isDist
    have hval : (S ᵥ* Matrix.of (fun _ : V => fun _ : Fin 2 => (1 / 2 : ℝ))) 0 -
        (T ᵥ* Matrix.of (fun _ : V => fun _ : Fin 2 => (1 / 2 : ℝ))) 0 = 0 := by
      simp only [Matrix.vecMul_apply_eq_sum]
      change (∑ x, S x * (1 / 2 : ℝ)) - (∑ x, T x * (1 / 2 : ℝ)) = 0
      rw [← Finset.sum_mul, ← Finset.sum_mul, hS.2, hT.2]
      norm_num
    have hbdd := bddAbove_range_biasVal d hS hT
    have hle : (S ᵥ* Matrix.of (fun _ : V => fun _ : Fin 2 => (1 / 2 : ℝ))) 0 -
        (T ᵥ* Matrix.of (fun _ : V => fun _ : Fin 2 => (1 / 2 : ℝ))) 0 ≤
        maximalBias d S T :=
      le_ciSup hbdd ⟨_, hMc⟩
    rw [hval] at hle
    refine Set.mem_Icc.mpr ⟨hle, ?_⟩
    exact @ciSup_le _ _ _ ⟨⟨M₀, hM₀⟩⟩ _ _ (fun M => biasVal_le_one d hS hT M)
  · have hempty : IsEmpty {M : V → Fin 2 → ℝ // IsLipschitzFair d M} :=
      not_nonempty_iff.mp hne
    have hzero : maximalBias d S T = 0 := by
      unfold maximalBias
      have hrange : Set.range
          (fun M : {M : V → Fin 2 → ℝ // IsLipschitzFair d M} =>
            (S ᵥ* Matrix.of M.1) 0 - (T ᵥ* Matrix.of M.1) 0) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ ⟨M, _⟩ => IsEmpty.elim hempty M)
      change sSup (Set.range
          (fun M : {M : V → Fin 2 → ℝ // IsLipschitzFair d M} =>
            (S ᵥ* Matrix.of M.1) 0 - (T ᵥ* Matrix.of M.1) 0)) = 0
      rw [hrange]
      exact Real.sSup_empty
    rw [hzero]
    exact Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩

/-- **Statistical parity up to the maximal bias.** Let `M` be a classifier on a finite outcome
set that is individually fair with respect to a task metric `d` (every row a probability
distribution and `tvDist (M x) (M y) ≤ d x y`), and let `S` and `T` be probability
distributions on a finite set of individuals (nonnegative entries summing to `1`). Then the
total variation distance between the outcome distributions `S ᵥ* Matrix.of M` and
`T ᵥ* Matrix.of M`, with entries `∑ x, S x * M x o` and `∑ x, T x * M x o`, is at most
`maximalBias d S T`: `M` satisfies statistical parity between `S` and `T` up to the maximal
bias, although the maximal bias only ranges over classifiers with two outcomes (Dwork et al.
(2012), Lemma 3.1 for `D = D_tv`). -/
theorem tvDist_vecMul_le_maximalBias {V O : Type*} [Fintype V] [Fintype O]
    {d : V → V → ℝ} {M : V → O → ℝ} {S T : V → ℝ} (hM : IsLipschitzFair d M)
    (hS : IsDist S) (hT : IsDist T) :
    tvDist (S ᵥ* Matrix.of M) (T ᵥ* Matrix.of M) ≤ maximalBias d S T := by
  classical
  have hμ : IsDist (S ᵥ* Matrix.of M) := isDist_vecMul hS hM.1
  have hν : IsDist (T ᵥ* Matrix.of M) := isDist_vecMul hT hM.1
  have hsum : ∑ o, (S ᵥ* Matrix.of M) o = ∑ o, (T ᵥ* Matrix.of M) o := by
    rw [hμ.2, hν.2]
  have hkey : ∀ p q : O → ℝ, ∑ o, p o = ∑ o, q o →
      ∑ o ∈ Finset.univ.filter (fun o => q o < p o), (p o - q o)
        = tvDist p q := by
    intro p q hsum
    have hsum0 : ∑ o, (p o - q o) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    have e1 : (∑ o ∈ Finset.univ.filter (fun o => q o < p o), |p o - q o|)
        = ∑ o ∈ Finset.univ.filter (fun o => q o < p o), (p o - q o) := by
      refine Finset.sum_congr rfl fun o ho => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
      exact abs_of_pos (sub_pos.mpr ho)
    have e2 : (∑ o ∈ Finset.univ.filter (fun o => ¬ q o < p o), |p o - q o|)
        = -(∑ o ∈ Finset.univ.filter (fun o => ¬ q o < p o), (p o - q o)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun o ho => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
      exact abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt ho))
    have hsplit : (∑ o ∈ Finset.univ.filter (fun o => q o < p o), |p o - q o|)
        + (∑ o ∈ Finset.univ.filter (fun o => ¬ q o < p o), |p o - q o|)
        = ∑ o, |p o - q o| :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hsplit0 : (∑ o ∈ Finset.univ.filter (fun o => q o < p o), (p o - q o))
        + (∑ o ∈ Finset.univ.filter (fun o => ¬ q o < p o), (p o - q o))
        = ∑ o, (p o - q o) :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [hsum0] at hsplit0
    rw [e1, e2] at hsplit
    unfold tvDist
    linarith [hsplit, hsplit0]
  have hbinary : ∀ E : Finset O, ∃ M' : V → Fin 2 → ℝ, IsLipschitzFair d M' ∧
      (S ᵥ* Matrix.of M') 0 - (T ᵥ* Matrix.of M') 0
        = (∑ o ∈ E, (S ᵥ* Matrix.of M) o)
          - (∑ o ∈ E, (T ᵥ* Matrix.of M) o) := by
    intro E
    refine ⟨fun x => ![∑ o ∈ E, M x o, ∑ o ∈ Eᶜ, M x o], ?_, ?_⟩
    · have hrows : ∀ x, IsDist
          ((fun x : V => ![∑ o ∈ E, M x o, ∑ o ∈ Eᶜ, M x o]) x) := by
        intro x
        refine ⟨?_, ?_⟩
        · rw [Fin.forall_fin_two]
          constructor
          · simp only [Matrix.cons_val_zero]
            exact Finset.sum_nonneg (fun o _ => (hM.1 x).1 o)
          · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            exact Finset.sum_nonneg (fun o _ => (hM.1 x).1 o)
        · rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          have hrow := (hM.1 x).2
          have hcompl := Finset.sum_compl_add_sum E (fun o => M x o)
          rw [add_comm, hcompl]
          exact hrow
      refine ⟨hrows, fun x y => ?_⟩
      rw [tvDist_binary_eq (hrows x) (hrows y)]
      have hsumxy : ∑ i, M x i = ∑ i, M y i := by
        rw [(hM.1 x).2, (hM.1 y).2]
      have h := abs_event_sub_le_tvDist (M x) (M y) hsumxy E
      have hred : ((fun x : V => ![∑ o ∈ E, M x o, ∑ o ∈ Eᶜ, M x o]) x 0
          - (fun x : V => ![∑ o ∈ E, M x o, ∑ o ∈ Eᶜ, M x o]) y 0)
          = (∑ o ∈ E, M x o) - (∑ o ∈ E, M y o) := by
        simp only [Matrix.cons_val_zero]
      rw [hred]
      exact h.trans (hM.2 x y)
    · simp only [Matrix.vecMul_apply_eq_sum]
      change (∑ x, S x * (∑ o ∈ E, M x o)) - (∑ x, T x * (∑ o ∈ E, M x o))
        = (∑ o ∈ E, (S ᵥ* Matrix.of M) o)
          - (∑ o ∈ E, (T ᵥ* Matrix.of M) o)
      have eS : (∑ x, S x * (∑ o ∈ E, M x o))
          = ∑ o ∈ E, (S ᵥ* Matrix.of M) o := by
        simp only [Finset.mul_sum]
        have hswap : (∑ x, ∑ o ∈ E, S x * M x o)
            = ∑ o ∈ E, ∑ x, S x * M x o := Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun o _ => ?_
        exact (Matrix.vecMul_apply_eq_sum S (Matrix.of M) o).symm
      have eT : (∑ x, T x * (∑ o ∈ E, M x o))
          = ∑ o ∈ E, (T ᵥ* Matrix.of M) o := by
        simp only [Finset.mul_sum]
        have hswap : (∑ x, ∑ o ∈ E, T x * M x o)
            = ∑ o ∈ E, ∑ x, T x * M x o := Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun o _ => ?_
        exact (Matrix.vecMul_apply_eq_sum T (Matrix.of M) o).symm
      rw [eS, eT]
  obtain ⟨M', hM'fair, hval⟩ := hbinary
    (Finset.univ.filter (fun o => (T ᵥ* Matrix.of M) o < (S ᵥ* Matrix.of M) o))
  have hEval : (∑ o ∈ Finset.univ.filter
        (fun o => (T ᵥ* Matrix.of M) o < (S ᵥ* Matrix.of M) o),
          (S ᵥ* Matrix.of M) o)
      - (∑ o ∈ Finset.univ.filter
        (fun o => (T ᵥ* Matrix.of M) o < (S ᵥ* Matrix.of M) o),
          (T ᵥ* Matrix.of M) o)
      = tvDist (S ᵥ* Matrix.of M) (T ᵥ* Matrix.of M) := by
    have h := hkey _ _ hsum
    rwa [Finset.sum_sub_distrib] at h
  have hle : (S ᵥ* Matrix.of M') 0 - (T ᵥ* Matrix.of M') 0
      ≤ maximalBias d S T :=
    le_ciSup (bddAbove_range_biasVal d hS hT) ⟨M', hM'fair⟩
  rw [hval, hEval] at hle
  exact hle

/-- **The maximal bias is at most the earthmover distance.** For a task metric `d` with
`0 ≤ d x y` for all `x, y` and probability distributions `S` and `T` on a finite set of
individuals (nonnegative entries summing to `1`), the maximal statistical-parity bias of
classifiers that are individually fair with respect to `d` is at most the `d`-earthmover
distance between `S` and `T`: `maximalBias d S T ≤ earthmover d S T` (Dwork et al. (2012),
Theorem 3.3, inequality (9), stated there for a metric `d`). -/
theorem maximalBias_le_earthmover {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) {S T : V → ℝ} (hS : IsDist S) (hT : IsDist T) :
    maximalBias d S T ≤ earthmover d ⟨S, hS⟩ ⟨T, hT⟩ := by
  have hne := nonempty_fairSubtype d hd
  refine @ciSup_le _ _ _ hne _ _ ?_
  intro M
  have hμ := isDist_vecMul hS M.2.1
  have hν := isDist_vecMul hT M.2.1
  have hsum : ∑ o, (S ᵥ* Matrix.of M.1) o = ∑ o, (T ᵥ* Matrix.of M.1) o := by
    rw [hμ.2, hν.2]
  have hpt := abs_event_sub_le_tvDist _ _ hsum ({0} : Finset (Fin 2))
  rw [Finset.sum_singleton, Finset.sum_singleton] at hpt
  calc (S ᵥ* Matrix.of M.1) 0 - (T ᵥ* Matrix.of M.1) 0
      ≤ |(S ᵥ* Matrix.of M.1) 0 - (T ᵥ* Matrix.of M.1) 0| := le_abs_self _
    _ ≤ tvDist (S ᵥ* Matrix.of M.1) (T ᵥ* Matrix.of M.1) := hpt
    _ ≤ earthmover d ⟨S, hS⟩ ⟨T, hT⟩ := tvDist_vecMul_le_earthmover M.2 hS hT

/-- Strong LP duality over finite index types. -/
private theorem strong_duality_fintype {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → ι → ℝ) (b : κ → ℝ) (c : ι → ℝ)
    (hfeas : ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ j, (∑ i, A j i * x i) ≤ b j)
    (hbdd : ∃ M : ℝ, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      (∀ j, (∑ i, A j i * x i) ≤ b j) → (∑ i, c i * x i) ≤ M) :
    ∃ x : ι → ℝ, ∃ y : κ → ℝ,
      (∀ i, 0 ≤ x i) ∧ (∀ j, (∑ i, A j i * x i) ≤ b j) ∧
      (∀ j, 0 ≤ y j) ∧ (∀ i, c i ≤ (∑ j, A j i * y j)) ∧
      (∑ i, c i * x i) = (∑ j, b j * y j) := by
  classical
  set eι := Fintype.equivFin ι with heι
  set eκ := Fintype.equivFin κ with heκ
  set AF : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card ι)) ℝ :=
    fun j i => A (eκ.symm j) (eι.symm i) with hAF
  set bF : Fin (Fintype.card κ) → ℝ := fun j => b (eκ.symm j) with hbF
  set cF : Fin (Fintype.card ι) → ℝ := fun i => c (eι.symm i) with hcF
  have hAF' : ∀ j i, AF j i = A (eκ.symm j) (eι.symm i) := fun j i => rfl
  have hbF' : ∀ j, bF j = b (eκ.symm j) := fun j => rfl
  have hcF' : ∀ i, cF i = c (eι.symm i) := fun i => rfl
  have hmulF : ∀ (x : ι → ℝ) (j : Fin (Fintype.card κ)),
      (AF *ᵥ (fun i => x (eι.symm i))) j = ∑ i, A (eκ.symm j) i * x i := by
    intro x j
    simp only [Matrix.mulVec, dotProduct, hAF']
    exact Equiv.sum_comp eι.symm (fun i => A (eκ.symm j) i * x i)
  have hdotF : ∀ (x : ι → ℝ), cF ⬝ᵥ (fun i => x (eι.symm i)) = ∑ i, c i * x i := by
    intro x
    simp only [dotProduct, hcF']
    exact Equiv.sum_comp eι.symm (fun i => c i * x i)
  have hfeasF : ∃ x : Fin (Fintype.card ι) → ℝ,
      (∀ i, 0 ≤ x i) ∧ ∀ j, (AF *ᵥ x) j ≤ bF j := by
    obtain ⟨x, hx, hAx⟩ := hfeas
    refine ⟨fun i => x (eι.symm i), fun i => hx _, fun j => ?_⟩
    rw [hmulF, hbF']
    exact hAx _
  have hbddF : ∃ M : ℝ, ∀ x : Fin (Fintype.card ι) → ℝ,
      (∀ i, 0 ≤ x i) → (∀ j, (AF *ᵥ x) j ≤ bF j) → cF ⬝ᵥ x ≤ M := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, fun xF hxF hAxF => ?_⟩
    have h1 : ∀ j : κ, (∑ i, A j i * (fun i => xF (eι i)) i) ≤ b j := by
      intro j
      have hj := hAxF (eκ j)
      simp only [Matrix.mulVec, dotProduct, hAF', hbF'] at hj
      have e1 : (∑ i : Fin (Fintype.card ι), A (eκ.symm (eκ j)) (eι.symm i) * xF i)
          = ∑ i, A j i * xF (eι i) := by
        have h := Equiv.sum_comp eι (fun i : Fin (Fintype.card ι) =>
          A (eκ.symm (eκ j)) (eι.symm i) * xF i)
        rw [← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eκ.symm_apply_apply, eι.symm_apply_apply]
      rw [e1] at hj
      simpa using hj
    have h2 := hM (fun i => xF (eι i)) (fun i => hxF _) h1
    have e2 : cF ⬝ᵥ xF = ∑ i, c i * xF (eι i) := by
      simp only [dotProduct, hcF']
      have h := Equiv.sum_comp eι (fun i : Fin (Fintype.card ι) =>
        c (eι.symm i) * xF i)
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eι.symm_apply_apply]
    rw [e2]
    exact h2
  obtain ⟨xF, yF, hxF, hAxF, hyF, hAyF, heq⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality
      AF bF cF hfeasF hbddF
  refine ⟨fun i => xF (eι i), fun j => yF (eκ j), fun i => hxF _,
    fun j => ?_, fun j => hyF _, fun i => ?_, ?_⟩
  · have hj := hAxF (eκ j)
    simp only [Matrix.mulVec, dotProduct, hAF', hbF'] at hj
    have e1 : (∑ i : Fin (Fintype.card ι), A (eκ.symm (eκ j)) (eι.symm i) * xF i)
        = ∑ i, A j i * xF (eι i) := by
      have h := Equiv.sum_comp eι (fun i : Fin (Fintype.card ι) =>
        A (eκ.symm (eκ j)) (eι.symm i) * xF i)
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eκ.symm_apply_apply, eι.symm_apply_apply]
    rw [e1] at hj
    simpa using hj
  · have hi := hAyF (eι i)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hAF', hcF'] at hi
    have e1 : (∑ j : Fin (Fintype.card κ), A (eκ.symm j) (eι.symm (eι i)) * yF j)
        = ∑ j, A j i * yF (eκ j) := by
      have h := Equiv.sum_comp eκ (fun j : Fin (Fintype.card κ) =>
        A (eκ.symm j) (eι.symm (eι i)) * yF j)
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eκ.symm_apply_apply, eι.symm_apply_apply]
    rw [e1] at hi
    simpa using hi
  · have eL : cF ⬝ᵥ xF = ∑ i, c i * xF (eι i) := by
      simp only [dotProduct, hcF']
      have h := Equiv.sum_comp eι (fun i : Fin (Fintype.card ι) =>
        c (eι.symm i) * xF i)
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eι.symm_apply_apply]
    have eR : bF ⬝ᵥ yF = ∑ j, b j * yF (eκ j) := by
      simp only [dotProduct, hbF']
      have h := Equiv.sum_comp eκ (fun j : Fin (Fintype.card κ) =>
        b (eκ.symm j) * yF j)
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eκ.symm_apply_apply]
    rw [eL, eR] at heq
    exact heq

/-- Dual row selections. -/
private theorem dual_row_one {V : Type*} [Fintype V] [DecidableEq V]
    (y : V → ℝ) (x : V) :
    (∑ v, (if x = v then (1 : ℝ) else 0) * y v) = y x := by
  have h : ∀ v : V, (if x = v then (1 : ℝ) else 0) * y v
      = (if x = v then y v else 0) := by
    intro v
    by_cases hv : x = v <;> simp [hv]
  simp_rw [h]
  exact Fintype.sum_ite_eq x y

/-- Dual negated row selections. -/
private theorem dual_row_neg {V : Type*} [Fintype V] [DecidableEq V]
    (y : V → ℝ) (x : V) :
    (∑ v, (if x = v then (-1 : ℝ) else 0) * y v) = -(y x) := by
  have h : ∀ v : V, (if x = v then (-1 : ℝ) else 0) * y v
      = (if x = v then -(y v) else 0) := by
    intro v
    by_cases hv : x = v <;> simp [hv]
  simp_rw [h]
  exact Fintype.sum_ite_eq x (fun v => -(y v))

/-- A pseudometric is nonnegative. -/
private theorem pseudo_nonneg {V : Type*} {d : V → V → ℝ}
    (hd₀ : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) :
    ∀ x y, 0 ≤ d x y := by
  intro x y
  have h := htri x y x
  rw [hd₀ x, hsymm y x] at h
  linarith

/-- A distribution forces the index to be nonempty. -/
private theorem nonempty_of_isDist {V : Type*} [Fintype V] {S : V → ℝ}
    (hS : IsDist S) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨_, hsum⟩ := hS
  have hempty : Finset.univ (α := V) = ∅ := Finset.univ_eq_empty_iff.mpr h
  rw [hempty] at hsum
  simp at hsum

/-- A `[0,1]` Lipschitz score yields a fair classifier with the same gap. -/
private theorem gap_le_maximalBias_of_lipschitz01 {V : Type*} [Fintype V]
    (d : V → V → ℝ) {S T : V → ℝ} (hS : IsDist S) (hT : IsDist T)
    (f : V → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hlip : ∀ x y, |f x - f y| ≤ d x y) :
    (∑ x, S x * f x) - (∑ x, T x * f x) ≤ maximalBias d S T := by
  classical
  set M : V → Fin 2 → ℝ := fun x => ![f x, 1 - f x] with hM
  have hrows : ∀ x, IsDist (M x) := by
    intro x
    refine ⟨?_, ?_⟩
    · rw [Fin.forall_fin_two]
      constructor
      · change 0 ≤ ![f x, 1 - f x] 0
        rw [Matrix.cons_val_zero]
        exact hf0 x
      · change 0 ≤ ![f x, 1 - f x] 1
        rw [Matrix.cons_val_one, Matrix.cons_val_zero]
        have h := hf1 x
        linarith
    · change ∑ o, ![f x, 1 - f x] o = 1
      rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      ring
  have hfair : IsLipschitzFair d M := by
    refine ⟨hrows, fun x y => ?_⟩
    rw [tvDist_binary_eq (hrows x) (hrows y)]
    have hred : M x 0 - M y 0 = f x - f y := by
      simp only [hM, Matrix.cons_val_zero]
    rw [hred]
    exact hlip x y
  have hval : (S ᵥ* Matrix.of M) 0 - (T ᵥ* Matrix.of M) 0
      = (∑ x, S x * f x) - (∑ x, T x * f x) := by
    simp only [Matrix.vecMul_apply_eq_sum]
    change (∑ x, S x * M x 0) - (∑ x, T x * M x 0)
      = (∑ x, S x * f x) - (∑ x, T x * f x)
    have eS : (∑ x, S x * M x 0) = ∑ x, S x * f x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hM, Matrix.cons_val_zero]
    have eT : (∑ x, T x * M x 0) = ∑ x, T x * f x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hM, Matrix.cons_val_zero]
    rw [eS, eT]
  have hle : (S ᵥ* Matrix.of M) 0 - (T ᵥ* Matrix.of M) 0 ≤ maximalBias d S T :=
    le_ciSup (bddAbove_range_biasVal d hS hT) ⟨M, hfair⟩
  rw [hval] at hle
  exact hle

/-- The `c`-transform of a dual potential is `1`-Lipschitz. -/
private theorem exists_lipschitz_ctrans {V : Type*} [Finite V]
    {d : V → V → ℝ} {β : V → ℝ}
    (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hV : Nonempty V) :
    ∃ f : V → ℝ, (∀ x y, f x ≤ d x y - β y) ∧
      (∀ x, ∃ y, f x = d x y - β y) ∧
      (∀ x z, |f x - f z| ≤ d x z) := by
  classical
  have := Fintype.ofFinite V
  have huniv : Finset.univ (α := V).Nonempty :=
    Finset.univ_nonempty_iff.mpr hV
  set f : V → ℝ := fun x =>
    (Finset.univ.image (fun y => d x y - β y)).min'
      (Finset.image_nonempty.mpr huniv) with hf
  have hle : ∀ x y, f x ≤ d x y - β y := by
    intro x y
    have hmem : d x y - β y ∈ Finset.univ.image (fun y => d x y - β y) :=
      Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
    exact Finset.min'_le _ _ hmem
  have hmem : ∀ x, ∃ y, f x = d x y - β y := by
    intro x
    have hne : (Finset.univ.image (fun y => d x y - β y)).Nonempty :=
      Finset.image_nonempty.mpr huniv
    have h := Finset.min'_mem _ hne
    simp only [hf] at h ⊢
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    exact ⟨y, hy.symm⟩
  refine ⟨f, hle, hmem, fun x z => ?_⟩
  obtain ⟨yx, hyx⟩ := hmem x
  obtain ⟨yz, hyz⟩ := hmem z
  rw [abs_le]
  constructor
  · have h2 : f z ≤ d z yx - β yx := hle z yx
    rw [hyx] at ⊢
    have htri2 := htri z x yx
    have hs := hsymm z x
    linarith
  · have h1 : f x ≤ d x yz - β yz := hle x yz
    rw [hyz] at ⊢
    have htri1 := htri x z yz
    linarith

/-- A Lipschitz score shifts into `[0,1]` when `d ≤ 1`, preserving the gap. -/
private theorem exists_shift01 {V : Type*} [Fintype V]
    {d : V → V → ℝ} {S T : V → ℝ} (hS : IsDist S) (hT : IsDist T)
    (hle : ∀ x y, d x y ≤ 1) (f : V → ℝ)
    (hlip : ∀ x y, |f x - f y| ≤ d x y) (hV : Nonempty V) :
    ∃ g : V → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
      (∀ x y, |g x - g y| ≤ d x y) ∧
      ((∑ x, S x * g x) - (∑ x, T x * g x)
        = (∑ x, S x * f x) - (∑ x, T x * f x)) := by
  classical
  have huniv : Finset.univ (α := V).Nonempty :=
    Finset.univ_nonempty_iff.mpr hV
  have hne : (Finset.univ.image f).Nonempty :=
    Finset.image_nonempty.mpr huniv
  set m : ℝ := (Finset.univ.image f).min' hne with hm
  have hle_m : ∀ x, m ≤ f x := by
    intro x
    have hmem : f x ∈ Finset.univ.image f :=
      Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    exact Finset.min'_le _ _ hmem
  obtain ⟨x₀, -, hx₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  have hm_eq : m = f x₀ := by
    simp only [hm] at hx₀ ⊢
    exact hx₀.symm
  refine ⟨fun x => f x - m, fun x => sub_nonneg.mpr (hle_m x), fun x => ?_,
    fun x y => ?_, ?_⟩
  · rw [hm_eq]
    calc f x - f x₀ ≤ |f x - f x₀| := le_abs_self _
      _ ≤ d x x₀ := hlip x x₀
      _ ≤ 1 := hle x x₀
  · have e : (f x - m) - (f y - m) = f x - f y := by ring
    rw [e]
    exact hlip x y
  · have eS : (∑ x, S x * (f x - m)) = (∑ x, S x * f x) - m := by
      have h1 : (∑ x, S x * (f x - m)) = (∑ x, S x * f x) - (∑ x, S x * m) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [h1, ← Finset.sum_mul, hS.2, one_mul]
    have eT : (∑ x, T x * (f x - m)) = (∑ x, T x * f x) - m := by
      have h1 : (∑ x, T x * (f x - m)) = (∑ x, T x * f x) - (∑ x, T x * m) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [h1, ← Finset.sum_mul, hT.2, one_mul]
    rw [eS, eT]
    ring

/-- Row sums for product-indexed plans. -/
private theorem row_sum_one' {V : Type*} [Fintype V] [DecidableEq V]
    (x : V × V → ℝ) (v : V) :
    (∑ p : V × V, (if p.1 = v then (1 : ℝ) else 0) * x p)
      = ∑ e, x (v, e) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : V, (∑ e, (if a = v then (1 : ℝ) else 0) * x (a, e))
      = (if a = v then ∑ e, x (a, e) else 0) := by
    intro a
    by_cases h : a = v
    · simp [h]
    · simp [h]
  simp_rw [hinner]
  exact Fintype.sum_ite_eq' v (fun a => ∑ e, x (a, e))

/-- Negated row sums for product-indexed plans. -/
private theorem row_sum_neg' {V : Type*} [Fintype V] [DecidableEq V]
    (x : V × V → ℝ) (v : V) :
    (∑ p : V × V, (if p.1 = v then (-1 : ℝ) else 0) * x p)
      = -(∑ e, x (v, e)) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : V, (∑ e, (if a = v then (-1 : ℝ) else 0) * x (a, e))
      = (if a = v then -(∑ e, x (a, e)) else 0) := by
    intro a
    by_cases h : a = v
    · simp [h, Finset.sum_neg_distrib]
    · simp [h]
  simp_rw [hinner]
  exact Fintype.sum_ite_eq' v (fun a => -(∑ e, x (a, e)))

/-- Column sums for product-indexed plans. -/
private theorem col_sum_one' {V : Type*} [Fintype V] [DecidableEq V]
    (x : V × V → ℝ) (v : V) :
    (∑ p : V × V, (if p.2 = v then (1 : ℝ) else 0) * x p)
      = ∑ a, x (a, v) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ e : V, (if e = v then (1 : ℝ) else 0) * x (a, e)
      = (if e = v then x (a, e) else 0) := by
    intro e
    by_cases he : e = v <;> simp [he]
  simp_rw [h]
  exact Fintype.sum_ite_eq' v (fun e => x (a, e))

/-- Negated column sums for product-indexed plans. -/
private theorem col_sum_neg' {V : Type*} [Fintype V] [DecidableEq V]
    (x : V × V → ℝ) (v : V) :
    (∑ p : V × V, (if p.2 = v then (-1 : ℝ) else 0) * x p)
      = -(∑ a, x (a, v)) := by
  rw [Fintype.sum_prod_type]
  have h : ∀ a : V, (∑ e, (if e = v then (-1 : ℝ) else 0) * x (a, e))
      = -(x (a, v)) := by
    intro a
    have hpt : ∀ e : V, (if e = v then (-1 : ℝ) else 0) * x (a, e)
        = (if e = v then -(x (a, e)) else 0) := by
      intro e
      by_cases he : e = v <;> simp [he]
    simp_rw [hpt]
    exact Fintype.sum_ite_eq' v (fun e => -(x (a, e)))
  simp_rw [h]
  rw [Finset.sum_neg_distrib]

/-- **The earthmover distance is at most the maximal bias for pseudometrics bounded by
`1`.** Let
`d` be a pseudometric on a finite set of individuals (`d x x = 0`, `d x y = d y x` and
`d x z ≤ d x y + d y z` for all `x, y, z`) with `d x y ≤ 1` for all `x, y`, and let `S` and
`T` be probability distributions on it (nonnegative entries summing to `1`). Then the
`d`-earthmover distance between `S` and `T` is at most the maximal statistical-parity bias of
classifiers that are individually fair with respect to `d`:
`earthmover d S T ≤ maximalBias d S T` (Dwork et al. (2012), Theorem 3.3, inequality (10),
stated there for a metric `d`). -/
theorem earthmover_le_maximalBias {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hd₀ : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hle : ∀ x y, d x y ≤ 1) {S T : V → ℝ}
    (hS : IsDist S) (hT : IsDist T) :
    earthmover d ⟨S, hS⟩ ⟨T, hT⟩ ≤ maximalBias d S T := by
  classical
  have hd : ∀ x y, 0 ≤ d x y := pseudo_nonneg hd₀ hsymm htri
  have hV : Nonempty V := nonempty_of_isDist hS
  -- LP encoding of the earthmover problem.
  set A : ((V ⊕ V) ⊕ (V ⊕ V)) → (V × V) → ℝ := fun k p =>
    match k with
    | Sum.inl (Sum.inl v) => if p.1 = v then (1 : ℝ) else 0
    | Sum.inl (Sum.inr v) => if p.1 = v then (-1 : ℝ) else 0
    | Sum.inr (Sum.inl v) => if p.2 = v then (1 : ℝ) else 0
    | Sum.inr (Sum.inr v) => if p.2 = v then (-1 : ℝ) else 0
    with hA
  set b : ((V ⊕ V) ⊕ (V ⊕ V)) → ℝ := fun k =>
    match k with
    | Sum.inl (Sum.inl v) => S v
    | Sum.inl (Sum.inr v) => -(S v)
    | Sum.inr (Sum.inl v) => T v
    | Sum.inr (Sum.inr v) => -(T v)
    with hb
  set c : (V × V) → ℝ := fun p => -(d p.1 p.2) with hc
  have hA1 : ∀ (v : V) (p : V × V),
      A (Sum.inl (Sum.inl v)) p = (if p.1 = v then (1 : ℝ) else 0) :=
    fun v p => rfl
  have hA2 : ∀ (v : V) (p : V × V),
      A (Sum.inl (Sum.inr v)) p = (if p.1 = v then (-1 : ℝ) else 0) :=
    fun v p => rfl
  have hA3 : ∀ (v : V) (p : V × V),
      A (Sum.inr (Sum.inl v)) p = (if p.2 = v then (1 : ℝ) else 0) :=
    fun v p => rfl
  have hA4 : ∀ (v : V) (p : V × V),
      A (Sum.inr (Sum.inr v)) p = (if p.2 = v then (-1 : ℝ) else 0) :=
    fun v p => rfl
  have hb1 : ∀ v : V, b (Sum.inl (Sum.inl v)) = S v := fun v => rfl
  have hb2 : ∀ v : V, b (Sum.inl (Sum.inr v)) = -(S v) := fun v => rfl
  have hb3 : ∀ v : V, b (Sum.inr (Sum.inl v)) = T v := fun v => rfl
  have hb4 : ∀ v : V, b (Sum.inr (Sum.inr v)) = -(T v) := fun v => rfl
  have hc' : ∀ p : V × V, c p = -(d p.1 p.2) := fun p => rfl
  have hcoup0 : IsCoupling S T (fun x y => S x * T y) :=
    isCoupling_mul hS hT
  have hfeas : ∃ x : (V × V) → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, (∑ i, A j i * x i) ≤ b j := by
    refine ⟨fun p => S p.1 * T p.2, fun p => ?_, fun j => ?_⟩
    · exact mul_nonneg (hS.1 _) (hT.1 _)
    · match j with
      | Sum.inl (Sum.inl v) =>
        simp only [hA1, hb1, row_sum_one']
        exact le_of_eq (hcoup0.2.1 v)
      | Sum.inl (Sum.inr v) =>
        simp only [hA2, hb2, row_sum_neg']
        exact le_of_eq (congrArg Neg.neg (hcoup0.2.1 v))
      | Sum.inr (Sum.inl v) =>
        simp only [hA3, hb3, col_sum_one']
        exact le_of_eq (hcoup0.2.2 v)
      | Sum.inr (Sum.inr v) =>
        simp only [hA4, hb4, col_sum_neg']
        exact le_of_eq (congrArg Neg.neg (hcoup0.2.2 v))
  have hbdd : ∃ M : ℝ, ∀ x : (V × V) → ℝ, (∀ i, 0 ≤ x i) →
      (∀ j, (∑ i, A j i * x i) ≤ b j) → (∑ i, c i * x i) ≤ M := by
    refine ⟨0, fun x hx _ => ?_⟩
    have e : (∑ i : V × V, c i * x i)
        = -(∑ i : V × V, d i.1 i.2 * x i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc']
      ring
    rw [e]
    apply neg_nonpos.mpr
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hd _ _) (hx i))
  obtain ⟨x, y, hx, hAx, hy, hAy, heq⟩ :=
    strong_duality_fintype A b c hfeas hbdd
  -- The primal optimum is a coupling.
  set π : V → V → ℝ := fun a e => x (a, e) with hπ
  have hπ_nn : ∀ a e, 0 ≤ π a e := fun a e => hx _
  have hπ_row : ∀ v, (∑ e, π v e) = S v := by
    intro v
    have h1 := hAx (Sum.inl (Sum.inl v))
    have h2 := hAx (Sum.inl (Sum.inr v))
    simp only [hA1, hb1, row_sum_one'] at h1
    simp only [hA2, hb2, row_sum_neg'] at h2
    have h3 : (∑ e, π v e) = ∑ e, x (v, e) := rfl
    rw [h3] at h1 ⊢
    linarith
  have hπ_col : ∀ v, (∑ a, π a v) = T v := by
    intro v
    have h1 := hAx (Sum.inr (Sum.inl v))
    have h2 := hAx (Sum.inr (Sum.inr v))
    simp only [hA3, hb3, col_sum_one'] at h1
    simp only [hA4, hb4, col_sum_neg'] at h2
    have h3 : (∑ a, π a v) = ∑ a, x (a, v) := rfl
    rw [h3] at h1 ⊢
    linarith
  have hπcoup : IsCoupling S T π := ⟨hπ_nn, hπ_row, hπ_col⟩
  -- Dual potentials.
  set α : V → ℝ := fun v => y (Sum.inl (Sum.inr v)) - y (Sum.inl (Sum.inl v))
    with hα
  set β : V → ℝ := fun v => y (Sum.inr (Sum.inr v)) - y (Sum.inr (Sum.inl v))
    with hβ
  have hdual_sum : ∀ p : V × V, (∑ j, A j p * y j)
      = (y (Sum.inl (Sum.inl p.1)) - y (Sum.inl (Sum.inr p.1)))
        + (y (Sum.inr (Sum.inl p.2)) - y (Sum.inr (Sum.inr p.2))) := by
    intro p
    have e : (∑ j : (V ⊕ V) ⊕ (V ⊕ V), A j p * y j)
        = (∑ v, A (Sum.inl (Sum.inl v)) p * y (Sum.inl (Sum.inl v)))
          + (∑ v, A (Sum.inl (Sum.inr v)) p * y (Sum.inl (Sum.inr v)))
          + ((∑ v, A (Sum.inr (Sum.inl v)) p * y (Sum.inr (Sum.inl v)))
            + (∑ v, A (Sum.inr (Sum.inr v)) p * y (Sum.inr (Sum.inr v)))) := by
      simp only [Fintype.sum_sum_type]
    rw [e]
    simp only [hA1, hA2, hA3, hA4]
    rw [dual_row_one _ p.1, dual_row_neg _ p.1, dual_row_one _ p.2,
      dual_row_neg _ p.2]
    ring
  have hpair : ∀ u v, α u + β v ≤ d u v := by
    intro u v
    have h := hAy (u, v)
    rw [hc', hdual_sum] at h
    simp only [hα, hβ] at h ⊢
    linarith
  have hcost_eq : (∑ i : V × V, c i * x i) = -(transportCost d π) := by
    unfold transportCost
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hc']
    simp only [hπ]
    ring
  have hdual_eq : (∑ j, b j * y j)
      = -(((∑ v, S v * α v) + (∑ v, T v * β v))) := by
    have e : (∑ j : (V ⊕ V) ⊕ (V ⊕ V), b j * y j)
        = (∑ v, S v * y (Sum.inl (Sum.inl v)))
          + (∑ v, (-(S v)) * y (Sum.inl (Sum.inr v)))
          + ((∑ v, T v * y (Sum.inr (Sum.inl v)))
            + (∑ v, (-(T v)) * y (Sum.inr (Sum.inr v)))) := by
      have h := Fintype.sum_sum_type (fun j : (V ⊕ V) ⊕ (V ⊕ V) => b j * y j)
      rw [h]
      congr 1
      · exact Fintype.sum_sum_type _
      · exact Fintype.sum_sum_type _
    rw [e]
    simp only [hα, hβ]
    have eS : (∑ v, S v * (y (Sum.inl (Sum.inr v)) - y (Sum.inl (Sum.inl v))))
        = (∑ v, S v * y (Sum.inl (Sum.inr v)))
          - (∑ v, S v * y (Sum.inl (Sum.inl v))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    have eT : (∑ v, T v * (y (Sum.inr (Sum.inr v)) - y (Sum.inr (Sum.inl v))))
        = (∑ v, T v * y (Sum.inr (Sum.inr v)))
          - (∑ v, T v * y (Sum.inr (Sum.inl v))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    have nS : (∑ v, (-(S v)) * y (Sum.inl (Sum.inr v)))
        = -(∑ v, S v * y (Sum.inl (Sum.inr v))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    have nT : (∑ v, (-(T v)) * y (Sum.inr (Sum.inr v)))
        = -(∑ v, T v * y (Sum.inr (Sum.inr v))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [nS, nT, eS, eT]
    ring
  have hpair_eq : (∑ v, S v * α v) + (∑ v, T v * β v)
      = transportCost d π := by
    have h := heq
    rw [hcost_eq, hdual_eq] at h
    linarith
  have hem_le : earthmover d ⟨S, hS⟩ ⟨T, hT⟩ ≤ transportCost d π :=
    earthmover_le_transportCost hπcoup
  -- Pass to a Lipschitz score via the c-transform.
  obtain ⟨f, hfle, hmem, hflip⟩ := exists_lipschitz_ctrans hsymm htri hV (β := β)
  have hα_le : ∀ u, α u ≤ f u := by
    intro u
    obtain ⟨w, hw⟩ := hmem u
    have h := hpair u w
    rw [hw] at ⊢
    linarith
  have hfβ : ∀ v, f v + β v ≤ 0 := by
    intro v
    have h := hfle v v
    rw [hd₀ v] at h
    linarith
  have hS_le : (∑ v, S v * α v) ≤ ∑ v, S v * f v := by
    refine Finset.sum_le_sum fun v _ => ?_
    exact mul_le_mul_of_nonneg_left (hα_le v) (hS.1 v)
  have hT_le : (∑ v, T v * β v) ≤ -(∑ v, T v * f v) := by
    have hsum : (∑ v, T v * (f v + β v)) ≤ 0 := by
      refine Finset.sum_nonpos fun v _ => ?_
      have h := hfβ v
      have hnn := hT.1 v
      have e : T v * (f v + β v) ≤ T v * 0 :=
        mul_le_mul_of_nonneg_left h hnn
      rwa [mul_zero] at e
    have esplit : (∑ v, T v * (f v + β v))
        = (∑ v, T v * f v) + (∑ v, T v * β v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [esplit] at hsum
    linarith
  have hgap_f : (∑ v, S v * α v) + (∑ v, T v * β v)
      ≤ (∑ v, S v * f v) - (∑ v, T v * f v) := by
    linarith
  obtain ⟨g, hg0, hg1, hglip, hgap_eq⟩ :=
    exists_shift01 hS hT hle f hflip hV
  have hg_le : (∑ v, S v * g v) - (∑ v, T v * g v) ≤ maximalBias d S T :=
    gap_le_maximalBias_of_lipschitz01 d hS hT g hg0 hg1 hglip
  rw [hgap_eq] at hg_le
  calc earthmover d ⟨S, hS⟩ ⟨T, hT⟩
      ≤ transportCost d π := hem_le
    _ = (∑ v, S v * α v) + (∑ v, T v * β v) := hpair_eq.symm
    _ ≤ (∑ v, S v * f v) - (∑ v, T v * f v) := hgap_f
    _ ≤ maximalBias d S T := hg_le

/-- **The maximal bias equals the earthmover distance for pseudometrics bounded by `1`.**
For a
pseudometric `d` on a finite set of individuals (`d x x = 0`, `d x y = d y x` and
`d x z ≤ d x y + d y z` for all `x, y, z`) with `d x y ≤ 1` for all `x, y`, and probability
distributions `S` and `T` on it (nonnegative entries summing to `1`), the maximal
statistical-parity bias of classifiers that are individually fair with respect to `d` equals
the `d`-earthmover distance between `S` and `T`: `maximalBias d S T = earthmover d S T`
(Dwork et al. (2012), Theorem 3.3, inequalities (9) and (10)). -/
theorem maximalBias_eq_earthmover {V : Type*} [Fintype V] {d : V → V → ℝ}
    (hd₀ : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hle : ∀ x y, d x y ≤ 1) {S T : V → ℝ}
    (hS : IsDist S) (hT : IsDist T) :
    maximalBias d S T = earthmover d ⟨S, hS⟩ ⟨T, hT⟩ := by
  apply le_antisymm
  · exact maximalBias_le_earthmover (pseudo_nonneg hd₀ hsymm htri) hS hT
  · exact earthmover_le_maximalBias hd₀ hsymm htri hle hS hT

end

end

end Cslib.MachineLearning.IndividualFairness
