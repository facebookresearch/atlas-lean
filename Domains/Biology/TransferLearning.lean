/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow


/-!
# Transfer learning of polygenic scores

The definitions `WantedExt.Biology.TransferLearningWanted.squaredLoss`,
`WantedExt.Biology.TransferLearningWanted.update`,
`WantedExt.Biology.TransferLearningWanted.iterate`,
`WantedExt.Biology.TransferLearningWanted.blockGram`,
`WantedExt.Biology.TransferLearningWanted.referenceGram`,
`WantedExt.Biology.TransferLearningWanted.selectParameters`, and
`WantedExt.Biology.TransferLearningWanted.selectedFit` describe simultaneous updates,
LD blocks, reference cross products, and validation selection.

## Main results

* `WantedExt.Biology.TransferLearningWanted.transferLearningUpdate` proves the coordinate
  gradient, iteration identities, validation selection, exact-statistics recovery, and
  mixture scoring.

## References

Z. Zhao et al., "The construction of cross-population polygenic risk scores
using transfer learning", American Journal of Human Genetics 109 (2022),
DOI 10.1016/j.ajhg.2022.09.010 (PMC9674947), Material and methods: "Polygenic risk score
construction using single-ancestry GWAS summary statistics" (the score), "Transfer
learning (TL-PRS) using single-ancestry GWAS summary statistics" (the model, the squared
loss, Equation 1 with initial value `βpre`, LD blocks, early stopping, the learning rate
and number of iterations chosen by validation prediction accuracy over a small grid, and
$G^{\top}Y$ from target summary statistics with $G^{\top}G$ from a target-ancestry reference panel),
"Combining multiple GWAS summary statistics from different ancestries" (the mixture with
weight in $[0, 1]$, also as initial value) and "Analysis of SAS and AFR samples in the UK
Biobank" (R² adjusted for age, sex and the top four principal components). The agreement
of the LD-block update with the full update when the cross-block entries vanish, and the
exact-statistics recovery of the block update, are derived here; the source does not
state them.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace WantedExt.Biology.TransferLearningWanted

open Matrix
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction

/-- Squared residual loss with the covariate effects held fixed. -/
noncomputable def squaredLoss {N M P : ℕ} (G : Matrix (Fin N) (Fin M) ℝ)
    (C : Matrix (Fin N) (Fin P) ℝ) (Y : Fin N → ℝ) (γ : Fin P → ℝ)
    (β : Fin M → ℝ) : ℝ :=
  ∑ i, (Y i - (G *ᵥ β) i - (C *ᵥ γ) i) ^ 2

/-- `β + α (s - H β - q)`: one simultaneous step with rate `α` from the cross products `s`, `H`
and `q` (in use `GᵀY`, `GᵀG` and `GᵀCγ`). -/
noncomputable def update {M : ℕ} (α : ℝ) (s : Fin M → ℝ)
    (H : Matrix (Fin M) (Fin M) ℝ) (q β : Fin M → ℝ) : Fin M → ℝ :=
  β + α • (s - H *ᵥ β - q)

/-- The `r`-fold iterate of `update α s H q` started at `βpre`, that is `r` full simultaneous
updates. -/
noncomputable def iterate {M : ℕ} (α : ℝ) (s : Fin M → ℝ)
    (H : Matrix (Fin M) (Fin M) ℝ) (q βpre : Fin M → ℝ) (r : ℕ) : Fin M → ℝ :=
  (update α s H q)^[r] βpre

/-- Retain Gram entries within each LD block. -/
def blockGram {M B : ℕ} (block : Fin M → Fin B)
    (H : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun j k => if block j = block k then H j k else 0

/-- Estimate the target Gram matrix by the reference-panel mean cross product,
scaled to the target sample size; the panel uses the same genotype coding. -/
noncomputable def referenceGram {M Rn : ℕ} (N : ℕ)
    (R : Matrix (Fin Rn) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  ((N : ℝ) / Rn) • (Rᵀ * R)

/-- Choose a candidate with maximal supplied validation accuracy; ties are unspecified. -/
noncomputable def selectParameters {M : ℕ} (accuracy : (Fin M → ℝ) → ℝ)
    (fits : ℝ × ℕ → Fin M → ℝ) (candidates : Finset (ℝ × ℕ))
    (hCandidates : candidates.Nonempty) : ℝ × ℕ :=
  Classical.choose (Finset.exists_max_image candidates (fun p => accuracy (fits p)) hCandidates)

/-- The delivered TL-PRS effects are the fit at the validation-selected parameters. -/
noncomputable def selectedFit {M : ℕ} (accuracy : (Fin M → ℝ) → ℝ)
    (fits : ℝ × ℕ → Fin M → ℝ) (candidates : Finset (ℝ × ℕ))
    (hCandidates : candidates.Nonempty) : Fin M → ℝ :=
  fits (selectParameters accuracy fits candidates hCandidates)

private theorem coordinatePrediction_deriv {N M : ℕ}
    (G : Matrix (Fin N) (Fin M) ℝ) (β : Fin M → ℝ) (j : Fin M) (i : Fin N) :
    HasDerivAt (fun t : ℝ => (G *ᵥ Function.update β j t) i) (G i j) (β j) := by
  have hk (k : Fin M) :
      HasDerivAt (fun t : ℝ => G i k * Function.update β j t k)
        (if k = j then G i j else 0) (β j) := by
    by_cases h : k = j
    · subst k
      simpa using (hasDerivAt_id (β j)).const_mul (G i j)
    · simpa [Function.update_of_ne h, h] using
        (hasDerivAt_const (β j) (G i k * β k))
  simpa [mulVec, dotProduct] using HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hk k)

private theorem coordinateLoss_deriv {N M P : ℕ}
    (G : Matrix (Fin N) (Fin M) ℝ) (C : Matrix (Fin N) (Fin P) ℝ)
    (Y : Fin N → ℝ) (γ : Fin P → ℝ) (β : Fin M → ℝ) (j : Fin M) :
    HasDerivAt (fun t : ℝ => squaredLoss G C Y γ (Function.update β j t))
      (-2 * (Gᵀ *ᵥ (Y - G *ᵥ β - C *ᵥ γ)) j) (β j) := by
  have hi (i : Fin N) :
      HasDerivAt (fun t : ℝ =>
        (Y i - (G *ᵥ Function.update β j t) i - (C *ᵥ γ) i) ^ 2)
        (2 * (Y i - (G *ᵥ β) i - (C *ᵥ γ) i) * (-G i j)) (β j) := by
    simpa using! (((hasDerivAt_const (β j) (Y i)).sub
      (coordinatePrediction_deriv G β j i)).sub
      (hasDerivAt_const (β j) ((C *ᵥ γ) i))).fun_pow 2
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)
  have he : (∑ i, 2 * (Y i - (G *ᵥ β) i - (C *ᵥ γ) i) * (-G i j)) =
      -2 * (Gᵀ *ᵥ (Y - G *ᵥ β - C *ᵥ γ)) j := by
    simp only [mulVec, dotProduct, transpose_apply, Pi.sub_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [squaredLoss, he] using hsum

/-- TL-PRS starts from source-population effects and follows the squared-residual
coordinate gradient, with covariate effects fixed. Each iteration updates all markers
simultaneously. LD-block updates retain only within-block Gram entries and agree with
the full update when the cross-block entries vanish, including the one-block case.
A positive learning rate and a finite stopping count are selected by maximizing
validation prediction accuracy over a finite nonempty candidate set. The supplied
`validationAccuracy Cval Yval predictions` represents the source's predicted R²;
its covariate-adjustment and evaluation procedure are left abstract. It is distinct
from the squared training loss and from the population-moment quantity
`PRSModel.accuracySq`. The delivered effects `selectedFit` are the iterate at the
selected pair, and the delivered score is their dot product with the genotypes.
Ties are unspecified. Early stopping does not assert a global training-loss minimum.

In summary-statistics mode, `targetCross` estimates $G^{\top}Y$ from target-population GWAS,
`R` is a reference panel of the target ancestry, and `covariateCross` supplies the
covariate adjustment in cross-product form. These inputs must use matching scales and
genotype coding. Their exact-statistics specialization recovers the block update;
no statistical accuracy guarantee for the estimates is asserted. Two ordinary source
effect vectors may be mixed with a weight in $[0, 1]$, either to form a score directly
or to initialize the same iteration. Sample sizes and marker counts are positive;
the finite nonempty validation candidate set makes parameter selection explicit.

Source: Z. Zhao et al., "The construction of cross-population polygenic risk scores
using transfer learning", American Journal of Human Genetics 109 (2022),
DOI 10.1016/j.ajhg.2022.09.010 (PMC9674947), Material and methods: "Polygenic risk score
construction using single-ancestry GWAS summary statistics" (the score), "Transfer
learning (TL-PRS) using single-ancestry GWAS summary statistics" (the model, the squared
loss, Equation 1 with initial value `βpre`, LD blocks, early stopping, the learning rate
and number of iterations chosen by validation prediction accuracy over a small grid, and
$G^{\top}Y$ from target summary statistics with $G^{\top}G$ from a target-ancestry reference panel),
"Combining multiple GWAS summary statistics from different ancestries" (the mixture with
weight in $[0, 1]$, also as initial value) and "Analysis of SAS and AFR samples in the UK
Biobank" (R² adjusted for age, sex and the top four principal components). The agreement
of the LD-block update with the full update when the cross-block entries vanish, and the
exact-statistics recovery of the block update, are derived here; the source does not
state them. -/
public theorem transferLearningUpdate
    (N M P V B Rn : ℕ) (hN : 0 < N) (hM : 0 < M) (hV : 0 < V) (hRn : 0 < Rn)
    (G : Matrix (Fin N) (Fin M) ℝ) (C : Matrix (Fin N) (Fin P) ℝ)
    (Y ε : Fin N → ℝ) (γ : Fin P → ℝ)
    (βpre βtrue τ : Fin M → ℝ)
    (intercept : Fin P) (hIntercept : ∀ i, C i intercept = 1)
    (hTransfer : βtrue = βpre + τ)
    (hPhenotype : Y = G *ᵥ βtrue + C *ᵥ γ + ε)
    (block : Fin M → Fin B)
    (Gval : Matrix (Fin V) (Fin M) ℝ) (Cval : Matrix (Fin V) (Fin P) ℝ)
    (Yval : Fin V → ℝ) (hValIntercept : ∀ i, Cval i intercept = 1)
    (validationAccuracy : Matrix (Fin V) (Fin P) ℝ →
      (Fin V → ℝ) → (Fin V → ℝ) → ℝ)
    (candidates : Finset (ℝ × ℕ)) (hCandidates : candidates.Nonempty)
    (hRates : ∀ p ∈ candidates, 0 < p.1)
    (targetCross covariateCross : Fin M → ℝ)
    (R : Matrix (Fin Rn) (Fin M) ℝ)
    (β₁ β₂ : Fin M → ℝ) (π : ℝ) (hπ : π ∈ Set.Icc (0 : ℝ) 1) :
    let s := Gᵀ *ᵥ Y
    let A := Gᵀ * G
    let q := Gᵀ *ᵥ (C *ᵥ γ)
    let Ablock := blockGram block A
    let Aref := referenceGram N R
    let full := fun α => iterate α s A q βpre
    let blocked := fun α => iterate α s Ablock q βpre
    let summary := fun α =>
      iterate α targetCross (blockGram block Aref) covariateCross βpre
    let mixed := π • β₁ + (1 - π) • β₂
    let accuracy := fun β : Fin M → ℝ =>
      validationAccuracy Cval Yval (Gval *ᵥ β)
    (∀ (β : Fin M → ℝ) (j : Fin M),
      HasDerivAt (fun t : ℝ => squaredLoss G C Y γ (Function.update β j t))
        (-2 * (s - A *ᵥ β - q) j) (β j)) ∧
    (s = gramDiag G *ᵥ marginalEstimate G Y) ∧
    (∀ α : ℝ, full α 0 = βpre ∧
      ∀ (r : ℕ) (j : Fin M),
        full α (r + 1) j = full α r j +
          α * (Gᵀ *ᵥ (Y - G *ᵥ full α r - C *ᵥ γ)) j) ∧
    (∀ α : ℝ, blocked α 0 = βpre ∧
      ∀ (r : ℕ) (j : Fin M),
        blocked α (r + 1) j = blocked α r j +
          α * (s j -
            (∑ k, if block j = block k then A j k * blocked α r k else 0) - q j)) ∧
    ((∀ (j k : Fin M), block j ≠ block k → A j k = 0) →
      ∀ (α : ℝ) (r : ℕ), blocked α r = full α r) ∧
    (∀ (s' : Fin M → ℝ) (H' : Matrix (Fin M) (Fin M) ℝ)
        (q' start : Fin M → ℝ),
      let fits := fun p : ℝ × ℕ => iterate p.1 s' H' q' start p.2
      let p := selectParameters accuracy fits candidates hCandidates
      let βTL := selectedFit accuracy fits candidates hCandidates
      let PRSTL := fun x : Fin M → ℝ => dotProduct x βTL
      p ∈ candidates ∧ 0 < p.1 ∧
        (∀ p' ∈ candidates, accuracy (fits p') ≤ accuracy βTL) ∧
        βTL = iterate p.1 s' H' q' start p.2 ∧
        (∀ x : Fin M → ℝ,
          PRSTL x = dotProduct x (iterate p.1 s' H' q' start p.2))) ∧
    (∀ α : ℝ, summary α 0 = βpre ∧
      ∀ (r : ℕ) (j : Fin M),
        summary α (r + 1) j = summary α r j +
          α * (targetCross j -
            (∑ k, if block j = block k then Aref j k * summary α r k else 0) -
            covariateCross j)) ∧
    ((targetCross = s ∧ Aref = A ∧ covariateCross = q) →
      ∀ (α : ℝ) (r : ℕ), summary α r = blocked α r) ∧
    ((∀ x : Fin M → ℝ,
      dotProduct x mixed = π * dotProduct x β₁ + (1 - π) * dotProduct x β₂) ∧
      ∀ α : ℝ, iterate α s Ablock q mixed 0 = mixed)
    := by
  have _ := hN
  have _ := hM
  have _ := hV
  have _ := hRn
  have _ := hIntercept
  have _ := hTransfer
  have _ := hPhenotype
  have _ := hValIntercept
  have _ := hπ
  classical
  dsimp only
  refine ⟨?_, transpose_mulVec_eq_gramDiag_mulVec G Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β j
    simpa only [mulVec_sub, mulVec_mulVec] using coordinateLoss_deriv G C Y γ β j
  · intro α
    refine ⟨rfl, ?_⟩
    intro r j
    simp only [iterate, Function.iterate_succ_apply', update, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mulVec_sub, mulVec_mulVec]
  · intro α
    refine ⟨rfl, ?_⟩
    intro r j
    simp only [iterate, Function.iterate_succ_apply', update, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mulVec, dotProduct, blockGram,
      ite_mul, zero_mul]
  · intro hZero α r
    have he : blockGram block (Gᵀ * G) = Gᵀ * G := by
      ext j k
      by_cases h : block j = block k
      · simp [blockGram, h]
      · simp [blockGram, h, hZero j k h]
    rw [he]
  · intro s' H' q' start
    have hs := Classical.choose_spec
      (Finset.exists_max_image candidates
        (fun p => validationAccuracy Cval Yval
          (Gval *ᵥ iterate p.1 s' H' q' start p.2)) hCandidates)
    exact ⟨hs.1, hRates _ hs.1, hs.2, rfl, fun _ => rfl⟩
  · intro α
    refine ⟨rfl, ?_⟩
    intro r j
    simp only [iterate, Function.iterate_succ_apply', update, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mulVec, dotProduct, blockGram,
      ite_mul, zero_mul]
  · rintro ⟨hs, hA, hq⟩ α r
    rw [hs, hA, hq]
  · constructor
    · intro x
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    · intro α
      rfl

end WantedExt.Biology.TransferLearningWanted
