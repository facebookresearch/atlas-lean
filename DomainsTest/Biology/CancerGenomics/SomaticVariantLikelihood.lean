/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SomaticVariantLikelihood
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the somatic variant likelihood

* Read pairs with explicit data are non-vacuity witnesses for `ReadPair`.
* Exact read likelihoods: a healthy read at `θh = 1/2`, `β = 1/2` has likelihood `47/480`; the
  tumour factor at purity `1/2` agrees with the purity mixture of the healthy-type factors and with
  the four-term latent sum; at `β = 0` a forward-strand variant read contributes nothing.
* Operation counts computed by evaluation (`rfl`) agree with `ops_likelihoodTerm`.
* Theorem 2 on a locus with a variant read and a reference read: `L(θc) = θc (1 - θc) / 2`, whose
  unique maximizer is `1/2`.
* Two variant reads give `L(θc) = θc² / 4`, which is not concave on `[0, 1]`, while `log L` is
  strictly concave on `I`.
* **Negative control:** a read with `π = τ = 1` and `p ≠ a` but `p s(β) = a / 3` has a factor
  constant in `θc`; with it alone every `θc ∈ [0, 1]` maximizes the likelihood.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.SomaticVariantLikelihood

open Set Domains.Biology.CancerGenomics.SomaticVariantLikelihood

/-! ### Strand table -/

example : StrandBias.unbiased.value = 1 / 2 := rfl

example : strandLikelihood (9 / 10) .forward .unbiased = 9 / 20 := by
  norm_num [strandLikelihood]

example : strandLikelihood (9 / 10) .both .unbiased = 1 - 9 / 10 := rfl

example : strandLikelihood (9 / 10) .reverse .forwardOnly = 0 := rfl

example : strandLikelihood (9 / 10) .both .forwardOnly = 0 := rfl

example : strandLikelihood (9 / 10) .reverse .unbiased +
    strandLikelihood (9 / 10) .forward .unbiased + strandLikelihood (9 / 10) .both .unbiased = 1 :=
  strandLikelihood_sum _ _

/-! ### Read pairs (non-vacuity witnesses) -/

/-- A read pair with `π = 1/2`, `τ = 1`, `p = 1/2`, `a = 1/4`, `o = 1/8` and forward strand. -/
noncomputable def supportRead : ReadPair where
  mapProb := 1 / 2
  sampProb := 1
  varLik := 1 / 2
  refLik := 1 / 4
  otherLik := 1 / 8
  strand := .forward
  mapProb_mem := by norm_num
  sampProb_mem := by norm_num
  varLik_nonneg := by norm_num
  refLik_nonneg := by norm_num
  otherLik_nonneg := by norm_num

/-- A correctly mapped read pair that only supports the variant: `p = 1`, `a = o = 0`. -/
noncomputable def variantRead : ReadPair where
  mapProb := 1
  sampProb := 1
  varLik := 1
  refLik := 0
  otherLik := 0
  strand := .forward
  mapProb_mem := by norm_num
  sampProb_mem := by norm_num
  varLik_nonneg := by norm_num
  refLik_nonneg := by norm_num
  otherLik_nonneg := by norm_num

/-- A correctly mapped read pair that only supports the reference: `p = 0`, `a = 3`, `o = 0`. -/
noncomputable def refRead : ReadPair where
  mapProb := 1
  sampProb := 1
  varLik := 0
  refLik := 3
  otherLik := 0
  strand := .forward
  mapProb_mem := by norm_num
  sampProb_mem := by norm_num
  varLik_nonneg := by norm_num
  refLik_nonneg := by norm_num
  otherLik_nonneg := by norm_num

/-- A read pair with `p = 2 ≠ a = 3`; at `q₁ = 1`, `β = 1/2` it has `p s(β) = 1 = a / 3`. -/
noncomputable def flatRead : ReadPair where
  mapProb := 1
  sampProb := 1
  varLik := 2
  refLik := 3
  otherLik := 0
  strand := .forward
  mapProb_mem := by norm_num
  sampProb_mem := by norm_num
  varLik_nonneg := by norm_num
  refLik_nonneg := by norm_num
  otherLik_nonneg := by norm_num

/-! ### Exact read likelihoods -/

/-- `π (ρ p s + (1 - ρ) a / 3) + (1 - π) o / 3` at `π = 1/2`, `ρ = 1/2`, `p = 1/2`, `s = 9/20`,
`a = 1/4`, `o = 1/8`: `(1/2)(9/80 + 1/24) + 1/48 = 47/480`. -/
theorem healthyFactor_support :
    healthyFactor (9 / 10) supportRead (1 / 2) .unbiased = 47 / 480 := by
  norm_num [healthyFactor, readFactor, strandLikelihood, supportRead]

/-- At `β = 0` a forward-strand variant read has `s = 0`: only the reference and mismapping terms
remain, `(1/2)(1/2)(1/12) + (1/2)(1/24) = 1/24`. -/
example : healthyFactor (9 / 10) supportRead (1 / 2) .reverseOnly = 1 / 24 := by
  norm_num [healthyFactor, readFactor, strandLikelihood, supportRead]

/-- The four-term latent sum at the same inputs is also `47/480`. -/
example : ∑ ω : Bool, ∑ ξ : Bool, emission (1 / 2) (9 / 20) (1 / 4) (1 / 8) ω ξ *
    latentProb (1 / 2) (1 / 2) ω ξ = 47 / 480 := by
  norm_num [Fintype.sum_bool, emission, latentProb]

/-- A tumour read at purity `1/2`, `θh = 0`, `θc = 1` has `ρ = 1/2`, hence likelihood `47/480`. -/
theorem tumourFactor_support :
    tumourFactor (9 / 10) (1 / 2) supportRead 0 1 .unbiased = 47 / 480 := by
  norm_num [tumourFactor, readFactor, strandLikelihood, supportRead]

/-- The purity mixture `(1/2) f(1) + (1/2) f(0) = (1/2)(2/15) + (1/2)(1/16)` gives the same
value. -/
example : (1 / 2 : ℝ) * healthyFactor (9 / 10) supportRead 1 .unbiased +
    (1 - 1 / 2) * healthyFactor (9 / 10) supportRead 0 .unbiased = 47 / 480 := by
  norm_num [healthyFactor, readFactor, strandLikelihood, supportRead]

example : tumourFactor (9 / 10) (1 / 2) supportRead 0 1 .unbiased =
    1 / 2 * healthyFactor (9 / 10) supportRead 1 .unbiased +
      (1 - 1 / 2) * healthyFactor (9 / 10) supportRead 0 .unbiased :=
  tumourFactor_eq_mixture _ _ _ _ _ _

/-- One healthy and one tumour read: the likelihood is the product `(47/480) ²`. -/
example : likelihood (9 / 10) (1 / 2) ![supportRead] ![supportRead] (1 / 2) (1 / 2) .unbiased =
    (47 / 480) * (47 / 480) := by
  rw [likelihood, Fin.prod_univ_one, Fin.prod_univ_one]
  norm_num [healthyFactor, tumourFactor, readFactor, strandLikelihood, supportRead]

example : likelihood (9 / 10) (1 / 2) ![supportRead] ![supportRead] (1 / 2) (1 / 2) .unbiased =
    latentSumLikelihood (9 / 10) (1 / 2) ![supportRead] ![supportRead] (1 / 2) (1 / 2) .unbiased :=
  likelihood_eq_sum_latent _ _ _ _ _ _ _

example : Fintype.card (LatentConfig 1 1) = 16 := card_latentConfig 1 1

/-! ### Operation counts -/

/-- No reads: only the multiplication that joins the two empty products. -/
example : (likelihoodTerm 1 1 ![] ![] 0 0 .unbiased).ops = 1 := rfl

/-- One healthy read: `13` for its factor, `1` to accumulate it, `1` to join. -/
example : (likelihoodTerm 1 1 ![supportRead] ![] 0 0 .unbiased).ops = 15 := rfl

/-- One tumour read: `21 + 1 + 1`. -/
example : (likelihoodTerm 1 1 ![] ![supportRead] 0 0 .unbiased).ops = 23 := rfl

/-- Two healthy and three tumour reads, by evaluation and by the formula `14 k + 22 l + 1`. -/
example : (likelihoodTerm 1 1 ![supportRead, refRead] ![variantRead, refRead, flatRead] 0 0
    .unbiased).ops = 95 := rfl

example : (likelihoodTerm 1 1 ![supportRead, refRead] ![variantRead, refRead, flatRead] 0 0
    .unbiased).ops = 14 * 2 + 22 * 3 + 1 :=
  ops_likelihoodTerm _ _ _ _ _ _ _

example : (likelihoodTerm (9 / 10) (1 / 2) ![supportRead] ![supportRead] (1 / 2) (1 / 2)
    .unbiased).eval = (47 / 480) * (47 / 480) := by
  rw [eval_likelihoodTerm, likelihood, Fin.prod_univ_one, Fin.prod_univ_one]
  norm_num [healthyFactor, tumourFactor, readFactor, strandLikelihood, supportRead]

/-! ### Theorem 2 on a variant read and a reference read -/

/-- With no healthy reads, purity `1`, `θh = 0`, `q₁ = 1` and `β = 1/2`, the variant read has factor
`θc / 2` and the reference read `1 - θc`. -/
theorem likelihood_vr (θc : ℝ) :
    likelihood 1 1 ![] ![variantRead, refRead] 0 θc .unbiased = θc / 2 * (1 - θc) := by
  rw [likelihood, Fin.prod_univ_two]
  change (∏ i : Fin 0, _) * (tumourFactor 1 1 variantRead 0 θc .unbiased *
    tumourFactor 1 1 refRead 0 θc .unbiased) = _
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, tumourFactor, readFactor,
    strandLikelihood, variantRead, refRead]
  ring

theorem half_mem_I : (1 / 2 : ℝ) ∈ tumourPositivitySet 1 1 ![variantRead, refRead] 0 .unbiased := by
  refine ⟨by norm_num, fun j => ?_⟩
  fin_cases j <;> norm_num [tumourFactor, readFactor, strandLikelihood, variantRead, refRead]

theorem isMaxOn_half :
    IsMaxOn (fun θc => likelihood 1 1 ![] ![variantRead, refRead] 0 θc .unbiased) (Icc 0 1)
      (1 / 2) := fun θ _ => by
  simp only [mem_ofPred_eq, likelihood_vr]
  nlinarith [sq_nonneg (θ - 1 / 2)]

/-- The unique maximizer of `θc (1 - θc) / 2` on `[0, 1]` is `1/2`. -/
example {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (fun θc => likelihood 1 1 ![] ![variantRead, refRead] 0 θc .unbiased)
      (Icc 0 1) θ) : θ = 1 / 2 := by
  obtain ⟨x, -, hx⟩ := (likelihood_logConcave (q₁ := 1) (α := 1) (θh := 0) (by norm_num)
    (by norm_num) (by norm_num) ![] ![variantRead, refRead] .unbiased (by simp) ⟨_, half_mem_I⟩ 0
    (by simp [variantRead]) (by simp [variantRead])
    (by norm_num [strandLikelihood, variantRead])).2.2.2
  exact (hx θ ⟨hθ, hmax⟩).trans (hx (1 / 2) ⟨by norm_num, isMaxOn_half⟩).symm

/-! ### Log-concavity, not concavity -/

theorem likelihood_vv (θc : ℝ) :
    likelihood 1 1 ![] ![variantRead, variantRead] 0 θc .unbiased = θc / 2 * (θc / 2) := by
  simp [likelihood, tumourFactor, readFactor, strandLikelihood, Fin.prod_univ_two, variantRead]
  ring

/-- `θc² / 4` is not concave on `[0, 1]`. -/
example : ¬ ConcaveOn ℝ (Icc 0 1)
    (fun θc => likelihood 1 1 ![] ![variantRead, variantRead] 0 θc .unbiased) := by
  intro h
  have := h.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [likelihood_vv, smul_eq_mul] at this
  norm_num at this

/-- Its logarithm is strictly concave on `I`. -/
example : StrictConcaveOn ℝ (tumourPositivitySet 1 1 ![variantRead, variantRead] 0 .unbiased)
    (fun θc => Real.log (likelihood 1 1 ![] ![variantRead, variantRead] 0 θc .unbiased)) :=
  (likelihood_logConcave (q₁ := 1) (α := 1) (θh := 0) (by norm_num) (by norm_num) (by norm_num)
    ![] ![variantRead, variantRead] .unbiased (by simp)
    ⟨1, by
      refine ⟨by norm_num, fun j => ?_⟩
      fin_cases j <;> norm_num [tumourFactor, readFactor, strandLikelihood, variantRead]⟩ 0
    (by simp [variantRead]) (by simp [variantRead])
    (by norm_num [strandLikelihood, variantRead])).2.1

/-! ### Negative control: a read whose factor does not depend on `θc` -/

theorem likelihood_flat (θc : ℝ) : likelihood 1 1 ![] ![flatRead] 0 θc .unbiased = 1 := by
  simp [likelihood, tumourFactor, readFactor, strandLikelihood, flatRead]

example : flatRead.varLik ≠ flatRead.refLik ∧ flatRead.mapProb ≠ 0 ∧ flatRead.sampProb ≠ 0 ∧
    flatRead.varLik * strandLikelihood 1 flatRead.strand .unbiased = flatRead.refLik / 3 := by
  norm_num [flatRead, strandLikelihood]

/-- Every `θc ∈ [0, 1]` maximizes the constant likelihood, so there is no unique maximizer. -/
example : ¬ ∃! θ, θ ∈ Icc (0 : ℝ) 1 ∧
    IsMaxOn (fun θc => likelihood 1 1 ![] ![flatRead] 0 θc .unbiased) (Icc 0 1) θ := by
  rintro ⟨x, -, hx⟩
  have hmax : ∀ y, IsMaxOn (fun θc => likelihood 1 1 ![] ![flatRead] 0 θc .unbiased)
      (Icc 0 1) y := fun y z _ => by simp only [mem_ofPred_eq, likelihood_flat, le_refl]
  have h0 := hx 0 ⟨by norm_num, hmax 0⟩
  have h1 := hx 1 ⟨by norm_num, hmax 1⟩
  norm_num [← h1] at h0

/-! ### The combined statement -/

example := linear_time_likelihood_and_posterior_fdr_control (q₁ := 1) (α := 1) (θh := 0) ![]
  ![variantRead, refRead] .unbiased

end DomainsTest.Biology.CancerGenomics.SomaticVariantLikelihood
