/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.GenomicSEM

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Genomic SEM tests

Concrete two-trait covariance entries, a second-order factor covariance, SNP calibration with
one and two indicators, and consistency against an effect outside the loading span.

Source: A. D. Grotzinger, J. Werme, W. J. Peyrot et al., "Mapping the genetic landscape across
14 psychiatric disorders", Nature (2025), Methods, "Genomic SEM": "Genome-wide models" and
"Multivariate GWAS", https://doi.org/10.1038/s41586-025-09820-3.
-/

@[expose] public section

namespace DomainsTest.Biology.GenomicSEM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open MathlibExt.Probability.Statistics.Measurement WantedExt.Biology.GenomicSEMWanted
open scoped Matrix

private noncomputable def chromosomeModel (l : Fin 2 → ℝ) : ChromosomeFit 2 1 1 Unit where
  summary := fun _ =>
    { S := factorModelCov (Matrix.of fun (i : Fin 2) (_ : Fin 1) => l i)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (diagonal ![1, 1])
      VS := 1
      symmetric := by
        simp only [factorModelCov, Matrix.mul_one]
        exact (Matrix.isSymm_mul_transpose_self
          (Matrix.of fun (i : Fin 2) (_ : Fin 1) => l i)).add
            (Matrix.isSymm_diagonal (![1, 1] : Fin 2 → ℝ))
      positiveDefinite := Matrix.PosDef.one }
  exploratory := fun _ => Finset.univ.filter fun ij => l ij.1 ≠ 0
  training := {0}
  confirmation := {1}
  disjoint := by decide
  cover := by decide
  trainingCard := by simp
  confirmationCard := by simp
  loading := fun _ => Matrix.of fun i _ => l i
  factorCovariance := fun _ => 1
  residualVariance := fun _ => ![1, 1]
  estimate := ()
  estimateMem := by
    intro i f h
    simpa using h
  fit := by
    intro θ _
    have hθ : θ = () := Subsingleton.elim _ _
    subst θ
    exact le_rfl

private theorem two_loadings_ne_zero : (![1, 2] : Fin 2 → ℝ) ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num at this

/-- The model with loadings `1, 2`, factor variance `1`, and residual variances `1, 1` has
covariance `[[2, 2], [2, 5]]`. The diagonal entries use the first-order form; entry `(0, 1)`
uses the second-order form with factor variance `1`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G E : Fin 2 → Ω → ℝ) (F : Fin 1 → Ω → ℝ)
    (hF : ∀ f, MemLp (F f) 2 P) (hE : ∀ i, MemLp (E i) 2 P)
    (hG : ∀ i, G i =ᵐ[P] fun ω => (![1, 2] : Fin 2 → ℝ) i * F 0 ω + E i ω)
    (hΦ : covariance (F 0) (F 0) P = 1)
    (hΘ : ∀ i j, covariance (E i) (E j) P = diagonal (![1, 1] : Fin 2 → ℝ) i j)
    (hcross : ∀ i, covariance (F 0) (E i) P = 0)
    (J : SNPFit 2 1 Ω P ![1, 2]) :
    covariance (G 0) (G 0) P = 2 ∧ covariance (G 0) (G 1) P = 2 ∧
      covariance (G 1) (G 1) P = 5 := by
  have h := genomicSEM_factorModel_and_snpTests 2 1 1 1 2 (by decide) (by decide) Unit Ω P
    (chromosomeModel ![1, 2]) G F E hF hE (by simpa [chromosomeModel] using hG)
    (by intro f g; fin_cases f; fin_cases g; simpa [chromosomeModel] using hΦ)
    (by simpa [chromosomeModel] using hΘ)
    (by intro f i; fin_cases f; exact hcross i) 0 (Function.Embedding.refl _)
    (by intro i; fin_cases i <;> simp [chromosomeModel]) two_loadings_ne_zero J
    J.marginalEffect (by intros; rfl)
  have hsecond := h.2.1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ => 0)
    (by simp [chromosomeModel, factorModelCov])
  have h00 := congrFun (congrFun h.1 0) 0
  have h01 := congrFun (congrFun hsecond 0) 1
  have h11 := congrFun (congrFun h.1 1) 1
  norm_num [chromosomeModel, factorModelCov, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mul_one, Fin.sum_univ_one, Function.swap] at h00 h01 h11
  exact ⟨h00, h01, h11⟩

private noncomputable def twoFactorChromosomeModel : ChromosomeFit 2 2 1 Unit where
  summary := fun _ =>
    { S := ![![3, 3], ![3, 7]]
      VS := 1
      symmetric := by
        apply Matrix.IsSymm.ext
        intro i j
        fin_cases i <;> fin_cases j <;> norm_num
      positiveDefinite := Matrix.PosDef.one }
  exploratory := fun _ => Finset.univ.filter fun ij =>
    (![![1, 0], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) ij.1 ij.2 ≠ 0
  training := {0}
  confirmation := {1}
  disjoint := by decide
  cover := by decide
  trainingCard := by simp
  confirmationCard := by simp
  loading := fun _ => ![![1, 0], ![1, 1]]
  factorCovariance := fun _ => ![![2, 1], ![1, 2]]
  residualVariance := fun _ => ![1, 1]
  estimate := ()
  estimateMem := by
    intro i f h
    simpa using h
  fit := by
    intro θ _
    have hθ : θ = () := Subsingleton.elim _ _
    subst θ
    exact le_rfl

/-- Two first-order factors load on one second-order factor with loadings `1, 1`, variance `1`,
and residual variances `1, 1`, giving factor covariance `[[2, 1], [1, 2]]`. Observation loadings
`[[1, 0], [1, 1]]` and residual variances `1, 1` give covariance `[[3, 3], [3, 7]]`; all three
checked entries use the second-order form. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G F E : Fin 2 → Ω → ℝ)
    (hF : ∀ f, MemLp (F f) 2 P) (hE : ∀ i, MemLp (E i) 2 P)
    (hG : ∀ i, G i =ᵐ[P] fun ω =>
      ∑ f, (![![1, 0], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) i f * F f ω + E i ω)
    (hΦ : ∀ f g, covariance (F f) (F g) P =
      (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) f g)
    (hΘ : ∀ i j, covariance (E i) (E j) P = diagonal (![1, 1] : Fin 2 → ℝ) i j)
    (hcross : ∀ f i, covariance (F f) (E i) P = 0)
    (J : SNPFit 2 1 Ω P
      (fun i => (![![1, 0], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) i 0)) :
    covariance (G 0) (G 0) P = 3 ∧ covariance (G 0) (G 1) P = 3 ∧
      covariance (G 1) (G 1) P = 7 := by
  have h := genomicSEM_factorModel_and_snpTests 2 2 1 1 2 (by decide) (by decide) Unit Ω P
    twoFactorChromosomeModel G F E hF hE hG hΦ hΘ hcross 0 (Function.Embedding.refl _)
    (by intro i; fin_cases i <;> simp [twoFactorChromosomeModel])
    (by intro hz; have h0 := congrFun hz 0; norm_num [twoFactorChromosomeModel] at h0) J
    J.marginalEffect (by intros; rfl)
  let Λ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
  let Γ : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![1]]
  have hsecond := h.2.1 1 Γ 1 ![1, 1]
    (by
      change (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) =
        fun f g => (∑ t : Fin 1, (∑ u : Fin 1, Γ f u *
          (1 : Matrix (Fin 1) (Fin 1) ℝ) u t) * Γ g t) +
          diagonal (![1, 1] : Fin 2 → ℝ) f g
      ext f g
      fin_cases f <;> fin_cases g <;> norm_num [Γ, Fin.sum_univ_one])
  change (fun i j => covariance (G i) (G j) P) =
    (fun i j => (∑ k : Fin 2, (∑ l : Fin 2, Λ i l *
      ((∑ t : Fin 1, (∑ u : Fin 1, Γ l u *
        (1 : Matrix (Fin 1) (Fin 1) ℝ) u t) * Γ k t) +
        diagonal (![1, 1] : Fin 2 → ℝ) l k)) * Λ j k) +
      diagonal (![1, 1] : Fin 2 → ℝ) i j) at hsecond
  have h00 := congrFun (congrFun hsecond 0) 0
  have h01 := congrFun (congrFun hsecond 0) 1
  have h11 := congrFun (congrFun hsecond 1) 1
  norm_num [Λ, Γ, Fin.sum_univ_one, Fin.sum_univ_two] at h00 h01 h11
  exact ⟨h00, h01, h11⟩

private abbrev SampleSpace := EuclideanSpace ℝ (Fin 3)

private noncomputable def sampleLaw : Measure SampleSpace := multivariateGaussian 0 1

private instance : IsProbabilityMeasure sampleLaw := by
  unfold sampleLaw
  infer_instance

private instance : IsGaussian sampleLaw := by
  unfold sampleLaw
  infer_instance

private theorem coordinate_memLp (i : Fin 3) :
    MemLp (fun x : SampleSpace => x i) 2 sampleLaw :=
  (IsGaussian.memLp_two_id (μ := sampleLaw)).continuousLinearMap_comp
    (EuclideanSpace.proj i : SampleSpace →L[ℝ] ℝ)

private theorem coordinate_covariance (i j : Fin 3) :
    covariance (fun x : SampleSpace => x i) (fun x : SampleSpace => x j) sampleLaw =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  exact covariance_eval_multivariateGaussian (μ := (0 : SampleSpace)) Matrix.PosSemidef.one i j

open scoped Classical in
private theorem gaussianClaims {p : ℕ} (l : Fin 2 → ℝ) (ind : Fin p ↪ Fin 2)
    (hind : ∀ i, l i ≠ 0 ↔ i ∈ Set.range ind) (hl : (fun i => l (ind i)) ≠ 0)
    (J : SNPFit p 1 SampleSpace sampleLaw (fun i => l (ind i))) :
    (∀ j, J.trueMarginalEffect j = J.trueFactorEffect j • (fun i => l (ind i)) →
      TendstoInDistribution (fun n ω => qSNP J j n ω) atTop id (fun _ => sampleLaw)
        (chiSquareNull (p - 1))) ∧
    (∀ j, J.trueMarginalEffect j = J.trueFactorEffect j • (fun i => l (ind i)) →
      J.trueFactorEffect j = 0 → TendstoInDistribution
        (fun (n : ℕ) ω => (n : ℝ) * J.factorEffect j n ω ^ 2 *
          ((fun i => l (ind i)) ⬝ᵥ ((J.samplingCovariance j)⁻¹ *ᵥ (fun i => l (ind i)))))
        atTop id (fun _ => sampleLaw) (chiSquareNull 1)) ∧
    (∀ j, (¬ ∃ β : ℝ, J.trueMarginalEffect j = β • (fun i => l (ind i))) →
      ∀ threshold : ℝ, Tendsto
        (fun n => sampleLaw.real {ω | flagsHeterogeneity J j n ω threshold}) atTop (𝓝 1)) := by
  have h := genomicSEM_factorModel_and_snpTests 2 1 1 1 p (by decide) (by decide)
    Unit SampleSpace sampleLaw
    (chromosomeModel l) (fun i x => l i * x 0 + x i.succ) (fun _ x => x 0) (fun i x => x i.succ)
    (fun _ => coordinate_memLp 0)
    (fun i => coordinate_memLp i.succ)
    (by intro i; apply ae_of_all; intro x
        simp only [chromosomeModel, Fin.sum_univ_one, Matrix.of_apply])
    (by intro f g; fin_cases f; fin_cases g; simpa [sampleLaw, chromosomeModel] using
      coordinate_covariance 0 0)
    (by
      intro i j
      have h := coordinate_covariance i.succ j.succ
      fin_cases i <;> fin_cases j <;> simpa [chromosomeModel, sampleLaw] using h)
    (by
      intro f i
      have h := coordinate_covariance 0 i.succ
      fin_cases i <;> simpa [sampleLaw] using h)
    0 ind (by simpa [chromosomeModel] using hind) hl J
    (fun j n ω i => if h : i ∈ Set.range ind then J.marginalEffect j n ω h.choose else 0)
    (by
      intro j n ω i
      split_ifs with h
      · exact congrArg (J.marginalEffect j n ω) (ind.injective h.choose_spec).symm
      · exact False.elim (h ⟨i, rfl⟩))
  exact h.2.2

/-- Two distinct indicator paths give one heterogeneity restriction under the
common-pathway effect `β • ![1, 2]`. -/
example (J : SNPFit 2 1 SampleSpace sampleLaw ![1, 2])
    (hnull : J.trueMarginalEffect 0 = J.trueFactorEffect 0 • ![1, 2]) :
    TendstoInDistribution (fun n ω => qSNP J 0 n ω) atTop id (fun _ => sampleLaw)
      (chiSquareNull 1) := by
  have h := gaussianClaims ![1, 2] (Function.Embedding.refl _) (by
    intro i; fin_cases i <;> simp) two_loadings_ne_zero J
  exact h.1 0 hnull

/-- Under zero common-pathway effect, the two-indicator Wald statistic has the chi-square(1)
null law. The identity sampling covariance makes the loading precision `1² + 2² = 5`. -/
example (J : SNPFit 2 1 SampleSpace sampleLaw ![1, 2])
    (hnull : J.trueMarginalEffect 0 = 0) (hzero : J.trueFactorEffect 0 = 0)
    (hV : J.samplingCovariance 0 = 1) :
    TendstoInDistribution (fun (n : ℕ) ω => 5 * (n : ℝ) * J.factorEffect 0 n ω ^ 2)
      atTop id (fun _ => sampleLaw) (chiSquareNull 1) := by
  have h := gaussianClaims ![1, 2] (Function.Embedding.refl _) (by
    intro i; fin_cases i <;> simp) two_loadings_ne_zero J
  have hw := h.2.1 0 (by simp [hnull, hzero]) hzero
  norm_num [hV, dotProduct, Fin.sum_univ_two] at hw
  simpa [mul_assoc, mul_left_comm, mul_comm] using hw

/-- The effect `![1, 0]` is outside the loading span of `![1, 2]`, so every fixed rejection
threshold is exceeded with probability tending to one. -/
example (J : SNPFit 2 1 SampleSpace sampleLaw ![1, 2])
    (halt : J.trueMarginalEffect 0 = ![1, 0]) (threshold : ℝ) :
    Tendsto (fun n => sampleLaw.real {ω | flagsHeterogeneity J 0 n ω threshold})
      atTop (𝓝 1) := by
  have h := gaussianClaims ![1, 2] (Function.Embedding.refl _) (by
    intro i; fin_cases i <;> simp) two_loadings_ne_zero J
  apply h.2.2 0 _ threshold
  rintro ⟨β, hβ⟩
  rw [halt] at hβ
  have h0 := congrFun hβ 0
  have h1 := congrFun hβ 1
  change 1 = β * 1 at h0
  change 0 = β * 2 at h1
  linarith

/-- A second trait with zero loading is omitted from the selected factor. Its one retained
indicator has the point-mass null law rather than `chiSquareMeasure 0`. -/
example (J : SNPFit 1 1 SampleSpace sampleLaw
      (fun i => (![1, 0] : Fin 2 → ℝ) (Fin.castLEEmb (by decide : 1 ≤ 2) i)))
    (hnull : J.trueMarginalEffect 0 = J.trueFactorEffect 0 •
      (fun i => (![1, 0] : Fin 2 → ℝ) (Fin.castLEEmb (by decide : 1 ≤ 2) i))) :
    TendstoInDistribution (fun n ω => qSNP J 0 n ω) atTop id (fun _ => sampleLaw)
      (chiSquareNull 0) := by
  let ind : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
  have hind : ∀ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i ≠ 0 ↔ i ∈ Set.range ind := by
    intro i
    fin_cases i
    · constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _; norm_num
    · constructor
      · intro h
        exact (h (by norm_num)).elim
      · rintro ⟨j, hj⟩
        have hnot : (0 : Fin 2) ≠ 1 := by decide
        have hj0 : ind j = 0 := by fin_cases j; rfl
        exact (hnot (hj0.symm.trans hj)).elim
  have hl : (fun i => (![1, 0] : Fin 2 → ℝ) (ind i)) ≠ 0 := by
    intro hz
    have h0 := congrFun hz 0
    norm_num [ind] at h0
  have h := gaussianClaims ![1, 0] ind hind hl J
  exact h.1 0 hnull

end DomainsTest.Biology.GenomicSEM
