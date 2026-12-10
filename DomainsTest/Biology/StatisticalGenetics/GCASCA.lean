/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GCASCA

/-! Concrete `Fin 2 × Fin 2` checks of the GCA–SCA mixed model. -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open WantedExt.Biology.GCASCAWanted

namespace DomainsTest.Biology.GCASCA

/-- The GCA–SCA model on two F lines and two D lines with variances one, two and three:
hybrid-value decomposition, pairwise independence, Gaussian marginals, the four covariance
cases, genetic variance, SCA residual and share, heritability, and the population
refinement with variances four, five and six. -/
theorem gca_sca_fin2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σE2 : Fin 2 → NNReal) (environment : Fin 4 → Fin 2) (hybrid : Fin 4 → Fin 2 × Fin 2)
    (γ : Ω → EuclideanSpace ℝ (GeneticEffect (Fin 2) (Fin 2)))
    (ε : Ω → EuclideanSpace ℝ (Fin 4))
    (hγ : Measurable γ) (hε : Measurable ε) (hind : IndepFun γ ε P)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance 1 2 3)))
    (hεlaw : P.map ε = multivariateGaussian 0 (diagonal (fun i => (σE2 (environment i) : ℝ))))
    (μ : ℝ) (envEffect : Fin 2 → ℝ) (spatial : Fin 4 → Ω → ℝ)
    (γstar : Ω → EuclideanSpace ℝ (GeneticEffect (Fin 2) (Fin 2)))
    (hγstar : Measurable γstar) (hindstar : IndepFun γstar ε P)
    (hγstarlaw : P.map γstar = multivariateGaussian 0 (diagonal (effectVariance 4 5 6))) :
    (∀ ω, hybridValue γ (0, 0) ω = (γ ω).ofLp (.inl 0) + (γ ω).ofLp (.inr (.inl 0)) +
      (γ ω).ofLp (.inr (.inr (0, 0)))) ∧
    IndepFun (fun ω => (γ ω).ofLp (.inl 0)) (fun ω => (γ ω).ofLp (.inr (.inr (0, 1)))) P ∧
    IndepFun (fun ω => (γ ω).ofLp (.inl 0)) (fun ω => (ε ω).ofLp 0) P ∧
    (P.map (fun ω => (γ ω).ofLp (.inl 0)) = gaussianReal 0 1) ∧
    (P.map (fun ω => (γ ω).ofLp (.inr (.inl 1))) = gaussianReal 0 2) ∧
    (P.map (fun ω => (γ ω).ofLp (.inr (.inr (0, 1)))) = gaussianReal 0 3) ∧
    (P.map (fun ω => (ε ω).ofLp 2) = gaussianReal 0 (σE2 (environment 2))) ∧
    (cov[fun ω => hybridValue γ (0, 0) ω, fun ω => hybridValue γ (0, 1) ω; P] =
      ((1 : NNReal) : ℝ)) ∧
    (cov[fun ω => hybridValue γ (0, 0) ω, fun ω => hybridValue γ (1, 0) ω; P] =
      ((2 : NNReal) : ℝ)) ∧
    (cov[fun ω => hybridValue γ (0, 0) ω, fun ω => hybridValue γ (1, 1) ω; P] = 0) ∧
    (cov[fun ω => hybridValue γ (1, 1) ω, fun ω => hybridValue γ (1, 1) ω; P] =
      ((1 : NNReal) : ℝ) + ((2 : NNReal) : ℝ) + ((3 : NNReal) : ℝ)) ∧
    (Var[fun ω => hybridValue γ (1, 0) ω; P] =
      ((1 : NNReal) : ℝ) + ((2 : NNReal) : ℝ) + ((3 : NNReal) : ℝ)) ∧
    (Var[fun ω => hybridValue γ (0, 1) ω -
      ((γ ω).ofLp (.inl 0) + (γ ω).ofLp (.inr (.inl 1))); P] = ((3 : NNReal) : ℝ)) ∧
    (Var[fun ω => hybridValue γ (0, 1) ω -
        ((γ ω).ofLp (.inl 0) + (γ ω).ofLp (.inr (.inl 1))); P] /
        Var[fun ω => hybridValue γ (0, 1) ω; P] =
      ((3 : NNReal) : ℝ) / (((1 : NNReal) : ℝ) + ((2 : NNReal) : ℝ) + ((3 : NNReal) : ℝ))) ∧
    (∀ residualVariance averagePlots : ℝ, 0 ≤ residualVariance → 0 < averagePlots →
      meanHeritability (Var[fun ω => hybridValue γ (0, 0) ω; P]) residualVariance averagePlots =
        (((1 : NNReal) : ℝ) + ((2 : NNReal) : ℝ) + ((3 : NNReal) : ℝ)) /
          ((((1 : NNReal) : ℝ) + ((2 : NNReal) : ℝ) + ((3 : NNReal) : ℝ)) +
            residualVariance / averagePlots)) ∧
    (∀ ω, (1 : ℝ) + 2 + 3 + hybridValue γstar (0, 0) ω = 1 + 2 + 3 +
      (γstar ω).ofLp (.inl 0) + (γstar ω).ofLp (.inr (.inl 0)) +
      (γstar ω).ofLp (.inr (.inr (0, 0)))) ∧
    (Var[fun ω => (1 : ℝ) + 2 + 3 + hybridValue γstar (1, 0) ω; P] =
      ((4 : NNReal) : ℝ) + ((5 : NNReal) : ℝ) + ((6 : NNReal) : ℝ)) ∧
    (cov[fun ω => (1 : ℝ) + 2 + 3 + hybridValue γstar (0, 0) ω,
      fun ω => (1 : ℝ) + 2 + 3 + hybridValue γstar (0, 1) ω; P] = ((4 : NNReal) : ℝ)) ∧
    (P.map (fun ω => (γstar ω).ofLp (.inl 1)) = gaussianReal 0 4) := by
  obtain ⟨hdecomp, -, hindep, hmF, hmD, hmS, hmε, hcov, hF, hD, hvar, hres, hratio, hher, href⟩ :=
    gca_sca_mixed_model P 1 2 3 σE2 environment hybrid γ ε hγ hε hind hγlaw hεlaw μ envEffect
      spatial
  obtain ⟨hdecompS, -, hmFS, -, -, hcovS, hvarS⟩ :=
    href (Fin 2) (Fin 2) id id (fun _ => 1) (fun _ => 2) (fun _ _ => 3) 4 5 6 γstar hγstar
      hindstar hγstarlaw
  have hpos : (0 : ℝ) < ((1 : NNReal) : ℝ) + ((2 : NNReal) : ℝ) + ((3 : NNReal) : ℝ) := by
    have h1 : (0 : ℝ) < ((1 : NNReal) : ℝ) := by exact_mod_cast zero_lt_one
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 (NNReal.coe_nonneg _))
      (NNReal.coe_nonneg _)
  refine ⟨fun ω => hdecomp (0, 0) ω, ?_, ?_, hmF 0, hmD 1, hmS (0, 1), hmε 2, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmFS 1⟩
  · exact hindep.indepFun (by decide :
      (.inl (.inl 0) : GeneticEffect (Fin 2) (Fin 2) ⊕ Fin 4) ≠ .inl (.inr (.inr (0, 1))))
  · exact hindep.indepFun (by decide :
      (.inl (.inl 0) : GeneticEffect (Fin 2) (Fin 2) ⊕ Fin 4) ≠ .inr 0)
  · exact hF 0 0 1 (by decide)
  · exact hD 0 1 0 (by decide)
  · have e1 : cov[fun ω => hybridValue γ (0, 0) ω, fun ω => hybridValue γ (1, 1) ω; P] =
        hybridCovariance (F := Fin 2) (D := Fin 2) 1 2 3 (0, 0) (1, 1) :=
      (hcov (0, 0) (1, 1)).1
    rw [e1, (hcov (0, 0) (1, 1)).2]
    change (if (0 : Fin 2) = 1 then ((1 : NNReal) : ℝ) else 0) +
        (if (0 : Fin 2) = 1 then ((2 : NNReal) : ℝ) else 0) +
        (if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1 then ((3 : NNReal) : ℝ) else 0) = 0
    simp only [ite_eq_right (by decide : ¬((0 : Fin 2) = 1)),
      ite_eq_right (by decide : ¬((0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1)), add_zero]
  · have e1 : cov[fun ω => hybridValue γ (1, 1) ω, fun ω => hybridValue γ (1, 1) ω; P] =
        hybridCovariance (F := Fin 2) (D := Fin 2) 1 2 3 (1, 1) (1, 1) :=
      (hcov (1, 1) (1, 1)).1
    rw [e1, (hcov (1, 1) (1, 1)).2]
    change (if (1 : Fin 2) = 1 then ((1 : NNReal) : ℝ) else 0) +
        (if (1 : Fin 2) = 1 then ((2 : NNReal) : ℝ) else 0) +
        (if (1 : Fin 2) = 1 ∧ (1 : Fin 2) = 1 then ((3 : NNReal) : ℝ) else 0) =
        ((1 : NNReal) : ℝ) + ((2 : NNReal) : ℝ) + ((3 : NNReal) : ℝ)
    simp only [true_and, ite_true]
  · exact hvar (1, 0)
  · exact hres (0, 1)
  · exact hratio hpos (0, 1)
  · intro rv ap h1 h2
    exact hher rv ap h1 h2 hpos (0, 0)
  · intro ω
    exact hdecompS (0, 0) ω
  · exact hvarS (1, 0)
  · have e1 : cov[fun ω => (1 : ℝ) + 2 + 3 + hybridValue γstar (0, 0) ω,
          fun ω => (1 : ℝ) + 2 + 3 + hybridValue γstar (0, 1) ω; P] =
        hybridCovariance (F := Fin 2) (D := Fin 2) 4 5 6 (0, 0) (0, 1) :=
      (hcovS (0, 0) (0, 1)).1
    rw [e1, (hcovS (0, 0) (0, 1)).2]
    change (if (0 : Fin 2) = 0 then ((4 : NNReal) : ℝ) else 0) +
        (if (0 : Fin 2) = 1 then ((5 : NNReal) : ℝ) else 0) +
        (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then ((6 : NNReal) : ℝ) else 0) =
        ((4 : NNReal) : ℝ)
    simp only [true_and, ite_true, ite_eq_right (by decide : ¬((0 : Fin 2) = 1)), add_zero]

end DomainsTest.Biology.GCASCA
