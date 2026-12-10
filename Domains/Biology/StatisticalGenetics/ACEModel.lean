/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ACE variance-component model for twin and sibling data

In the ACE model the phenotype of a member $j$ of a family is $y_j = a A_j + c C + e E_j$:
$A_j$ is the additive genetic value, $C$ the environment shared by the family, $E_j$ the
nonshared environment, measurement error included, all standard normal, and the genetic values,
the shared environment and the nonshared environments are mutually independent. The genetic
values of two members have correlation $\rho$: $1$ for monozygotic twins and, under random
mating, $\frac12$ for dizygotic twins and full siblings. This module defines the model for a pair
of relatives (`IsACEModel`), computes the variances and the correlation of the phenotypes, and
identifies $a^2$, $c^2$ and $e^2$ from the correlations of monozygotic and dizygotic pairs.

## Main definitions

* `IsACEModel P ρ a c e A₁ A₂ C E₁ E₂ y₁ y₂`: the ACE model of a pair of relatives with genetic
  correlation $\rho$ and path coefficients $a$, $c$ and $e$, on a probability space with the
  measure $P$.

## Main results

* `aceModel_variance_covariance`: $\operatorname{Var}(a A_1) = a^2$,
  $\operatorname{Var}(c C) = c^2$, $\operatorname{Var}(e E_1) = e^2$,
  $\operatorname{Var} y_1 = \operatorname{Var} y_2 = a^2 + c^2 + e^2$,
  $\operatorname{Cov}(y_1, y_2) = \rho a^2 + c^2$, and the correlation of $y_1$ and $y_2$ is
  $(\rho a^2 + c^2)/(a^2 + c^2 + e^2)$.
* `aceModel_identification`: for a monozygotic and a dizygotic pair with the same coefficients and
  $a^2 + c^2 + e^2 = 1$, the correlations are $r_{MZ} = a^2 + c^2$ and
  $r_{DZ} = \frac12 a^2 + c^2$, so $a^2 = 2 (r_{MZ} - r_{DZ})$, $c^2 = 2 r_{DZ} - r_{MZ}$ and
  $e^2 = 1 - r_{MZ}$; the heritability $\operatorname{Var}(a A_1)/\operatorname{Var} y_1$ is
  $a^2$; the correlations lie in the cone $r_{MZ}/2 \le r_{DZ} \le r_{MZ}$, with $r_{MZ} \le 1$;
  and for $c = 0$ the heritability is $r_{MZ}$.

## Implementation notes

* The genetic correlation $\rho$ is a parameter of the model. That it is $1$ for monozygotic
  twins, who share both alleles at every locus, and $\frac12$ for dizygotic twins and full
  siblings, under random mating, is not derived here.
* Mutual independence of the genetic values $(A_1, A_2)$, the shared environment $C$ and the
  nonshared environments $(E_1, E_2)$ is stated as the independence of $(A_1, A_2)$ from
  $(C, E_1, E_2)$ and of $C$ from $(E_1, E_2)$, which is equivalent; the nonshared environments
  $E_1$ and $E_2$ are also independent. The model has no gene–environment correlation or
  interaction, and its shared environment enters both members alike, whatever their zygosity.
* The correlation of $y_1$ and $y_2$ is
  $\operatorname{Cov}(y_1, y_2)/\sqrt{\operatorname{Var} y_1 \operatorname{Var} y_2}$, a quotient
  with denominator $0$ being read as $0$.
* The proofs use only the variances and the covariances of the components, from their
  independence and their standard normal laws.
* The source fits the model by maximum likelihood and compares it with its AE and CE submodels
  by likelihood-ratio tests; these are not stated here.

## References

* L. Rietschel, F. Streit, G. Zhu, K. McAloney, J. Frank, B. Couvy-Duchesne, S. H. Witt,
  T. M. Binz et al., "Hair cortisol in twins: heritability and genetic overlap with
  psychological variables and stress-system genes", Scientific Reports 7 (2017), 15351,
  https://doi.org/10.1038/s41598-017-11852-3, read in its copy on PubMed Central (PMC5703444):
  Methods, "Twin correlations, heritability of HCC, and shared covariance with psychological
  variables".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.StatisticalGenetics.ACEModel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The ACE model of a pair of relatives.** Let $P$ be a probability measure, $\rho$, $a$, $c$
and $e$ real numbers, and $A_1$, $A_2$, $C$, $E_1$, $E_2$, $y_1$, $y_2$ real random variables.
For the two members $j = 1, 2$ of a family, $A_j$ is the additive genetic value, $C$ the
environment shared by the family and $E_j$ the nonshared environment, measurement error included.
The pair follows the ACE model with genetic correlation $\rho$ and path coefficients $a$, $c$
and $e$ if:

* $A_1$, $A_2$, $C$, $E_1$ and $E_2$ are standard normal;
* the covariance of $A_1$ and $A_2$ is $\rho$ ($1$ for monozygotic twins and, under random mating,
  $\frac12$ for dizygotic twins and full siblings);
* the genetic values $(A_1, A_2)$, the shared environment $C$ and the nonshared environments
  $(E_1, E_2)$ are mutually independent: $(A_1, A_2)$ is independent of $(C, E_1, E_2)$, and $C$
  is independent of $(E_1, E_2)$; and $E_1$ and $E_2$ are independent;
* the phenotypes are $y_j = a A_j + c C + e E_j$ for $j = 1, 2$.

Source: introduced here, for the ACE model of L. Rietschel et al., "Hair cortisol in twins:
heritability and genetic overlap with psychological variables and stress-system genes",
Scientific Reports 7 (2017), 15351, Methods, "Twin correlations, heritability of HCC, and shared
covariance with psychological variables", which partitions the variation of a trait into
additive genetic (A), shared environmental (C) and unique environmental (E) influences, the
shared environment being shared by twins regardless of zygosity and the unique environment
including measurement error. -/
structure IsACEModel (P : Measure Ω) (ρ a c e : ℝ) (A₁ A₂ C E₁ E₂ y₁ y₂ : Ω → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  hasLaw_A₁ : HasLaw A₁ (gaussianReal 0 1) P
  hasLaw_A₂ : HasLaw A₂ (gaussianReal 0 1) P
  hasLaw_C : HasLaw C (gaussianReal 0 1) P
  hasLaw_E₁ : HasLaw E₁ (gaussianReal 0 1) P
  hasLaw_E₂ : HasLaw E₂ (gaussianReal 0 1) P
  covariance_A : cov[A₁, A₂; P] = ρ
  indepFun_A : IndepFun (fun ω => (A₁ ω, A₂ ω)) (fun ω => (C ω, E₁ ω, E₂ ω)) P
  indepFun_C : IndepFun C (fun ω => (E₁ ω, E₂ ω)) P
  indepFun_E : IndepFun E₁ E₂ P
  y₁_eq : ∀ ω, y₁ ω = a * A₁ ω + c * C ω + e * E₁ ω
  y₂_eq : ∀ ω, y₂ ω = a * A₂ ω + c * C ω + e * E₂ ω

section Proofs

variable {P : Measure Ω} {ρ a c e : ℝ} {A₁ A₂ C E₁ E₂ y₁ y₂ : Ω → ℝ}

private lemma memLp_two {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) : MemLp X 2 P :=
  h.memLp (memLp_id_gaussianReal' 2 (by norm_num))

private lemma variance_one {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) : Var[X; P] = 1 := by
  rw [h.variance_eq, variance_id_gaussianReal, NNReal.coe_one]

/-- The covariance of a combination `a X₁ + c X₂ + e X₃` with `Z`. -/
private lemma covariance_lin_left [IsFiniteMeasure P] {X₁ X₂ X₃ Z : Ω → ℝ}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hX₃ : MemLp X₃ 2 P) (hZ : MemLp Z 2 P)
    (a c e : ℝ) :
    cov[fun ω => a * X₁ ω + c * X₂ ω + e * X₃ ω, Z; P] =
      a * cov[X₁, Z; P] + c * cov[X₂, Z; P] + e * cov[X₃, Z; P] := by
  have hx₁ := hX₁.const_mul a
  have hx₂ := hX₂.const_mul c
  have hx₃ := hX₃.const_mul e
  have hsplit : (fun ω => a * X₁ ω + c * X₂ ω + e * X₃ ω) =
      (fun ω => a * X₁ ω) + (fun ω => c * X₂ ω) + (fun ω => e * X₃ ω) := rfl
  rw [hsplit, covariance_add_left (hx₁.add hx₂) hx₃ hZ, covariance_add_left hx₁ hx₂ hZ,
    covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_left]

/-- The covariance of `Z` with a combination `a Y₁ + c Y₂ + e Y₃`. -/
private lemma covariance_lin_right [IsFiniteMeasure P] {Y₁ Y₂ Y₃ Z : Ω → ℝ}
    (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P) (hY₃ : MemLp Y₃ 2 P) (hZ : MemLp Z 2 P)
    (a c e : ℝ) :
    cov[Z, fun ω => a * Y₁ ω + c * Y₂ ω + e * Y₃ ω; P] =
      a * cov[Z, Y₁; P] + c * cov[Z, Y₂; P] + e * cov[Z, Y₃; P] := by
  rw [covariance_comm, covariance_lin_left hY₁ hY₂ hY₃ hZ, covariance_comm Y₁,
    covariance_comm Y₂, covariance_comm Y₃]

/-- The covariances of the components that their independence makes zero. -/
private lemma covariance_eq_zero (hM : IsACEModel P ρ a c e A₁ A₂ C E₁ E₂ y₁ y₂) :
    cov[A₁, C; P] = 0 ∧ cov[A₁, E₁; P] = 0 ∧ cov[A₁, E₂; P] = 0 ∧ cov[A₂, C; P] = 0 ∧
      cov[A₂, E₁; P] = 0 ∧ cov[A₂, E₂; P] = 0 ∧ cov[C, E₁; P] = 0 ∧ cov[C, E₂; P] = 0 ∧
      cov[E₁, E₂; P] = 0 := by
  have hA₁ := memLp_two hM.hasLaw_A₁
  have hA₂ := memLp_two hM.hasLaw_A₂
  have hC := memLp_two hM.hasLaw_C
  have hE₁ := memLp_two hM.hasLaw_E₁
  have hE₂ := memLp_two hM.hasLaw_E₂
  have h1 : IndepFun A₁ C P := hM.indepFun_A.comp measurable_fst measurable_fst
  have h2 : IndepFun A₁ E₁ P := hM.indepFun_A.comp measurable_fst measurable_snd.fst
  have h3 : IndepFun A₁ E₂ P := hM.indepFun_A.comp measurable_fst measurable_snd.snd
  have h4 : IndepFun A₂ C P := hM.indepFun_A.comp measurable_snd measurable_fst
  have h5 : IndepFun A₂ E₁ P := hM.indepFun_A.comp measurable_snd measurable_snd.fst
  have h6 : IndepFun A₂ E₂ P := hM.indepFun_A.comp measurable_snd measurable_snd.snd
  have h7 : IndepFun C E₁ P := hM.indepFun_C.comp measurable_id measurable_fst
  have h8 : IndepFun C E₂ P := hM.indepFun_C.comp measurable_id measurable_snd
  exact ⟨h1.covariance_eq_zero hA₁ hC, h2.covariance_eq_zero hA₁ hE₁,
    h3.covariance_eq_zero hA₁ hE₂, h4.covariance_eq_zero hA₂ hC, h5.covariance_eq_zero hA₂ hE₁,
    h6.covariance_eq_zero hA₂ hE₂, h7.covariance_eq_zero hC hE₁, h8.covariance_eq_zero hC hE₂,
    hM.indepFun_E.covariance_eq_zero hE₁ hE₂⟩

end Proofs

variable {P : Measure Ω} {ρ a c e : ℝ} {A₁ A₂ C E₁ E₂ y₁ y₂ : Ω → ℝ}

/-- **Variances and correlation in the ACE model.** Let a pair of relatives follow the ACE model
(`IsACEModel`) with genetic correlation $\rho$ and real path coefficients $a$, $c$ and $e$: the
additive genetic values $A_1$, $A_2$, the shared environment $C$ and the nonshared environments
$E_1$, $E_2$ are standard normal, $A_1$ and $A_2$ have covariance $\rho$, the genetic values, the
shared environment and the nonshared environments are mutually independent, $E_1$ and $E_2$ are
independent, and the phenotypes are $y_j = a A_j + c C + e E_j$. Then

* the three parts of $y_1$ have variances $\operatorname{Var}(a A_1) = a^2$,
  $\operatorname{Var}(c C) = c^2$ and $\operatorname{Var}(e E_1) = e^2$, and
  $\operatorname{Var} y_1 = \operatorname{Var} y_2 = a^2 + c^2 + e^2$;
* $\operatorname{Cov}(y_1, y_2) = \rho a^2 + c^2$;
* the correlation of the phenotypes is
  $\operatorname{Cov}(y_1, y_2)/\sqrt{\operatorname{Var} y_1 \operatorname{Var} y_2} =
  (\rho a^2 + c^2)/(a^2 + c^2 + e^2)$, a quotient with denominator $0$ being read as $0$, so
  that both sides are $0$ when $a = c = e = 0$.

For a monozygotic pair, $\rho = 1$, the correlation is $(a^2 + c^2)/(a^2 + c^2 + e^2)$, and for a
dizygotic pair or full siblings under random mating, $\rho = \frac12$, it is
$(\frac12 a^2 + c^2)/(a^2 + c^2 + e^2)$; for a phenotype of variance $1$, $a^2 + c^2 + e^2 = 1$,
these are $a^2 + c^2$ and $\frac12 a^2 + c^2$.

Source: L. Rietschel et al., Scientific Reports 7 (2017), 15351, Methods, "Twin correlations,
heritability of HCC, and shared covariance with psychological variables", for the model; the
variances and the correlation are derived here. -/
theorem aceModel_variance_covariance (hM : IsACEModel P ρ a c e A₁ A₂ C E₁ E₂ y₁ y₂) :
    Var[fun ω => a * A₁ ω; P] = a ^ 2 ∧ Var[fun ω => c * C ω; P] = c ^ 2 ∧
      Var[fun ω => e * E₁ ω; P] = e ^ 2 ∧
      Var[y₁; P] = a ^ 2 + c ^ 2 + e ^ 2 ∧ Var[y₂; P] = a ^ 2 + c ^ 2 + e ^ 2 ∧
      cov[y₁, y₂; P] = ρ * a ^ 2 + c ^ 2 ∧
      cov[y₁, y₂; P] / Real.sqrt (Var[y₁; P] * Var[y₂; P]) =
        (ρ * a ^ 2 + c ^ 2) / (a ^ 2 + c ^ 2 + e ^ 2) := by
  have := hM.isProbabilityMeasure
  have hA₁ := memLp_two hM.hasLaw_A₁
  have hA₂ := memLp_two hM.hasLaw_A₂
  have hC := memLp_two hM.hasLaw_C
  have hE₁ := memLp_two hM.hasLaw_E₁
  have hE₂ := memLp_two hM.hasLaw_E₂
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := covariance_eq_zero hM
  have vA₁ := variance_one hM.hasLaw_A₁
  have vA₂ := variance_one hM.hasLaw_A₂
  have vC := variance_one hM.hasLaw_C
  have vE₁ := variance_one hM.hasLaw_E₁
  have vE₂ := variance_one hM.hasLaw_E₂
  have sA₁ : cov[A₁, A₁; P] = 1 := by rw [covariance_self hA₁.aemeasurable, vA₁]
  have sA₂ : cov[A₂, A₂; P] = 1 := by rw [covariance_self hA₂.aemeasurable, vA₂]
  have sC : cov[C, C; P] = 1 := by rw [covariance_self hC.aemeasurable, vC]
  have sE₁ : cov[E₁, E₁; P] = 1 := by rw [covariance_self hE₁.aemeasurable, vE₁]
  have sE₂ : cov[E₂, E₂; P] = 1 := by rw [covariance_self hE₂.aemeasurable, vE₂]
  have hy₁ : y₁ = fun ω => a * A₁ ω + c * C ω + e * E₁ ω := funext hM.y₁_eq
  have hy₂ : y₂ = fun ω => a * A₂ ω + c * C ω + e * E₂ ω := funext hM.y₂_eq
  have hm₁ : MemLp y₁ 2 P := by
    rw [hy₁]
    exact ((hA₁.const_mul a).add (hC.const_mul c)).add (hE₁.const_mul e)
  have hm₂ : MemLp y₂ 2 P := by
    rw [hy₂]
    exact ((hA₂.const_mul a).add (hC.const_mul c)).add (hE₂.const_mul e)
  have cyy : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → ℝ}, MemLp X₁ 2 P → MemLp X₂ 2 P → MemLp X₃ 2 P →
      MemLp Y₁ 2 P → MemLp Y₂ 2 P → MemLp Y₃ 2 P →
      cov[fun ω => a * X₁ ω + c * X₂ ω + e * X₃ ω,
        fun ω => a * Y₁ ω + c * Y₂ ω + e * Y₃ ω; P] =
        a * (a * cov[X₁, Y₁; P] + c * cov[X₁, Y₂; P] + e * cov[X₁, Y₃; P]) +
        c * (a * cov[X₂, Y₁; P] + c * cov[X₂, Y₂; P] + e * cov[X₂, Y₃; P]) +
        e * (a * cov[X₃, Y₁; P] + c * cov[X₃, Y₂; P] + e * cov[X₃, Y₃; P]) := by
    intro X₁ X₂ X₃ Y₁ Y₂ Y₃ hX₁ hX₂ hX₃ hY₁ hY₂ hY₃
    have hY : MemLp (fun ω => a * Y₁ ω + c * Y₂ ω + e * Y₃ ω) 2 P :=
      ((hY₁.const_mul a).add (hY₂.const_mul c)).add (hY₃.const_mul e)
    rw [covariance_lin_left hX₁ hX₂ hX₃ hY, covariance_lin_right hY₁ hY₂ hY₃ hX₁,
      covariance_lin_right hY₁ hY₂ hY₃ hX₂, covariance_lin_right hY₁ hY₂ hY₃ hX₃]
  have v₁ : Var[y₁; P] = a ^ 2 + c ^ 2 + e ^ 2 := by
    rw [← covariance_self hm₁.aemeasurable, hy₁, cyy hA₁ hC hE₁ hA₁ hC hE₁, covariance_comm C A₁,
      covariance_comm E₁ A₁, covariance_comm E₁ C, h1, h2, h7, sA₁, sC, sE₁]
    ring
  have v₂ : Var[y₂; P] = a ^ 2 + c ^ 2 + e ^ 2 := by
    rw [← covariance_self hm₂.aemeasurable, hy₂, cyy hA₂ hC hE₂ hA₂ hC hE₂, covariance_comm C A₂,
      covariance_comm E₂ A₂, covariance_comm E₂ C, h4, h6, h8, sA₂, sC, sE₂]
    ring
  have c₁₂ : cov[y₁, y₂; P] = ρ * a ^ 2 + c ^ 2 := by
    rw [hy₁, hy₂, cyy hA₁ hC hE₁ hA₂ hC hE₂, hM.covariance_A, covariance_comm C A₂,
      covariance_comm E₁ A₂, covariance_comm E₁ C, h1, h3, h4, h5, h7, h8, h9, sC]
    ring
  refine ⟨?_, ?_, ?_, v₁, v₂, c₁₂, ?_⟩
  · rw [variance_const_mul, vA₁, mul_one]
  · rw [variance_const_mul, vC, mul_one]
  · rw [variance_const_mul, vE₁, mul_one]
  · rw [c₁₂, v₁, v₂, Real.sqrt_mul_self (by positivity)]

/-- **Identification of the ACE model from twin correlations.** Let a monozygotic pair and a
dizygotic pair (or full siblings) follow the ACE model (`IsACEModel`) with the same real path
coefficients $a$, $c$ and $e$ and with genetic correlations $1$ and $\frac12$ (the latter under
random mating), possibly on different probability spaces, and let the phenotypic variance be
$1$: $a^2 + c^2 + e^2 = 1$. Let $r_{MZ}$ and $r_{DZ}$ be the correlations
$\operatorname{Cov}(y_1, y_2)/\sqrt{\operatorname{Var} y_1 \operatorname{Var} y_2}$ of the
phenotypes of the monozygotic and of the dizygotic pair. Then

* $r_{MZ} = a^2 + c^2$ and $r_{DZ} = \frac12 a^2 + c^2$;
* $a^2 = 2 (r_{MZ} - r_{DZ})$, $c^2 = 2 r_{DZ} - r_{MZ}$ and $e^2 = 1 - r_{MZ}$;
* the narrow-sense heritability $\operatorname{Var}(a A_1)/\operatorname{Var} y_1$, the share of
  the phenotypic variance due to the additive genetic value, is $a^2$ in both pairs;
* the correlations lie in the cone $r_{MZ}/2 \le r_{DZ} \le r_{MZ}$, and $r_{MZ} \le 1$;
* in the AE submodel, $c = 0$, the heritability $a^2$ is $r_{MZ}$.

Source: L. Rietschel et al., Scientific Reports 7 (2017), 15351, Methods, "Twin correlations,
heritability of HCC, and shared covariance with psychological variables", for the model and its
AE submodel; the identification and the cone are derived here. -/
theorem aceModel_identification {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {A₁' A₂' C' E₁' E₂' y₁' y₂' : Ω' → ℝ}
    (hMZ : IsACEModel P 1 a c e A₁ A₂ C E₁ E₂ y₁ y₂)
    (hDZ : IsACEModel Q (1 / 2) a c e A₁' A₂' C' E₁' E₂' y₁' y₂')
    (h1 : a ^ 2 + c ^ 2 + e ^ 2 = 1) :
    let rMZ := cov[y₁, y₂; P] / Real.sqrt (Var[y₁; P] * Var[y₂; P])
    let rDZ := cov[y₁', y₂'; Q] / Real.sqrt (Var[y₁'; Q] * Var[y₂'; Q])
    rMZ = a ^ 2 + c ^ 2 ∧ rDZ = a ^ 2 / 2 + c ^ 2 ∧
      a ^ 2 = 2 * (rMZ - rDZ) ∧ c ^ 2 = 2 * rDZ - rMZ ∧ e ^ 2 = 1 - rMZ ∧
      Var[fun ω => a * A₁ ω; P] / Var[y₁; P] = a ^ 2 ∧
      Var[fun ω => a * A₁' ω; Q] / Var[y₁'; Q] = a ^ 2 ∧
      rMZ / 2 ≤ rDZ ∧ rDZ ≤ rMZ ∧ rMZ ≤ 1 ∧ (c = 0 → a ^ 2 = rMZ) := by
  intro rMZ rDZ
  obtain ⟨vaP, -, -, vyP, -, -, rP⟩ := aceModel_variance_covariance hMZ
  obtain ⟨vaQ, -, -, vyQ, -, -, rQ⟩ := aceModel_variance_covariance hDZ
  have hMZ' : rMZ = a ^ 2 + c ^ 2 := by
    change cov[y₁, y₂; P] / Real.sqrt (Var[y₁; P] * Var[y₂; P]) = _
    rw [rP, h1, one_mul, div_one]
  have hDZ' : rDZ = a ^ 2 / 2 + c ^ 2 := by
    change cov[y₁', y₂'; Q] / Real.sqrt (Var[y₁'; Q] * Var[y₂'; Q]) = _
    rw [rQ, h1, div_one]
    ring
  have ha := sq_nonneg a
  have hc := sq_nonneg c
  have he := sq_nonneg e
  refine ⟨hMZ', hDZ', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hc0 => ?_⟩
  · rw [hMZ', hDZ']
    ring
  · rw [hMZ', hDZ']
    ring
  · rw [hMZ']
    linarith
  · rw [vaP, vyP, h1, div_one]
  · rw [vaQ, vyQ, h1, div_one]
  · rw [hMZ', hDZ']
    linarith
  · rw [hMZ', hDZ']
    linarith
  · rw [hMZ']
    linarith
  · rw [hMZ', hc0]
    ring

end Domains.Biology.StatisticalGenetics.ACEModel
