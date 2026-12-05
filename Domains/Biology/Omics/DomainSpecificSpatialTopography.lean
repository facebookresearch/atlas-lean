/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Domain-specific spatial topography

At a measured location in a tissue slice, the same domain selects the response for every gene.
Each domain has its own continuously differentiable scalar coordinate, and a gene's response
there is affine in that coordinate. The differential formula below is for a single smooth
piece; no differentiation across boundaries or integration on disconnected sets is needed.

Source: U. Chitra, S. Dan, F. Krienen and B. J. Raphael, “GASTON-Mix: a unified model of spatial
gradients and domains using spatial mixture-of-experts”, *Bioinformatics* (2025), §2.3,
equations (4)–(8), <https://doi.org/10.1093/bioinformatics/btaf254>.
-/

@[expose] public section

namespace Biology.Omics.SpatialTopography

/-- An admissible model on a tissue slice. Membership supplies binary indicators on the plane;
exactly one is active on the tissue, with no constraint on the shapes of their level sets.
A domain's coordinate is shared across genes, but its slopes and intercepts need not be. -/
structure Model (tissue : Set (ℝ × ℝ)) (P G : ℕ) where
  /-- The set where the indicator for a domain is one. Only its trace on the tissue is used. -/
  region : Fin P → Set (ℝ × ℝ)
  /-- The indicators form a one-hot assignment on the tissue. -/
  oneHot : ∀ x ∈ tissue, ∃! p, x ∈ region p
  /-- One scalar isodepth on the plane per domain. -/
  depth : Fin P → ℝ × ℝ → ℝ
  /-- Each isodepth is continuously differentiable. -/
  depth_contDiff : ∀ p, ContDiff ℝ 1 (depth p)
  /-- Slope of a gene's affine response in the selected domain. -/
  slope : Fin P → Fin G → ℝ
  /-- Intercept of that response; it need not vanish. -/
  intercept : Fin P → Fin G → ℝ

variable {tissue : Set (ℝ × ℝ)} {P G N : ℕ}

/-- The model's binary indicators sum to one at every tissue point. -/
theorem Model.sum_indicator_one (m : Model tissue P G) (x : tissue) :
    ∑ p, (m.region p).indicator (fun _ => (1 : ℝ)) x = 1 := by
  classical
  obtain ⟨p, hp, h⟩ := m.oneHot x x.property
  rw [Finset.sum_eq_single p, Set.indicator_of_mem hp]
  · intro j _ hj
    exact Set.indicator_of_notMem (fun hj' => hj (h j hj')) _
  · simp

/-- The smooth expression piece before multiplication by the domain indicator (equation (6)). -/
def Model.piece (m : Model tissue P G) (p : Fin P) (g : Fin G) (x : ℝ × ℝ) : ℝ :=
  m.slope p g * m.depth p x + m.intercept p g

/-- Each expression piece is continuously differentiable regardless of the shape of its domain. -/
theorem Model.contDiff_piece (m : Model tissue P G) (p : Fin P) (g : Fin G) :
    ContDiff ℝ 1 (m.piece p g) :=
  (contDiff_const.mul (m.depth_contDiff p)).add contDiff_const

/-- The differential of a domain piece is a constant multiple of its isodepth differential
(equation (5), in covector form). -/
theorem Model.fderiv_piece (m : Model tissue P G) (p : Fin P) (g : Fin G) (x : ℝ × ℝ) :
    fderiv ℝ (m.piece p g) x = m.slope p g • fderiv ℝ (m.depth p) x := by
  exact ((((m.depth_contDiff p).differentiable_one x).hasFDerivAt.const_mul
    (m.slope p g)).add_const (m.intercept p g)).fderiv

/-- The tissue expression is the sum of the affine pieces restricted by their indicators
(equations (4) and (7)). -/
noncomputable def Model.expression (m : Model tissue P G) (g : Fin G) (x : tissue) : ℝ :=
  ∑ p, (m.region p).indicator (m.piece p g) x

/-- At a tissue point in domain `p`, precisely that domain's affine response survives. -/
theorem Model.expression_of_mem (m : Model tissue P G) (g : Fin G) (x : tissue) (p : Fin P)
    (hp : (x : ℝ × ℝ) ∈ m.region p) : m.expression g x = m.piece p g x := by
  classical
  obtain ⟨q, _, hq⟩ := m.oneHot x x.property
  unfold Model.expression
  rw [Finset.sum_eq_single p, Set.indicator_of_mem hp]
  · intro j _ hj
    exact Set.indicator_of_notMem (fun h => hj ((hq j h).trans (hq p hp).symm)) _
  · simp

/-- Finite observations: each row is a tissue location and each entry is a count there.
Locations may repeat; repeated observations remain separate factors of the likelihood. -/
structure Observations (tissue : Set (ℝ × ℝ)) (N G : ℕ) where
  /-- Location of each observation, constrained to lie on the tissue. -/
  spot : Fin N → tissue
  /-- Observed count for each location index and gene. -/
  count : Fin N → Fin G → ℕ

/-- The real likelihood, a product of conditional count probabilities. The conditional count
law is fixed for the comparison; it is not part of the fitted model. -/
noncomputable def Observations.likelihood (a : Observations tissue N G) (law : ℝ → PMF ℕ)
    (m : Model tissue P G) : ℝ :=
  ∏ g, ∏ i, ((law (m.expression g (a.spot i))) (a.count i g)).toReal

/-- The real likelihood is a product of probabilities and hence belongs to the unit interval. -/
theorem Observations.likelihood_mem_unitInterval (a : Observations tissue N G) (law : ℝ → PMF ℕ)
    (m : Model tissue P G) : a.likelihood law m ∈ Set.Icc 0 1 := by
  unfold Observations.likelihood
  constructor
  · exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  · apply Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    intro g _
    apply Finset.prod_le_one₀ (fun _ _ => ENNReal.toReal_nonneg)
    intro i _
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      ((law (m.expression g (a.spot i))).coe_le_one (a.count i g))

/-- Equation (8): sum the log mass of the observed count over genes and observation indices.
An impossible observation contributes negative infinity, not the totalized real `log 0`. -/
noncomputable def Observations.logLikelihood (a : Observations tissue N G) (law : ℝ → PMF ℕ)
    (m : Model tissue P G) : EReal :=
  ∑ g, ∑ i, ENNReal.log ((law (m.expression g (a.spot i))) (a.count i g))

private theorem log_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ENNReal) :
    ENNReal.log (∏ i ∈ s, f i) = ∑ i ∈ s, ENNReal.log (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ENNReal.log_mul_add, ih]

/-- Logging the product gives the sum in (8), including when a factor is zero. -/
theorem Observations.logLikelihood_eq_log (a : Observations tissue N G) (law : ℝ → PMF ℕ)
    (m : Model tissue P G) :
    a.logLikelihood law m = ENNReal.log (ENNReal.ofReal (a.likelihood law m)) := by
  unfold Observations.likelihood Observations.logLikelihood
  rw [ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg), log_finset_prod]
  congr 1
  funext g
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg), log_finset_prod]
  simp only [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- A solution of the domain-specific spatial topography problem: a choice of assignment,
coordinates, slopes and intercepts whose count likelihood is at least that of every admissible
choice for the same tissue, observations and count law. This does not assert attainment. -/
def IsMaximumLikelihood (a : Observations tissue N G) (law : ℝ → PMF ℕ)
    (m : Model tissue P G) : Prop :=
  IsMaxOn (a.likelihood law) Set.univ m

/-- The real-product and summed-log formulations select exactly the same models. -/
theorem isMaximumLikelihood_iff (a : Observations tissue N G) (law : ℝ → PMF ℕ)
    (m : Model tissue P G) : IsMaximumLikelihood a law m ↔
      ∀ other : Model tissue P G, a.logLikelihood law other ≤ a.logLikelihood law m := by
  rw [IsMaximumLikelihood, isMaxOn_univ_iff]
  apply forall_congr'
  intro other
  rw [a.logLikelihood_eq_log, a.logLikelihood_eq_log, ENNReal.log_le_log_iff]
  exact (ENNReal.ofReal_le_ofReal_iff (a.likelihood_mem_unitInterval law m).1).symm

end Biology.Omics.SpatialTopography
