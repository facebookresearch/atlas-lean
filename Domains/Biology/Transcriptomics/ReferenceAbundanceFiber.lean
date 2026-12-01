/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Analysis.Convex.Basic
public import MathlibExt.Combinatorics.Graph.ArcNetworkWalk
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.Probability.ProbabilityMassFunction.MapBind
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Abundance fibers of a fixed reference transcriptome

Zheng, Ma and Kingsford, *Deriving ranges of optimal estimated transcript expression due to
nonidentifiability* (2022), §§2.1–2.2, <https://doi.org/10.1089/cmb.2021.0444>.

For a finite panel of distinct source-to-sink paths, record which contain each specified phasing
path as a contiguous block. On nonnegative unit-sum transcript weights, equal totals on finitely
many such rows give equal fragment laws **if** the normalized conditional emissions factor through
the incidence matrix with shared nonnegative coefficients. Compatible support alone is not enough.
Each coordinate range within one such simplex fiber is an attained interval, not a sampling
confidence interval or a claim about all maximizers of a finite-data likelihood.
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.ReferenceAbundanceFiber

open MathlibExt.Combinatorics.Graph.ArcNetwork Set Matrix
open scoped ENNReal

/-- Fixed distinct reference paths and nonempty phasing paths in one arc-labelled network.
A strictly increasing vertex rank along arcs certifies acyclicity. A phasing path need not occur
in the reference panel. The endpoints of all transcript paths are the same designated start and
finish. The path and pattern indices are restricted to finite types where sums are taken. -/
structure Panel (V E J I : Type*) where
  /-- Initial vertex of a junction. -/
  tail : E → V
  /-- Final vertex of a junction. -/
  head : E → V
  /-- Common start of the reference paths. -/
  start : V
  /-- Common finish of the reference paths. -/
  finish : V
  /-- The splice-graph source and sink are distinct. -/
  endpoints_ne : start ≠ finish
  /-- No junction enters the designated source. -/
  source : ∀ e, head e ≠ start
  /-- No junction leaves the designated sink. -/
  sink : ∀ e, tail e ≠ finish
  /-- Junction order is compatible with a strictly increasing vertex rank. -/
  forward : ∃ rank : V → ℕ, ∀ e, rank (tail e) < rank (head e)
  /-- Ordered junctions of each fixed reference transcript. -/
  path : J → List E
  /-- The listed junctions connect the designated endpoints. -/
  valid : ∀ j, IsArcWalk tail head start finish (path j)
  /-- Different transcript indices name distinct paths. -/
  distinct : Function.Injective path
  /-- Ordered blocks of junctions used as phasing rows. -/
  pattern : I → List E
  /-- Each phasing row is nonempty and is itself a contiguous walk in the network. -/
  phasing : ∀ i, pattern i ≠ [] ∧ ∃ u v, IsArcWalk tail head u v (pattern i)

variable {V E J I Z : Type*}

/-- The binary incidence of an ordered phasing path in a fixed reference transcript: one
exactly for a contiguous occurrence, irrespective of the number of occurrences. -/
def incidence [DecidableEq E] (P : Panel V E J I) : Matrix I J ℝ :=
  fun i j ↦ if (P.pattern i).IsInfix (P.path j) then 1 else 0

variable [Fintype J]

/-- Draw a transcript with its nonnegative unit-sum weight in the finite reference panel,
then draw a fragment from that transcript's conditional probability mass function `K`. -/
noncomputable def fragmentLaw (K : J → PMF Z) (c : Convexity.StdSimplex ℝ J) : PMF Z :=
  (PMF.ofFintype (fun j ↦ ENNReal.ofReal (c.weights j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ c.weights_nonneg j), c.total_of_fintype]
    exact ENNReal.ofReal_one)).bind K

/-- For nonnegative unit-sum weights on finitely many transcripts and normalized conditional
fragment laws, each mass of the two-stage draw is the corresponding matrix-vector entry. -/
theorem fragmentLaw_mass (K : J → PMF Z) (c : Convexity.StdSimplex ℝ J) (z : Z) :
    ((fragmentLaw K c) z).toReal =
      ((fun q j ↦ (K j q).toReal : Matrix Z J ℝ) *ᵥ c.weights) z := by
  rw [fragmentLaw, PMF.toReal_bind_apply_of_fintype]
  simp only [PMF.ofFintype_apply, ENNReal.toReal_ofReal (c.weights_nonneg _), Matrix.mulVec,
    dotProduct, mul_comm]

open Convexity

/-- A normalized conditional fragment law admits shared, nonnegative contributions from the
specified phasing paths when its entire real mass matrix is their product with binary incidence.
The coefficients are shared across transcripts, not merely zero on incompatible transcripts. -/
def FactorsThrough [Fintype I] [DecidableEq E] (K : J → PMF Z) (P : Panel V E J I) : Prop :=
  ∃ φ : Matrix Z I ℝ, (∀ z i, 0 ≤ φ z i) ∧
    (fun z j ↦ (K j z).toReal : Matrix Z J ℝ) = φ * incidence P

/-- For finite reference and phasing panels, if normalized conditional fragment probabilities
factor through the path incidence with nonnegative coefficients, equal phasing totals for two
nonnegative unit-sum transcript weights imply equality of the entire fragment laws. -/
theorem fragmentLaw_eq_of_totals_eq [Fintype I] [DecidableEq E] (P : Panel V E J I)
    {K : J → PMF Z} (hK : FactorsThrough K P) {c d : StdSimplex ℝ J}
    (h : incidence P *ᵥ c.weights = incidence P *ᵥ d.weights) :
    fragmentLaw K c = fragmentLaw K d := by
  obtain ⟨φ, _, hφ⟩ := hK
  apply PMF.ext
  intro z
  have hm : ((fragmentLaw K c) z).toReal = ((fragmentLaw K d) z).toReal := by
    rw [fragmentLaw_mass, fragmentLaw_mass, hφ, ← mulVec_mulVec, ← mulVec_mulVec, h]
  simpa only [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] using congrArg ENNReal.ofReal hm

/-- Likelihood of the observed finite ordered list of independent fragments, conditional on
nonnegative unit-sum transcript weights and normalized conditional fragment laws. Repeated
observations each contribute a factor; the empty observation has likelihood one. -/
noncomputable def likelihood (K : J → PMF Z) (reads : List Z) (c : StdSimplex ℝ J) : ℝ :=
  (reads.map fun z ↦ ((fragmentLaw K c) z).toReal).prod

open MeasureTheory in
/-- For nonnegative unit-sum weights on finite reference transcripts, normalized conditional
fragment emissions, and measurable singleton outcomes, the likelihood is the actual singleton
mass of the observed tuple under independent draws from the mixture law. -/
theorem likelihood_eq_product_measure [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (K : J → PMF Z) (reads : List Z) (c : StdSimplex ℝ J) :
    likelihood K reads c =
      ((Measure.pi fun _ : Fin reads.length ↦ (fragmentLaw K c).toMeasure) {reads.get}).toReal := by
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact (Fin.prod_univ_fun_getElem reads _).symm

/-- On a finite reference and phasing panel with normalized, nonnegatively factored fragment
emissions, equal incidence totals for nonnegative unit-sum weights give the same likelihood
for every finite ordered list of independent observations, including repeats and the empty list. -/
theorem likelihood_eq_of_totals_eq [Fintype I] [DecidableEq E] (P : Panel V E J I)
    {K : J → PMF Z} (hK : FactorsThrough K P) (reads : List Z) {c d : StdSimplex ℝ J}
    (h : incidence P *ᵥ c.weights = incidence P *ᵥ d.weights) :
    likelihood K reads c = likelihood K reads d := by
  simp only [likelihood, fragmentLaw_eq_of_totals_eq P hK h]

/-- The fiber through nonnegative unit-sum transcript weights is the finite standard simplex
in coordinate space intersected with the equality constraints on all contiguous-pattern totals. -/
def fiber [DecidableEq E] (P : Panel V E J I) (c : StdSimplex ℝ J) : Set (J → ℝ) :=
  range (fun t : StdSimplex ℝ J ↦ (t.weights : J → ℝ)) ∩
    (incidence P).mulVec ⁻¹' {incidence P *ᵥ c.weights}

/-- Every finite reference-panel fiber through nonnegative unit-sum weights contains its anchor. -/
theorem weights_mem_fiber [DecidableEq E] (P : Panel V E J I) (c : StdSimplex ℝ J) :
    (c.weights : J → ℝ) ∈ fiber P c :=
  ⟨⟨c, rfl⟩, rfl⟩

/-- In the iid likelihood from normalized conditional emissions and nonnegative unit-sum
transcript weights, the exponent of each distinct observation is its list multiplicity. -/
theorem likelihood_eq_prod_counts [DecidableEq Z] (K : J → PMF Z) (reads : List Z)
    (c : StdSimplex ℝ J) : likelihood K reads c =
      ∏ z ∈ reads.toFinset, ((fragmentLaw K c) z).toReal ^ reads.count z :=
  Finset.prod_list_map_count _ _

/-- For finite reference transcripts, the nonnegative unit-sum weights with the same phasing
incidence totals as a feasible anchor form a compact set in real coordinate space. -/
theorem isCompact_fiber [DecidableEq E] (P : Panel V E J I) (c : StdSimplex ℝ J) :
    IsCompact (fiber P c) := by
  apply IsCompact.inter_right
  · exact isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ J).continuous
  · exact isClosed_singleton.preimage (continuous_const.matrix_mulVec continuous_id)

/-- For finite reference transcripts, the nonnegative unit-sum weights with the same phasing
incidence totals as a feasible anchor form a convex set in real coordinate space. -/
theorem convex_fiber [DecidableEq E] (P : Panel V E J I) (c : StdSimplex ℝ J) :
    Convex ℝ (fiber P c) := by
  apply Convex.inter
  · rw [StdSimplex.range_toFun_comp_weights]
    apply Convex.inter
    · apply convex_iInter
      intro j
      exact (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ)
    · intro x hx y hy a b _ _ hab
      change ∑ j, (a * x j + b * y j) = 1
      change ∑ j, x j = 1 at hx
      change ∑ j, y j = 1 at hy
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy, mul_one, mul_one, hab]
  · exact (convex_singleton (𝕜 := ℝ) _).linear_preimage (incidence P).mulVecLin

/-- Among nonnegative unit-sum weights on finite reference transcripts having the same phasing
incidence totals as the anchor, the values at any chosen transcript fill a closed interval.
Both endpoints are realized by feasible weights and may coincide. -/
theorem coordinate_image_fiber [DecidableEq E] (P : Panel V E J I) (c : StdSimplex ℝ J) (j : J) :
    ∃ x ∈ fiber P c, ∃ y ∈ fiber P c, x j ≤ y j ∧
      (fun w ↦ w j) '' fiber P c = Icc (x j) (y j) := by
  have hn : (fiber P c).Nonempty := ⟨_, weights_mem_fiber P c⟩
  have hc := isCompact_fiber P c
  obtain ⟨x, hx, hlo⟩ := hc.exists_isMinOn hn (continuous_apply j).continuousOn
  obtain ⟨y, hy, hhi⟩ := hc.exists_isMaxOn hn (continuous_apply j).continuousOn
  refine ⟨x, hx, y, hy, isMinOn_iff.mp hlo y hy, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨isMinOn_iff.mp hlo w hw, isMaxOn_iff.mp hhi w hw⟩
  · exact ((convex_fiber P c).linear_image (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ)).ordConnected.out
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- If nonnegative unit-sum weights globally maximize the iid likelihood on the finite reference
panel, every weight vector in their incidence fiber is also a global maximizer, provided the
normalized conditional emissions factor through phasing incidence with nonnegative coefficients.
This implication does not assert that all maximizers have the same phasing totals. -/
theorem optimal_on_fiber [Fintype I] [DecidableEq E] (P : Panel V E J I) {K : J → PMF Z}
    (hK : FactorsThrough K P) (reads : List Z) {c d : StdSimplex ℝ J}
    (hc : IsMaxOn (likelihood K reads) univ c) (hd : (d.weights : J → ℝ) ∈ fiber P c) :
    IsMaxOn (likelihood K reads) univ d := by
  have h := likelihood_eq_of_totals_eq P hK reads (c := d) (d := c) hd.2
  exact isMaxOn_iff.mpr fun w hw ↦ h.symm ▸ isMaxOn_iff.mp hc w hw

end Domains.Biology.Transcriptomics.ReferenceAbundanceFiber
