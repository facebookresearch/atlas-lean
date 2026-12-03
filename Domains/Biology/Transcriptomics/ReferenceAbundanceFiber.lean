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
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Abundance fibers of a fixed reference transcriptome

Zheng, Ma and Kingsford, *Deriving ranges of optimal estimated transcript expression due to
nonidentifiability* (2022), §§2.1–2.2, <https://doi.org/10.1089/cmb.2021.0444>.
Ma, Zheng and Kingsford, *Exact transcript quantification over splice graphs*
(2021), Reparameterization, Lemma 2 and Eq. (1), <https://doi.org/10.1186/s13015-021-00184-7>.

On a fixed finite panel of distinct source-to-sink paths, two units must be distinguished.
`fragmentLaw` takes transcript **sampling probabilities**, whereas `Affinity.copyLaw` takes
**relative molecule counts**. In the latter model, finite nonnegative fragment affinities have
positive column sums (effective lengths); selection weights each copy fraction by this length,
and emission divides the affinity by that same length. When the affinities factor through finite
contiguous-path incidence with nonnegative shared coefficients, positive-proportional phasing
totals of the copy fractions give equal fragment laws and iid likelihoods, even at unequal
lengths. Equal raw phasing totals need not fix total copy number, so the fractional profiles lie
on the same positive ray but need not be equal. For direct
sampling weights, factorization of the normalized conditional probabilities suffices instead.
Support alone is insufficient. Each coordinate in one anchored simplex fiber fills an attained
interval; this is neither a sampling confidence interval nor a description of all maximizers.
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.ReferenceAbundanceFiber

open MathlibExt.Combinatorics.Graph.ArcNetwork Set Matrix
open scoped ENNReal NNReal

/-- Fixed distinct reference paths and nonempty phasing paths in one arc-labelled network.
A strictly increasing vertex rank along arcs certifies acyclicity. A phasing path need not occur
in the reference panel. All transcript paths share a designated start and finish. These vertices
are distinct. No junction enters the start or leaves the finish. The path and pattern
indices are restricted to finite types where sums are taken. -/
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

/-- Draw a transcript with its sampling probability in the finite panel, then draw from its
conditional fragment PMF `K`. The nonnegative unit-sum entries of `c` are probabilities of
selecting transcripts, not relative molecule counts in a length-weighted model. -/
noncomputable def fragmentLaw (K : J → PMF Z) (c : Convexity.StdSimplex ℝ J) : PMF Z :=
  (PMF.ofFintype (fun j ↦ ENNReal.ofReal (c.weights j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ c.weights_nonneg j), c.total_of_fintype]
    exact ENNReal.ofReal_one)).bind K

/-- For nonnegative unit-sum sampling probabilities on finite transcripts and normalized
conditional fragment laws, each mass of the two-stage draw is the corresponding matrix-vector
entry. -/
theorem fragmentLaw_mass (K : J → PMF Z) (c : Convexity.StdSimplex ℝ J) (z : Z) :
    ((fragmentLaw K c) z).toReal =
      ((fun q j ↦ (K j q).toReal : Matrix Z J ℝ) *ᵥ c.weights) z := by
  rw [fragmentLaw, PMF.toReal_bind_apply_of_fintype]
  simp only [PMF.ofFintype_apply, ENNReal.toReal_ofReal (c.weights_nonneg _), Matrix.mulVec,
    dotProduct, mul_comm]

open Convexity

/-- A normalized conditional fragment law admits shared, nonnegative contributions from the
specified phasing paths when its entire real mass matrix is their product with binary incidence.
This factors the normalized conditional probabilities, not the per-copy affinities used
with length-weighted transcript selection. -/
def FactorsThrough [Fintype I] [DecidableEq E] (K : J → PMF Z) (P : Panel V E J I) : Prop :=
  ∃ φ : Matrix Z I ℝ, (∀ z i, 0 ≤ φ z i) ∧
    (fun z j ↦ (K j z).toReal : Matrix Z J ℝ) = φ * incidence P

/-- For finite reference and phasing panels, if normalized conditional fragment probabilities
factor through the path incidence with nonnegative coefficients, equal phasing totals for two
nonnegative unit-sum transcript sampling distributions imply equality of the entire fragment laws.
-/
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
nonnegative unit-sum transcript sampling probabilities and normalized conditional laws. Repeated
observations each contribute a factor; the empty observation has likelihood one. -/
noncomputable def likelihood (K : J → PMF Z) (reads : List Z) (c : StdSimplex ℝ J) : ℝ :=
  (reads.map fun z ↦ ((fragmentLaw K c) z).toReal).prod

open MeasureTheory in
/-- For a sampling distribution on finite reference transcripts, normalized conditional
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
emissions, equal incidence totals for two transcript sampling distributions give equal likelihoods
for every finite ordered list of independent observations, including repeats and the empty list. -/
theorem likelihood_eq_of_totals_eq [Fintype I] [DecidableEq E] (P : Panel V E J I)
    {K : J → PMF Z} (hK : FactorsThrough K P) (reads : List Z) {c d : StdSimplex ℝ J}
    (h : incidence P *ᵥ c.weights = incidence P *ᵥ d.weights) :
    likelihood K reads c = likelihood K reads d := by
  simp only [likelihood, fragmentLaw_eq_of_totals_eq P hK h]

/-- For nonnegative unit-sum transcript coordinates, intersect the finite standard simplex with
all contiguous-pattern total constraints. Units are those of the anchor: sampling probabilities
when anchored at a selection distribution, relative copy fractions when anchored at molecule
counts. This fixes the fractional profile exactly. When comparing raw copies of different total
mass, use `proportionalFiber` for their normalized fractions instead. -/
def fiber [DecidableEq E] (P : Panel V E J I) (c : StdSimplex ℝ J) : Set (J → ℝ) :=
  range (fun t : StdSimplex ℝ J ↦ (t.weights : J → ℝ)) ∩
    (incidence P).mulVec ⁻¹' {incidence P *ᵥ c.weights}

/-- Every finite reference-panel fiber through nonnegative unit-sum weights contains its anchor. -/
theorem weights_mem_fiber [DecidableEq E] (P : Panel V E J I) (c : StdSimplex ℝ J) :
    (c.weights : J → ℝ) ∈ fiber P c :=
  ⟨⟨c, rfl⟩, rfl⟩

/-- In the iid likelihood from normalized conditional emissions and nonnegative unit-sum
transcript sampling probabilities, the exponent of each distinct observation is its multiplicity. -/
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

omit [Fintype J] in
private theorem convex_weights_range [Finite J] :
    Convex ℝ (range (fun t : StdSimplex ℝ J ↦ (t.weights : J → ℝ))) := by
  let _ := Fintype.ofFinite J
  rw [StdSimplex.range_toFun_comp_weights]
  apply Convex.inter
  · apply convex_iInter
    intro j
    exact (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ)
  · intro x hx y hy a b _ _ hab
    change ∑ j, (a * x j + b * y j) = 1
    change ∑ j, x j = 1 at hx
    change ∑ j, y j = 1 at hy
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy, mul_one, mul_one, hab]

/-- For finite reference transcripts, the nonnegative unit-sum weights with the same phasing
incidence totals as a feasible anchor form a convex set in real coordinate space. -/
theorem convex_fiber [DecidableEq E] (P : Panel V E J I) (c : StdSimplex ℝ J) :
    Convex ℝ (fiber P c) := by
  apply convex_weights_range.inter
  exact (convex_singleton (𝕜 := ℝ) _).linear_preimage (incidence P).mulVecLin

omit [Fintype J] in
private theorem coordinate_image_of_compact_convex {S : Set (J → ℝ)} (hn : S.Nonempty)
    (hc : IsCompact S) (hv : Convex ℝ S) (j : J) :
    ∃ x ∈ S, ∃ y ∈ S, x j ≤ y j ∧ (fun w ↦ w j) '' S = Icc (x j) (y j) := by
  obtain ⟨x, hx, hlo⟩ := hc.exists_isMinOn hn (continuous_apply j).continuousOn
  obtain ⟨y, hy, hhi⟩ := hc.exists_isMaxOn hn (continuous_apply j).continuousOn
  refine ⟨x, hx, y, hy, isMinOn_iff.mp hlo y hy, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨isMinOn_iff.mp hlo w hw, isMaxOn_iff.mp hhi w hw⟩
  · exact (hv.linear_image (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ)).ordConnected.out
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- Among nonnegative unit-sum weights on finite reference transcripts having the same phasing
incidence totals as the anchor, the values at any chosen transcript fill a closed interval.
Both endpoints are realized by feasible weights and may coincide. -/
theorem coordinate_image_fiber [DecidableEq E] (P : Panel V E J I) (c : StdSimplex ℝ J) (j : J) :
    ∃ x ∈ fiber P c, ∃ y ∈ fiber P c, x j ≤ y j ∧
      (fun w ↦ w j) '' fiber P c = Icc (x j) (y j) := by
  exact coordinate_image_of_compact_convex ⟨_, weights_mem_fiber P c⟩ (isCompact_fiber P c)
    (convex_fiber P c) j

/-- If a transcript sampling distribution globally maximizes the iid likelihood on a finite
reference panel, every sampling distribution in its fiber is another maximizer, provided the
normalized conditional emissions factor through phasing incidence with nonnegative coefficients.
This implication does not assert that all maximizers have the same phasing totals. -/
theorem optimal_on_fiber [Fintype I] [DecidableEq E] (P : Panel V E J I) {K : J → PMF Z}
    (hK : FactorsThrough K P) (reads : List Z) {c d : StdSimplex ℝ J}
    (hc : IsMaxOn (likelihood K reads) univ c) (hd : (d.weights : J → ℝ) ∈ fiber P c) :
    IsMaxOn (likelihood K reads) univ d := by
  have h := likelihood_eq_of_totals_eq P hK reads (c := d) (d := c) hd.2
  exact isMaxOn_iff.mpr fun w hw ↦ h.symm ▸ isMaxOn_iff.mp hc w hw

/-! ## Copy fractions at variable total molecular abundance -/

/-- Relative copy fractions whose phasing totals lie on the anchor's nonnegative ray. The simplex
is in molecule-fraction units, not transcript-selection probabilities or absolute copy counts.
The zero scale is harmless under a factored affinity model with positive effective lengths. -/
def proportionalFiber [DecidableEq E] (P : Panel V E J I) (τ : StdSimplex ℝ J) : Set (J → ℝ) :=
  range (fun t : StdSimplex ℝ J ↦ (t.weights : J → ℝ)) ∩
    (incidence P).mulVec ⁻¹' ((fun r : ℝ ↦ r • (incidence P *ᵥ τ.weights)) '' Ici 0)

/-- Scaling a copy-fraction vector by a positive total `s` gives absolute copies. Comparing
its raw phasing totals with the anchor scaled by `t` is equivalent to comparing the fractional
profiles with scale `t / s` (in particular for positive anchor totals `t`). -/
theorem raw_totals_eq_iff [DecidableEq E] (P : Panel V E J I) (σ τ : StdSimplex ℝ J)
    {s t : ℝ} (hs : 0 < s) :
    incidence P *ᵥ (s • (σ.weights : J → ℝ)) = incidence P *ᵥ (t • (τ.weights : J → ℝ)) ↔
      incidence P *ᵥ σ.weights = (t / s) • (incidence P *ᵥ τ.weights) := by
  rw [mulVec_smul, mulVec_smul]
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    change s * _ = t * _ at hi
    change _ = t / s * _
    field_simp [hs.ne']
    linarith
  · intro h
    rw [h, smul_smul, mul_div_cancel₀ t hs.ne']

/-- In a finite reference panel, equal phasing totals of nonnegative unit-sum coordinates are
one special case of proportional totals (scale one), including at zero coordinates. -/
theorem fiber_subset_proportionalFiber [DecidableEq E] (P : Panel V E J I) (τ : StdSimplex ℝ J) :
    fiber P τ ⊆ proportionalFiber P τ := by
  intro w hw
  exact ⟨hw.1, 1, zero_le_one, (one_smul ℝ _).trans (Set.mem_singleton_iff.mp hw.2).symm⟩

/-- The simplex section with phasing totals on the nonnegative ray of a finite reference panel's
anchor is compact in relative molecule-fraction coordinates, including zero scales. -/
theorem isCompact_proportionalFiber [DecidableEq E] (P : Panel V E J I) (τ : StdSimplex ℝ J) :
    IsCompact (proportionalFiber P τ) := by
  apply IsCompact.inter_right
  · exact isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ J).continuous
  · apply IsClosed.preimage (continuous_const.matrix_mulVec continuous_id)
    exact isClosedMap_smul_left (𝕜 := ℝ) _ _ isClosed_Ici

/-- The simplex of finite transcript copy fractions restricted to a fixed nonnegative ray of
phasing totals is convex: the ray is a linear image of the nonnegative reals. -/
theorem convex_proportionalFiber [DecidableEq E] (P : Panel V E J I) (τ : StdSimplex ℝ J) :
    Convex ℝ (proportionalFiber P τ) := by
  apply convex_weights_range.inter
  exact ((convex_Ici (0 : ℝ)).linear_image
    (LinearMap.toSpanSingleton ℝ _ (incidence P *ᵥ τ.weights))).linear_preimage
      (incidence P).mulVecLin

/-- Among finite nonnegative unit-sum molecular copy fractions whose phasing totals are on the
anchor's nonnegative ray, each transcript coordinate fills an interval with both endpoints
attained. The endpoints may coincide; they are in copy-fraction units, not absolute copies. -/
theorem coordinate_image_proportionalFiber [DecidableEq E] (P : Panel V E J I)
    (τ : StdSimplex ℝ J) (j : J) : ∃ x ∈ proportionalFiber P τ, ∃ y ∈ proportionalFiber P τ,
      x j ≤ y j ∧ (fun w ↦ w j) '' proportionalFiber P τ = Icc (x j) (y j) :=
  coordinate_image_of_compact_convex
    ⟨_, fiber_subset_proportionalFiber P τ (weights_mem_fiber P τ)⟩
    (isCompact_proportionalFiber P τ) (convex_proportionalFiber P τ) j

/-! ## Relative molecular abundances and effective lengths -/

/-- Unnormalized fragment affinities on a finite fragment alphabet. Each entry is a nonnegative
amount of fragment-generating mass per transcript copy, not a conditional probability.
Every transcript has positive total affinity, including transcripts with zero copy abundance. -/
structure Affinity (Z J : Type*) [Fintype Z] where
  /-- Unnormalized per-copy affinity of fragment `z` on transcript `j`. -/
  mass : Matrix Z J ℝ
  /-- All per-copy affinities are nonnegative. -/
  nonneg : ∀ z j, 0 ≤ mass z j
  /-- Every transcript can generate some positive fragment mass. -/
  column_pos : ∀ j, 0 < ∑ z, mass z j

namespace Affinity

variable [Fintype Z]

/-- A transcript's effective length is its total affinity over all possible fragment outcomes:
fragment-generating mass per copy, not the number of junctions or a physical sequence length. -/
noncomputable def length (U : Affinity Z J) (j : J) : ℝ := ∑ z, U.mass z j

/-- Mean effective length under nonnegative unit-sum relative molecule counts `τ` on a finite
panel; this is the normalizer for transcript selection, not a count of sequenced fragments. -/
noncomputable def totalMass (U : Affinity Z J) (τ : StdSimplex ℝ J) : ℝ :=
  ∑ j, τ.weights j * U.length j

/-- Nonnegative unit-sum relative molecule counts and strictly positive effective lengths give
a positive selection normalizer even if some transcripts have zero copies. -/
theorem totalMass_pos (U : Affinity Z J) (τ : StdSimplex ℝ J) : 0 < U.totalMass τ := by
  obtain ⟨j, hj⟩ := τ.support_weights_nonempty
  apply Finset.sum_pos' (fun i _ ↦ mul_nonneg (τ.weights_nonneg i) (U.column_pos i).le)
  have hj' : 0 < τ.weights j := (τ.weights_nonneg j).lt_of_ne' (Finsupp.mem_support_iff.mp hj)
  exact ⟨j, Finset.mem_univ _, mul_pos hj' (U.column_pos j)⟩

/-- Transcript selection probabilities in the finite effective-length model: relative copy
fractions times positive column lengths, divided by the copy-weighted mean length. -/
noncomputable def selection (U : Affinity Z J) (τ : StdSimplex ℝ J) : StdSimplex ℝ J where
  weights := Finsupp.equivFunOnFinite.symm (fun j ↦ τ.weights j * U.length j / U.totalMass τ)
  nonneg j := by
    change 0 ≤ τ.weights j * U.length j / U.totalMass τ
    have hl : 0 < U.length j := U.column_pos j
    exact div_nonneg (mul_nonneg (τ.weights_nonneg j) hl.le) (U.totalMass_pos τ).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ j, τ.weights j * U.length j / U.totalMass τ = 1
    rw [← Finset.sum_div]
    exact div_self (U.totalMass_pos τ).ne'

/-- For relative copy fractions on a finite transcript panel, the selection probability of `j`
is its copy fraction times its positive effective length, normalized across all transcripts. -/
theorem selection_apply (U : Affinity Z J) (τ : StdSimplex ℝ J) (j : J) :
    (U.selection τ).weights j = τ.weights j * U.length j / U.totalMass τ := by
  simp [selection]

/-- Conditional fragment PMF on a finite outcome set: normalize each transcript's nonnegative
per-copy affinities by that transcript's own strictly positive effective length. -/
noncomputable def conditional (U : Affinity Z J) (j : J) : PMF Z :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (U.mass z j / U.length j)) (by
    have hl : 0 < U.length j := U.column_pos j
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ div_nonneg (U.nonneg z j) hl.le),
      ← Finset.sum_div]
    change ENNReal.ofReal (U.length j / U.length j) = 1
    rw [div_self hl.ne', ENNReal.ofReal_one])

omit [Fintype J] in
/-- Each mass of the conditional fragment law on a finite outcome set is its nonnegative
per-copy affinity divided by the transcript's positive effective length. -/
theorem conditional_apply (U : Affinity Z J) (j : J) (z : Z) :
    (U.conditional j z).toReal = U.mass z j / U.length j :=
  ENNReal.toReal_ofReal (div_nonneg (U.nonneg z j) (U.column_pos j).le)

/-- The fragment law for finite transcript and outcome sets at nonnegative unit-sum molecule
fractions. Select by copies times positive effective length, then sample the transcript's
normalized conditional fragment PMF; neither draw uses raw affinity as a probability. -/
noncomputable def copyLaw (U : Affinity Z J) (τ : StdSimplex ℝ J) : PMF Z :=
  fragmentLaw U.conditional (U.selection τ)

/-- With finite nonnegative affinities and positive column sums, the two-stage fragment mass
at relative molecule fractions is affinity times copy fraction, summed over transcripts and
divided by their copy-weighted mean effective length. -/
theorem copyLaw_mass (U : Affinity Z J) (τ : StdSimplex ℝ J) (z : Z) :
    (U.copyLaw τ z).toReal = (U.mass *ᵥ τ.weights) z / U.totalMass τ := by
  rw [copyLaw, fragmentLaw_mass]
  simp only [mulVec, dotProduct, conditional_apply, selection_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hl : U.length j ≠ 0 := (U.column_pos j).ne'
  field_simp [hl, (U.totalMass_pos τ).ne']

/-- For finite per-copy affinities and relative molecule fractions, the selection normalizer is
also the sum of the unnormalized fragment masses over all outcomes. -/
theorem totalMass_eq_sum (U : Affinity Z J) (τ : StdSimplex ℝ J) :
    U.totalMass τ = ∑ z, (U.mass *ᵥ τ.weights) z := by
  simp only [totalMass, length, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- For finite transcripts, fragments and phasing rows, nonnegative shared affinities factoring
through contiguous-path incidence give identical fragment laws at equal *copy-fraction* totals.
Effective lengths must be positive but need not be equal. -/
theorem copyLaw_eq_of_totals_eq [DecidableEq E] [Fintype I] (U : Affinity Z J) (P : Panel V E J I)
    {φ : Matrix Z I ℝ≥0} (hu : U.mass = (φ.map (fun x ↦ (x : ℝ))) * incidence P)
    {τ σ : StdSimplex ℝ J} (h : incidence P *ᵥ τ.weights = incidence P *ᵥ σ.weights) :
    U.copyLaw τ = U.copyLaw σ := by
  have hnum : U.mass *ᵥ τ.weights = U.mass *ᵥ σ.weights := by
    rw [hu, ← mulVec_mulVec, ← mulVec_mulVec, h]
  have hden : U.totalMass τ = U.totalMass σ := by simp only [totalMass_eq_sum, hnum]
  apply PMF.ext
  intro z
  have hm : (U.copyLaw τ z).toReal = (U.copyLaw σ z).toReal := by rw [copyLaw_mass, copyLaw_mass,
    hnum, hden]
  simpa only [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] using congrArg ENNReal.ofReal hm

/-- IID likelihood of a finite ordered sample at relative molecule counts (nonnegative fractions
summing to one), with nonnegative affinities of positive effective length for each transcript. -/
noncomputable def copyLikelihood (U : Affinity Z J) (reads : List Z) (τ : StdSimplex ℝ J) : ℝ :=
  likelihood U.conditional reads (U.selection τ)

/-- With finite nonnegative fragment affinities of positive column sums factoring through finite
phasing incidence with nonnegative coefficients, equal incidence totals of relative molecular
abundances yield equal iid likelihoods, including repeated observations and the empty sample. -/
theorem copyLikelihood_eq_of_totals_eq [DecidableEq E] [Fintype I] (U : Affinity Z J)
    (P : Panel V E J I) {φ : Matrix Z I ℝ≥0} (hu : U.mass = φ.map (fun x ↦ (x : ℝ)) * incidence P)
    (reads : List Z) {τ σ : StdSimplex ℝ J}
    (h : incidence P *ᵥ τ.weights = incidence P *ᵥ σ.weights) :
    U.copyLikelihood reads τ = U.copyLikelihood reads σ := by
  change (reads.map fun z ↦ (U.copyLaw τ z).toReal).prod =
    (reads.map fun z ↦ (U.copyLaw σ z).toReal).prod
  rw [U.copyLaw_eq_of_totals_eq P hu h]

/-- For a finite factored per-copy affinity model with positive effective lengths, if one
nonnegative unit-sum copy vector globally maximizes the iid likelihood, fractions with its
exact phasing totals do too. This scale-one case need not exhaust its proportional fiber or all
global maximizers. -/
theorem copyOptimal_on_fiber [DecidableEq E] [Fintype I] (U : Affinity Z J) (P : Panel V E J I)
    {φ : Matrix Z I ℝ≥0} (hu : U.mass = φ.map (fun x ↦ (x : ℝ)) * incidence P) (reads : List Z)
    {τ σ : StdSimplex ℝ J} (hτ : IsMaxOn (U.copyLikelihood reads) univ τ)
    (hσ : (σ.weights : J → ℝ) ∈ fiber P τ) : IsMaxOn (U.copyLikelihood reads) univ σ := by
  have he := U.copyLikelihood_eq_of_totals_eq P hu reads (τ := σ) (σ := τ) hσ.2
  exact isMaxOn_iff.mpr fun w hw ↦ he.symm ▸ isMaxOn_iff.mp hτ w hw

/-- When every effective length is the same positive constant, transcript sampling probabilities
are exactly the nonnegative unit-sum molecular copy fractions. -/
theorem selection_eq_of_length_eq (U : Affinity Z J) (τ : StdSimplex ℝ J) {L : ℝ}
    (hL : 0 < L) (hlen : ∀ j, U.length j = L) : U.selection τ = τ := by
  have h : U.totalMass τ = L := by
    simp only [totalMass, hlen, ← Finset.sum_mul, τ.total_of_fintype, one_mul]
  apply StdSimplex.ext
  ext j
  rw [selection_apply, h, hlen, mul_div_cancel_right₀ _ hL.ne']

/-- Common positive effective lengths suffice to recover the directly weighted sampling law
from the copy-abundance model at the same simplex vector of relative molecule counts. -/
theorem copyLaw_eq_of_length_eq (U : Affinity Z J) (τ : StdSimplex ℝ J) {L : ℝ}
    (hlen : ∀ j, U.length j = L) : U.copyLaw τ = fragmentLaw U.conditional τ := by
  have hL : 0 < L := by
    obtain ⟨j, _⟩ := τ.support_weights_nonempty
    exact hlen j ▸ U.column_pos j
  rw [copyLaw, U.selection_eq_of_length_eq τ hL hlen]

omit [Fintype J] in
/-- If finite per-copy affinities factor through phasing incidence with shared nonnegative
coefficients and all effective lengths equal one positive constant, the *normalized* conditional
emissions also factor through those rows. Equal effective lengths are sufficient. -/
theorem factorsThrough_of_length_eq [Fintype I] [DecidableEq E] (U : Affinity Z J)
    (P : Panel V E J I) {φ : Matrix Z I ℝ≥0} (hu : U.mass = φ.map (fun x ↦ (x : ℝ)) * incidence P)
    {L : ℝ} (hL : 0 < L) (hlen : ∀ j, U.length j = L) : FactorsThrough U.conditional P := by
  let ψ : Matrix Z I ℝ := fun z i ↦ (φ z i : ℝ) / L
  refine ⟨ψ, fun z i ↦ div_nonneg (φ z i).coe_nonneg hL.le, ?_⟩
  ext z j
  rw [conditional_apply, hlen, hu, Matrix.mul_apply, Finset.sum_div, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (φ z i : ℝ) * incidence P i j / L = (φ z i : ℝ) / L * incidence P i j
  ring

omit [Fintype J] in
private theorem sum_column_pmf (K : J → PMF Z) (j : J) : ∑ z, (K j z).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun z _ ↦ PMF.apply_ne_top _ _)]
  have h := (K j).tsum_coe
  rw [tsum_fintype] at h
  rw [h, ENNReal.toReal_one]

/-- Treat a normalized conditional PMF on a finite fragment alphabet as a unit-length affinity
column. This embeds the model in which relative copy fractions directly specify sampling weights. -/
noncomputable def ofConditional (K : J → PMF Z) : Affinity Z J where
  mass z j := (K j z).toReal
  nonneg _ _ := ENNReal.toReal_nonneg
  column_pos j := by rw [sum_column_pmf]; exact zero_lt_one

omit [Fintype J] in
/-- Using finite conditional probabilities themselves as per-copy affinities gives every
transcript effective length one. -/
theorem length_ofConditional (K : J → PMF Z) (j : J) : (ofConditional K).length j = 1 :=
  sum_column_pmf K j

/-- Every original two-stage law on finite outcomes and finite transcripts is recovered by
using its conditional probabilities as unit-length affinities and its sampling probabilities
as relative copy fractions. -/
theorem copyLaw_ofConditional (K : J → PMF Z) (τ : StdSimplex ℝ J) :
    (ofConditional K).copyLaw τ = fragmentLaw K τ := by
  rw [copyLaw_eq_of_length_eq _ τ (length_ofConditional K)]
  congr 1
  funext j
  apply PMF.ext
  intro z
  have hm : ((ofConditional K).conditional j z).toReal = (K j z).toReal := by
    rw [conditional_apply, length_ofConditional, div_one]
    rfl
  simpa only [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] using congrArg ENNReal.ofReal hm

private theorem scales_mass [DecidableEq E] [Fintype I] (U : Affinity Z J) (P : Panel V E J I)
    {φ : Matrix Z I ℝ≥0} (hu : U.mass = φ.map (fun x ↦ (x : ℝ)) * incidence P)
    {σ τ : StdSimplex ℝ J} {r : ℝ} (h : incidence P *ᵥ σ.weights = r • (incidence P *ᵥ τ.weights)) :
    U.mass *ᵥ σ.weights = r • (U.mass *ᵥ τ.weights) ∧ U.totalMass σ = r * U.totalMass τ := by
  have hn : U.mass *ᵥ σ.weights = r • (U.mass *ᵥ τ.weights) := by
    rw [hu, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_smul]
  refine ⟨hn, ?_⟩
  simp only [totalMass_eq_sum, hn, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- With positive effective lengths and finite nonnegative affinities factoring through phasing
incidence, a copy-fraction vector belongs to the anchor's proportional fiber exactly when its
phasing profile is a *positive* multiple of the anchor profile. Zero scale cannot occur. -/
theorem mem_proportionalFiber_iff [DecidableEq E] [Fintype I] (U : Affinity Z J)
    (P : Panel V E J I) {φ : Matrix Z I ℝ≥0} (hu : U.mass = φ.map (fun x ↦ (x : ℝ)) * incidence P)
    (σ τ : StdSimplex ℝ J) : (σ.weights : J → ℝ) ∈ proportionalFiber P τ ↔
      ∃ r > (0 : ℝ), incidence P *ᵥ σ.weights = r • (incidence P *ᵥ τ.weights) := by
  constructor
  · rintro ⟨_, r, hr, h⟩
    have ht := (U.scales_mass P hu h.symm).2
    refine ⟨r, lt_of_le_of_ne hr ?_, h.symm⟩
    rintro rfl
    exact (U.totalMass_pos σ).ne' (by simpa only [zero_mul] using ht)
  · rintro ⟨r, hr, h⟩
    exact ⟨⟨σ, rfl⟩, r, hr.le, h.symm⟩

/-- Fix a positive total copy count `t` for the anchor. With finite factored nonnegative
affinities and positive effective lengths, a relative molecule vector belongs to its proportional
fiber exactly when some positive total copy count for that vector reproduces the anchor's
absolute phasing totals. No equality of the two total molecule counts is assumed. -/
theorem mem_proportionalFiber_iff_raw [DecidableEq E] [Fintype I] (U : Affinity Z J)
    (P : Panel V E J I) {φ : Matrix Z I ℝ≥0} (hu : U.mass = φ.map (fun x ↦ (x : ℝ)) * incidence P)
    (σ τ : StdSimplex ℝ J) {t : ℝ} (ht : 0 < t) :
    (σ.weights : J → ℝ) ∈ proportionalFiber P τ ↔ ∃ s > (0 : ℝ),
      incidence P *ᵥ (s • (σ.weights : J → ℝ)) = incidence P *ᵥ (t • (τ.weights : J → ℝ)) := by
  rw [U.mem_proportionalFiber_iff P hu]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨t / r, div_pos ht hr, (raw_totals_eq_iff P σ τ (div_pos ht hr)).2 ?_⟩
    rwa [show t / (t / r) = r by field_simp]
  · rintro ⟨s, hs, h⟩
    exact ⟨t / s, div_pos ht hs, (raw_totals_eq_iff P σ τ hs).1 h⟩

/-- Positive-proportional phasing totals of finite relative molecular copy fractions give equal
fragment laws when finite nonnegative affinities factor through incidence and all transcript
effective lengths are positive. Both the unnormalized outcome masses and their sum scale. -/
theorem copyLaw_eq_of_proportional [DecidableEq E] [Fintype I] (U : Affinity Z J)
    (P : Panel V E J I)
    {φ : Matrix Z I ℝ≥0} (hu : U.mass = φ.map (fun x ↦ (x : ℝ)) * incidence P)
    {σ τ : StdSimplex ℝ J} {r : ℝ} (hr : 0 < r)
    (h : incidence P *ᵥ σ.weights = r • (incidence P *ᵥ τ.weights)) :
    U.copyLaw σ = U.copyLaw τ := by
  obtain ⟨hn, hd⟩ := U.scales_mass P hu h
  apply PMF.ext
  intro z
  have hm : (U.copyLaw σ z).toReal = (U.copyLaw τ z).toReal := by
    rw [copyLaw_mass, copyLaw_mass, hn, hd, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hr.ne']
  simpa only [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] using congrArg ENNReal.ofReal hm

/-- With finite factored nonnegative affinities and positive effective lengths, relative molecule
fractions in one proportional phasing fiber give equal likelihoods for each finite iid sample. -/
theorem copyLikelihood_eq_on_proportionalFiber [DecidableEq E] [Fintype I] (U : Affinity Z J)
    (P : Panel V E J I) {φ : Matrix Z I ℝ≥0} (hu : U.mass = φ.map (fun x ↦ (x : ℝ)) * incidence P)
    (reads : List Z) {σ τ : StdSimplex ℝ J} (h : (σ.weights : J → ℝ) ∈ proportionalFiber P τ) :
    U.copyLikelihood reads σ = U.copyLikelihood reads τ := by
  obtain ⟨r, hr, he⟩ := (U.mem_proportionalFiber_iff P hu σ τ).mp h
  change (reads.map fun z ↦ (U.copyLaw σ z).toReal).prod = _
  rw [U.copyLaw_eq_of_proportional P hu hr he]
  rfl

/-- With finite factored nonnegative affinities and positive effective lengths, if a relative
molecular copy vector globally maximizes the iid likelihood, every copy fraction in its
proportional phasing fiber also maximizes it. Other global maximizers need not be in the fiber. -/
theorem copyOptimal_on_proportionalFiber [DecidableEq E] [Fintype I] (U : Affinity Z J)
    (P : Panel V E J I) {φ : Matrix Z I ℝ≥0} (hu : U.mass = φ.map (fun x ↦ (x : ℝ)) * incidence P)
    (reads : List Z) {σ τ : StdSimplex ℝ J} (hτ : IsMaxOn (U.copyLikelihood reads) univ τ)
    (hσ : (σ.weights : J → ℝ) ∈ proportionalFiber P τ) :
    IsMaxOn (U.copyLikelihood reads) univ σ := by
  have he := U.copyLikelihood_eq_on_proportionalFiber P hu reads hσ
  exact isMaxOn_iff.mpr fun w hw ↦ he.symm ▸ isMaxOn_iff.mp hτ w hw

end Affinity

end Domains.Biology.Transcriptomics.ReferenceAbundanceFiber
