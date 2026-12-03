/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Fréchet spaces in countable products of Banach spaces

We use the separated quotient for each individual seminorm, before completing.
In particular the topology on this quotient need not be the quotient topology
coming from the original Fréchet space.

Sources: D. Vogt, *Lectures on Fréchet spaces*, §1, Theorem 1.9;
F. Paulin, *Topologie, analyse et calcul différentiel*, §3.4, Exercise E.45(ii).
-/

@[expose] public section

noncomputable section

open Set Filter Topology UniformSpace

namespace FrechetBanachProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- A copy of the original vector space carrying just the indicated seminorm. -/
def SeminormCarrier (_p : Seminorm 𝕜 E) := E

instance (p : Seminorm 𝕜 E) : SeminormedAddCommGroup (SeminormCarrier p) :=
  p.toSeminormedAddCommGroup

instance (p : Seminorm 𝕜 E) : Module 𝕜 (SeminormCarrier p) := inferInstanceAs (Module 𝕜 E)

instance (p : Seminorm 𝕜 E) : NormedSpace 𝕜 (SeminormCarrier p) where
  norm_smul_le a x := (map_smul_eq_mul p a x).le

/-- The Banach completion of the quotient by the kernel of a single seminorm. -/
abbrev Factor (p : Seminorm 𝕜 E) := Completion (SeparationQuotient (SeminormCarrier p))

/-- The quotient map followed by the isometric inclusion in the completion. -/
def coordinate (p : Seminorm 𝕜 E) : E →ₗ[𝕜] Factor p :=
  (Completion.toComplL.comp (SeparationQuotient.mkCLM 𝕜 (SeminormCarrier p))).toLinearMap

@[simp] theorem norm_coordinate (p : Seminorm 𝕜 E) (x : E) : ‖coordinate p x‖ = p x := by
  change ‖((SeparationQuotient.mk (x : SeminormCarrier p) :
    SeparationQuotient (SeminormCarrier p)) : Factor p)‖ = _
  rw [Completion.norm_coe]
  exact @SeparationQuotient.norm_mk (SeminormCarrier p) _ x

theorem dist_coordinate (p : Seminorm 𝕜 E) (x y : E) :
    dist (coordinate p x) (coordinate p y) = p (x - y) := by
  rw [dist_eq_norm, ← map_sub, norm_coordinate]

/-- Exactly the cosets modulo the seminorm's kernel are identified. -/
theorem coordinate_eq_iff (p : Seminorm 𝕜 E) (x y : E) :
    coordinate p x = coordinate p y ↔ p (x - y) = 0 := by
  rw [← dist_eq_zero, dist_coordinate]

theorem denseRange_coordinate (p : Seminorm 𝕜 E) : DenseRange (coordinate p) :=
  Completion.denseRange_coe.comp
    (SeparationQuotient.surjective_mk (X := SeminormCarrier p)).denseRange
    (Completion.continuous_coe _)

/-- The canonical diagonal into the product of the completed seminorm quotients. -/
def diagonal (p : ℕ → Seminorm 𝕜 E) : E →ₗ[𝕜] ((n : ℕ) → Factor (p n)) :=
  LinearMap.pi fun n ↦ coordinate (p n)

private theorem comap_coordinate (p : Seminorm 𝕜 E) :
    UniformSpace.comap (coordinate p) inferInstance = p.toSeminormedAddCommGroup.toUniformSpace :=
  ((Completion.isUniformInducing_coe (SeparationQuotient (SeminormCarrier p))).comp
    (SeparationQuotient.isUniformInducing_mk (α := SeminormCarrier p))).comap_uniformSpace

theorem isUniformEmbedding_diagonal [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) : IsUniformEmbedding (diagonal p) := by
  apply IsUniformInducing.isUniformEmbedding
  apply isUniformInducing_iff_uniformSpace.mpr
  trans ⨅ i, (p i).toSeminormedAddCommGroup.toUniformSpace
  · rw [Pi.uniformSpace_eq, UniformSpace.comap_iInf]
    apply iInf_congr
    intro i
    rw [← UniformSpace.comap_comap]
    exact comap_coordinate (p i)
  · exact ((SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf p).mp hp).symm

section Representation

variable [UniformSpace E] [IsUniformAddGroup E] [T2Space E] {p : ℕ → Seminorm 𝕜 E}

/-- The diagonal as a linear homeomorphism onto its range, with the subspace topology. -/
def equivRange (hp : WithSeminorms p) : E ≃L[𝕜] LinearMap.range (diagonal p) := by
  let h := isUniformEmbedding_diagonal hp
  let e := LinearEquiv.ofInjective (diagonal p) h.injective
  refine ⟨e, h.isEmbedding.continuous.subtype_mk _, h.isEmbedding.continuous_iff.mpr ?_⟩
  convert! (continuous_subtype_val : Continuous ((↑) : LinearMap.range (diagonal p) → _)) using 1
  funext x
  exact congrArg Subtype.val (e.apply_symm_apply x)

/-- Completeness for the additive uniformity makes the image closed. -/
theorem isClosed_range_diagonal [CompleteSpace E] (hp : WithSeminorms p) :
    IsClosed (LinearMap.range (diagonal p) : Set ((n : ℕ) → Factor (p n))) :=
  (isUniformEmbedding_diagonal hp).isClosedEmbedding.isClosed_range

end Representation

/-- Any first-countable space defined by seminorms admits an increasing sequence of defining
seminorms. Over the real or complex field this applies, in particular, to locally convex spaces. -/
theorem exists_monotone_withSeminorms (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [FirstCountableTopology E]
    [PolynormableSpace 𝕜 E] : ∃ p : ℕ → Seminorm 𝕜 E, Monotone p ∧ WithSeminorms p := by
  obtain ⟨p, hc, h⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).exists_antitone_subbasis
  have hp : WithSeminorms p := SeminormFamily.withSeminorms_of_hasBasis p <| h.1.to_hasBasis
    (fun n _ ↦ ⟨_, SeminormFamily.basisSets_singleton_mem p n one_pos, Subset.rfl⟩)
    (fun U hU ↦ h.1.mem_iff.mp (SeminormFamily.basisSets_mem_nhds p hc U hU))
  exact ⟨_, fun _ _ hij ↦ Finset.sup_mono (Finset.Iic_subset_Iic.mpr hij), hp.partial_sups⟩

/-- The canonical contraction from the factor of a larger seminorm to that of a smaller one. -/
def link {p q : Seminorm 𝕜 E} (h : p ≤ q) : Factor q →L[𝕜] Factor p := by
  let f : SeminormCarrier q →L[𝕜] Factor p :=
    (show SeminormCarrier q →ₗ[𝕜] Factor p from coordinate p).mkContinuous 1 fun x ↦ by
      calc
        ‖coordinate p (x : E)‖ = p (x : E) := norm_coordinate p (x : E)
        _ ≤ q (x : E) := h (x : E)
        _ = 1 * q (x : E) := (one_mul _).symm
  exact (SeparationQuotient.liftCLM f (fun _ _ he ↦ (he.map f.continuous).eq)).fromCompletion

@[simp] theorem link_coordinate {p q : Seminorm 𝕜 E} (h : p ≤ q) (x : E) :
    link h (coordinate q x) = coordinate p x := by
  apply ContinuousLinearMap.fromCompletion_apply_coe

theorem norm_link_le {p q : Seminorm 𝕜 E} (h : p ≤ q) (z : Factor q) : ‖link h z‖ ≤ ‖z‖ := by
  apply isClosed_property (denseRange_coordinate q)
    (isClosed_le (link h).continuous.norm continuous_norm) _ z
  intro x
  simpa using h x

private theorem dist_coordinate_antitone_bound {p : ℕ → Seminorm 𝕜 E} (hm : Monotone p)
    {z : (n : ℕ) → Factor (p n)} (hz : ∀ n, link (hm (Nat.le_succ n)) (z (n + 1)) = z n)
    (x : E) {n m : ℕ} (hnm : n ≤ m) :
    dist (z n) (coordinate (p n) x) ≤ dist (z m) (coordinate (p m) x) := by
  apply monotone_nat_of_le_succ (f := fun k ↦ dist (z k) (coordinate (p k) x)) _ hnm
  intro k
  rw [dist_eq_norm, dist_eq_norm, ← hz k, ← link_coordinate (hm (Nat.le_succ k)) x,
    ← map_sub]
  exact norm_link_le _ _

/-- With increasing defining seminorms the diagonal range is exactly the compatible tuples;
density of its projections alone would not give surjectivity onto this inverse limit. -/
theorem mem_range_iff_compatible [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    [CompleteSpace E] {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (hm : Monotone p)
    (z : (n : ℕ) → Factor (p n)) : z ∈ LinearMap.range (diagonal p) ↔
      ∀ n, link (hm (Nat.le_succ n)) (z (n + 1)) = z n := by
  constructor
  · rintro ⟨x, rfl⟩ n
    exact link_coordinate _ _
  intro hz
  choose x hx using fun m ↦ (denseRange_coordinate (p m)).exists_dist_lt (z m)
    (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  apply (isClosed_range_diagonal hp).mem_of_tendsto (b := atTop) (f := fun m ↦ diagonal p (x m)) _
    (Eventually.of_forall fun m ↦ LinearMap.mem_range_self _ _)
  refine tendsto_pi_nhds.mpr fun n ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
  filter_upwards [eventually_ge_atTop n, he] with m hnm hem
  rw [dist_comm]
  exact ((dist_coordinate_antitone_bound hm hz (x m) hnm).trans_lt (hx m)).trans hem

/-- The restricted coordinate norms define the subspace topology on any linear subspace of
the product. No closedness or completeness is needed for this conclusion. -/
theorem withSeminorms_submodule (𝕜 : Type*) [RCLike 𝕜] {B : ℕ → Type*}
    [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace 𝕜 (B n)]
    (S : Submodule 𝕜 ((n : ℕ) → B n)) :
    WithSeminorms (fun n ↦ (normSeminorm 𝕜 (B n)).comp ((LinearMap.proj n).comp S.subtype)) := by
  let e : ℕ ≃ Σ _ : ℕ, Unit :=
    ⟨fun n ↦ ⟨n, ()⟩, Sigma.fst, fun _ ↦ rfl, fun ⟨_, ()⟩ ↦ rfl⟩
  have hp := (withSeminorms_pi fun n ↦ norm_withSeminorms 𝕜 (B n)).congr_equiv e
  exact Topology.IsInducing.withSeminorms (f := S.subtype) hp .subtypeVal

open scoped ComplexOrder in
private theorem polynormable_of_real_locallyConvex [UniformSpace E] [IsUniformAddGroup E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [ContinuousSMul ℝ E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] : PolynormableSpace 𝕜 E := by
  let : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.ofBasisZero 𝕜 E id _
    (LocallyConvexSpace.convex_basis_zero ℝ E) fun s hs ↦
      convex_of_nonneg_surjective_algebraMap _ (fun _ ↦ RCLike.nonneg_iff_exists_ofReal.mp) hs.2
  infer_instance

universe u

/-- **Fréchet space representation.** Over the real or complex scalars, a topological vector
space is metrizable, locally convex and complete for its additive uniformity if and only if it
is linearly homeomorphic to a closed subspace of a countable product of Banach spaces. Convexity
uses the underlying real vector space; the equivalence is linear over the original scalar field.
The product carries its product topology, with no separability hypothesis.

Source: F. Paulin, *Topologie, analyse et calcul différentiel*, §3.4, Exercise E.45(ii),
pp. 116, 120; D. Vogt, *Lectures on Fréchet spaces*, §1, Theorem 1.9, pp. 5–6. -/
theorem frechet_iff_closed_subspace_banach_product (𝕜 : Type*) (E : Type u) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [ContinuousSMul ℝ E] [ContinuousSMul 𝕜 E] :
    (TopologicalSpace.MetrizableSpace E ∧ LocallyConvexSpace ℝ E ∧ CompleteSpace E) ↔
    ∃ (B : ℕ → Type u) (g : ∀ n, NormedAddCommGroup (B n)), letI := g
      ∃ (v : ∀ n, NormedSpace 𝕜 (B n)), letI := v
        (∀ n, CompleteSpace (B n)) ∧ ∃ S : Submodule 𝕜 ((n : ℕ) → B n),
          IsClosed (S : Set ((n : ℕ) → B n)) ∧ Nonempty (E ≃L[𝕜] S) := by
  constructor
  · rintro ⟨hm, hc, hd⟩
    let := polynormable_of_real_locallyConvex (𝕜 := 𝕜) (E := E)
    obtain ⟨p, _, hp⟩ := exists_monotone_withSeminorms 𝕜 E
    exact ⟨fun n ↦ Factor (p n), fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun _ ↦ inferInstance, LinearMap.range (diagonal p), isClosed_range_diagonal hp,
      ⟨equivRange hp⟩⟩
  · rintro ⟨B, g, v, hB, S, hS, ⟨e⟩⟩
    have : CompleteSpace S := hS.isComplete.completeSpace_coe
    have : IsUniformAddGroup S := IsUniformAddGroup.comap S.subtype.toAddMonoidHom
    have : TopologicalSpace.MetrizableSpace S :=
      Topology.IsEmbedding.subtypeVal.metrizableSpace (Y := ((n : ℕ) → B n))
    let : PolynormableSpace 𝕜 E := e.PolynormableSpace
    exact ⟨e.toHomeomorph.isEmbedding.metrizableSpace,
      (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace,
      (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).2 inferInstance⟩

end FrechetBanachProduct
