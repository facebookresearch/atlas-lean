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

Each factor is the uniform completion for a single seminorm on the original vector space.
Its defining uniformity is the one induced by that seminorm, not by the whole family.

Sources: D. Vogt, *Lectures on Fréchet spaces*, §1, Theorem 1.9, pp. 5–6;
F. Paulin, *Topologie, analyse et calcul différentiel*, §3.4, Exercise E.45(ii), pp. 116, 120.
-/

@[expose] public section

noncomputable section

open Set Filter Topology UniformSpace

namespace FrechetBanachProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- **Carrier for one seminorm.** For a real or complex vector space `E` and a seminorm `p`,
`SeminormCarrier p` is the type `E`, with its seminormed group structure supplied by `p`.

Source: derived here. -/
def SeminormCarrier (_p : Seminorm 𝕜 E) := E

instance (p : Seminorm 𝕜 E) : SeminormedAddCommGroup (SeminormCarrier p) :=
  p.toSeminormedAddCommGroup

instance (p : Seminorm 𝕜 E) : Module 𝕜 (SeminormCarrier p) := inferInstanceAs (Module 𝕜 E)

instance (p : Seminorm 𝕜 E) : NormedSpace 𝕜 (SeminormCarrier p) where
  norm_smul_le a x := (map_smul_eq_mul p a x).le

/-- **Completed seminorm factor.** For a seminorm `p` on a real or complex vector space `E`,
`Factor p` is `UniformSpace.Completion (SeminormCarrier p)`, formed for the pseudodistance
`(x, y) ↦ p (x - y)`.

Source: Vogt, Theorem 1.9, pp. 5–6; the completion construction is made explicit here. -/
abbrev Factor (p : Seminorm 𝕜 E) := Completion (SeminormCarrier p)

/-- **Coordinate in a seminorm completion.** For a seminorm `p` on a real or complex vector
space `E`, `coordinate p` is the linear map sending `x : E` to the canonical image of
`x : SeminormCarrier p` in `Factor p`.

Source: derived here. -/
def coordinate (p : Seminorm 𝕜 E) : E →ₗ[𝕜] Factor p :=
  (Completion.toComplL : SeminormCarrier p →L[𝕜] Factor p).toLinearMap

/-- **Norm of a completed coordinate.** For a seminorm `p` on a real or complex vector space `E`,
`‖coordinate p x‖ = p x` for each `x : E`.

Source: derived here. -/
@[simp] theorem norm_coordinate (p : Seminorm 𝕜 E) (x : E) : ‖coordinate p x‖ = p x :=
  @Completion.norm_coe (SeminormCarrier p) _ x

/-- **Distance between completed coordinates.** For a seminorm `p` on a real or complex vector
space `E`, `dist (coordinate p x) (coordinate p y) = p (x - y)` for all `x y : E`.

Source: derived here. -/
theorem dist_coordinate (p : Seminorm 𝕜 E) (x y : E) :
    dist (coordinate p x) (coordinate p y) = p (x - y) := by
  rw [dist_eq_norm, ← map_sub, norm_coordinate]

/-- **Equality of completed coordinates.** For a seminorm `p` on a real or complex vector
space `E` and `x y : E`, `coordinate p x = coordinate p y` if and only if `p (x - y) = 0`.

Source: derived here. -/
theorem coordinate_eq_iff (p : Seminorm 𝕜 E) (x y : E) :
    coordinate p x = coordinate p y ↔ p (x - y) = 0 := by
  rw [← dist_eq_zero, dist_coordinate]

/-- **Density of the coordinate image.** For every seminorm `p` on a real or complex vector space
`E`, the range of `coordinate p : E →ₗ[𝕜] Factor p` is dense in `Factor p`.

Source: derived here. -/
theorem denseRange_coordinate (p : Seminorm 𝕜 E) : DenseRange (coordinate p) :=
  (Completion.denseRange_coe : DenseRange ((↑) : SeminormCarrier p → Factor p))

/-- **Diagonal into the completed factors.** For a sequence `p` of seminorms on a real or
complex vector space `E`, `diagonal p` is the linear map `x ↦ (n ↦ coordinate (p n) x)` into
`(n : ℕ) → Factor (p n)`.

Source: Vogt, Theorem 1.9, pp. 5–6. -/
def diagonal (p : ℕ → Seminorm 𝕜 E) : E →ₗ[𝕜] ((n : ℕ) → Factor (p n)) :=
  LinearMap.pi fun n ↦ coordinate (p n)

private theorem comap_coordinate (p : Seminorm 𝕜 E) :
    UniformSpace.comap (coordinate p) inferInstance = p.toSeminormedAddCommGroup.toUniformSpace :=
  (Completion.isUniformInducing_coe (SeminormCarrier p)).comap_uniformSpace

/-- **Uniform embedding into the factors.** For a Hausdorff real or complex space `E` with its
additive uniformity and a sequence `p` of seminorms defining its topology (`WithSeminorms p`),
`diagonal p` is a uniform embedding into the product of the `Factor (p n)`.

Source: derived here. -/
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

/-- **Diagonal equivalence onto its range.** For a Hausdorff real or complex vector space
`E` with its additive uniformity and topology defined by a sequence `p` of seminorms
(`WithSeminorms p`), `equivRange` is the linear homeomorphism `x ↦ ⟨diagonal p x, …⟩` onto
`LinearMap.range (diagonal p)` with its subspace topology in the product of the factors.

Source: derived here. -/
def equivRange (hp : WithSeminorms p) : E ≃L[𝕜] LinearMap.range (diagonal p) := by
  let h := isUniformEmbedding_diagonal hp
  let e := LinearEquiv.ofInjective (diagonal p) h.injective
  refine ⟨e, h.isEmbedding.continuous.subtype_mk _, h.isEmbedding.continuous_iff.mpr ?_⟩
  convert! (continuous_subtype_val : Continuous ((↑) : LinearMap.range (diagonal p) → _)) using 1
  funext x
  exact congrArg Subtype.val (e.apply_symm_apply x)

/-- **Coercion of the diagonal equivalence.** For a Hausdorff real or complex space `E` with
its additive uniformity and defining sequence `p` of seminorms (`hp : WithSeminorms p`), the
underlying tuple of `equivRange hp x` equals `diagonal p x` for every `x : E`.

Source: derived here. -/
@[simp] theorem coe_equivRange (hp : WithSeminorms p) (x : E) :
    (equivRange hp x : (n : ℕ) → Factor (p n)) = diagonal p x := rfl

/-- **Closed diagonal range.** Let `E` be a real or complex vector space that is Hausdorff
and complete for its additive uniformity. If a sequence `p` of seminorms defines its topology
(`WithSeminorms p`), then `LinearMap.range (diagonal p)` is closed in the product
`(n : ℕ) → Factor (p n)`.

Source: Paulin, Exercise E.45(ii), p. 116; the closed-range criterion is derived here. -/
theorem isClosed_range_diagonal [CompleteSpace E] (hp : WithSeminorms p) :
    IsClosed (LinearMap.range (diagonal p) : Set ((n : ℕ) → Factor (p n))) :=
  (isUniformEmbedding_diagonal hp).isClosedEmbedding.isClosed_range

end Representation

/-- **Increasing defining seminorms.** Let `E` be a module over a normed field, with a
first-countable topological additive group structure. If `E` is polynormable over that field,
there exists a sequence `p` of seminorms with `Monotone p` and `WithSeminorms p`.

Source: derived here. -/
theorem exists_monotone_withSeminorms (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [FirstCountableTopology E]
    [PolynormableSpace 𝕜 E] : ∃ p : ℕ → Seminorm 𝕜 E, Monotone p ∧ WithSeminorms p := by
  obtain ⟨p, hc, h⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).exists_antitone_subbasis
  have hp : WithSeminorms p := SeminormFamily.withSeminorms_of_hasBasis p <| h.1.to_hasBasis
    (fun n _ ↦ ⟨_, SeminormFamily.basisSets_singleton_mem p n one_pos, Subset.rfl⟩)
    (fun U hU ↦ h.1.mem_iff.mp (SeminormFamily.basisSets_mem_nhds p hc U hU))
  exact ⟨_, fun _ _ hij ↦ Finset.sup_mono (Finset.Iic_subset_Iic.mpr hij), hp.partial_sups⟩

/-- **Connecting map for two seminorms.** If `p ≤ q` pointwise on a real or complex vector
space `E`, `link h : Factor q →L[𝕜] Factor p` is the completion of the identity map from
`SeminormCarrier q` to `SeminormCarrier p`, extending `coordinate q x ↦ coordinate p x`.

Source: Vogt, Theorem 1.9, pp. 5–6. -/
def link {p q : Seminorm 𝕜 E} (h : p ≤ q) : Factor q →L[𝕜] Factor p := by
  let f : SeminormCarrier q →ₗ[𝕜] SeminormCarrier p := (LinearMap.id : E →ₗ[𝕜] E)
  refine (f.mkContinuous 1 ?_).completion
  intro x
  change p (x : E) ≤ 1 * q (x : E)
  rw [one_mul]
  exact h x

/-- **Connecting map on a coordinate.** If `p ≤ q` are seminorms on a real or complex vector space
`E`, then `link h (coordinate q x) = coordinate p x` for every `x : E`.

Source: derived here. -/
@[simp] theorem link_coordinate {p q : Seminorm 𝕜 E} (h : p ≤ q) (x : E) :
    link h (coordinate q x) = coordinate p x := by
  unfold link coordinate
  exact ContinuousLinearMap.completion_apply_coe (α := SeminormCarrier q) (β := SeminormCarrier p)
    (σ := RingHom.id 𝕜) _ x

/-- **Norm bound for a connecting map.** If `p ≤ q` are seminorms on a real or complex vector
space `E`, then `‖link h z‖ ≤ ‖z‖` for each `z : Factor q`.

Source: derived here. -/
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

/-- **Compatible tuples in the diagonal range.** Suppose that the real or complex space `E`
is Hausdorff and complete for its additive uniformity and that an increasing sequence `p` of
seminorms defines its topology (`WithSeminorms p`). A tuple `z : (n : ℕ) → Factor (p n)`
belongs to `LinearMap.range (diagonal p)` if and only if, for every `n`, the link from factor
`n + 1` to factor `n` sends `z (n + 1)` to `z n`.

Source: Vogt, Theorem 1.9, pp. 5–6. -/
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

/-- **Coordinate seminorms on a product subspace.** Let `B n` be normed spaces over the
same real or complex field. For every linear subspace `S` of the countable product
`(n : ℕ) → B n`, the seminorms `x ↦ ‖(x : (n : ℕ) → B n) n‖` define its subspace topology
for the product topology.

Source: derived here. -/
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

/-- **Fréchet space representation.** Let `E` be a vector space over the real or complex
field `𝕜` with its additive uniformity, compatible real scalar restriction, and continuous real
and `𝕜`-scalar actions. Then `E` is metrizable, locally convex over `ℝ`, and complete if and
only if there are Banach spaces `B n` over `𝕜`, for `n : ℕ`, and a closed linear subspace `S`
of their product such that `E ≃L[𝕜] S`. The product has its product topology, and `S` its
subspace topology.

Source: Paulin, Exercise E.45(ii), pp. 116, 120; Vogt, Theorem 1.9, pp. 5–6. -/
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
