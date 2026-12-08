/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The shrinking-neighbourhood argument is adapted in part from Mathlib's
`Mathlib/Topology/Algebra/IsUniformGroup/Basic.lean`:
Copyright (c) 2018 Patrick Massot. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Patrick Massot, Johannes Hölzl.
-/

module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Open mapping for Fréchet spaces

We use the additive uniformity and a countable neighbourhood basis, not a defining norm.

Source: Frédéric Paulin, *Topologie, analyse et calcul différentiel*, Definition 3.15,
Theorem 6.26 and its proper-range remark, Corollaries 6.27–6.28, Theorem 6.29 and
Proposition 6.30 (pp. 113–115, 197–199); Exercise E.45(i) (pp. 119–120).
-/

public section

open Filter Function Set
open scoped Topology Pointwise

namespace FrechetOpenMapping

section Category

variable {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E] [AddCommGroup F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousSMul ℝ F]

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] in
private theorem interior_closure_image (T : E →L[ℝ] F) (h : ¬ IsMeagre (range T))
    {V : Set E} (hV : V ∈ 𝓝 0) : (interior (closure (T '' V))).Nonempty := by
  classical
  by_contra! he
  have hnd : IsNowhereDense (T '' V) := he
  let c (n : ℕ) : ℝ := 2 ^ n
  have hc (n : ℕ) : c n ≠ 0 := by positivity [c]
  let d (n : ℕ) := (Homeomorph.smulOfNeZero (c n) (hc n) : F ≃ₜ F)
  apply h
  apply IsMeagre.mono (s := ⋃ n, d n '' (T '' V)) _ (isMeagre_iUnion fun n ↦
    (d n).isInducing.isMeagre_image hnd.isMeagre)
  rintro _ ⟨x, rfl⟩
  have ht : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) • x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).smul_const x
  obtain ⟨n, hn⟩ := (ht.eventually_mem hV).exists
  refine mem_iUnion.2 ⟨n, _, ⟨_, hn, rfl⟩, ?_⟩
  change (2 : ℝ) ^ n • T ((1 / 2 : ℝ) ^ n • x) = T x
  rw [map_smul, smul_smul, ← mul_pow]
  norm_num

private theorem closure_image_mem (T : E →L[ℝ] F) (h : ¬ IsMeagre (range T))
    {U : Set E} (hU : U ∈ 𝓝 0) : closure (T '' U) ∈ 𝓝 0 := by
  obtain ⟨V, hV, -, hneg, hsum⟩ := exists_closed_nhds_zero_neg_eq_add_subset hU
  let A := T '' V
  obtain ⟨y, hy⟩ := interior_closure_image T h hV
  obtain ⟨_, hz, x, hx, rfl⟩ := mem_closure_iff_nhds.1 (interior_subset hy) _
    (isOpen_interior.mem_nhds hy)
  have hn : Tendsto (fun z : F ↦ z + T x) (𝓝 0) (𝓝 (T x)) := by
    simpa using (continuous_add_const (T x)).tendsto 0
  filter_upwards [hn (mem_interior_iff_mem_nhds.mp hz)] with z hza
  have key : MapsTo (fun a : F ↦ a - T x) A (T '' U) := by
    rintro _ ⟨w, hw, rfl⟩
    have hnx : -x ∈ V := hneg ▸ (show -x ∈ -V by simpa using hx)
    exact ⟨w + -x, hsum (Set.add_mem_add hw hnx), by simp [sub_eq_add_neg]⟩
  simpa using (key.closure (continuous_sub_right (T x))) hza

end Category

section Lifting

variable {E F : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]

omit [IsUniformAddGroup E] in
private theorem small_tails {u : ℕ → Set E} (hu : (𝓝 0).HasAntitoneBasis u)
    (hadd : ∀ n, u (n + 1) + u (n + 1) ⊆ u n) {a : ℕ → E}
    (ha : ∀ n, a (n + 1) - a n ∈ u (n + 1)) {m n : ℕ} (hmn : m ≤ n) :
    a n - a m ∈ u m := by
  apply Nat.decreasingInduction' (motive := fun k ↦ a n - a k ∈ u k) _ hmn
  · simpa using mem_of_mem_nhds (hu.mem n)
  · intro k _ _ hk
    convert hadd k (Set.add_mem_add hk (ha k)) using 1
    abel

private theorem cauchy_of_small_steps {u : ℕ → Set E} (hu : (𝓝 0).HasAntitoneBasis u)
    (hadd : ∀ n, u (n + 1) + u (n + 1) ⊆ u n) {a : ℕ → E}
    (ha : ∀ n, a (n + 1) - a n ∈ u (n + 1)) : CauchySeq a := by
  have hb := hu.toHasBasis.comap (fun p : E × E ↦ p.1 - p.2)
  rw [← uniformity_eq_comap_nhds_zero_swapped E] at hb
  rw [hb.cauchySeq_iff']
  exact fun n _ ↦ ⟨n, fun j hj ↦ small_tails hu hadd ha hj⟩

private theorem lift_from_closures [CompleteSpace E] [T2Space F]
    (T : E →+ F) (hT : Continuous T) {u : ℕ → Set E} (hu : (𝓝 0).HasAntitoneBasis u)
    (hadd : ∀ n, u (n + 1) + u (n + 1) ⊆ u n)
    {w : ℕ → Set F} (hw : (𝓝 0).HasAntitoneBasis w) {v : ℕ → Set F}
    (hv : ∀ n, v n ∈ 𝓝 0) (hvw : ∀ n, v n ⊆ w n)
    (hc : ∀ n, v n ⊆ closure (T '' u (n + 1))) : v 0 ⊆ T '' closure (u 0) := by
  classical
  intro y hy
  have step (n : ℕ) (x : E) (hx : y - T x ∈ v n) :
      ∃ z, z - x ∈ u (n + 1) ∧ y - T z ∈ v (n + 1) := by
    have ht : Tendsto (fun b : F ↦ (y - T x) - b) (𝓝 (y - T x)) (𝓝 0) := by
      apply Continuous.tendsto' (f := fun b : F ↦ (y - T x) - b) (by fun_prop)
      exact sub_self _
    obtain ⟨_, hr, d, hd, rfl⟩ := mem_closure_iff_nhds.1 (hc n hx) _ (ht (hv (n + 1)))
    refine ⟨x + d, by simpa using hd, ?_⟩
    simpa [map_add, sub_sub] using hr
  let a : (n : ℕ) → {x : E // y - T x ∈ v n} :=
    Nat.rec (motive := fun n ↦ {x : E // y - T x ∈ v n}) ⟨0, by simpa using hy⟩
      fun n x ↦ ⟨(step n x.val x.property).choose, (step n x.val x.property).choose_spec.2⟩
  have ha (n : ℕ) : (a (n + 1)).val - (a n).val ∈ u (n + 1) := by
    change (step n (a n).val (a n).property).choose - (a n).val ∈ u (n + 1)
    exact (step n (a n).val (a n).property).choose_spec.1
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchy_of_small_steps (a := fun n ↦ (a n).val) hu hadd ha)
  have hstart (n : ℕ) : (a n).val ∈ u 0 := by
    simpa only [show (a 0).val = 0 from rfl, sub_zero] using
      small_tails (a := fun j ↦ (a j).val) hu hadd ha (Nat.zero_le n)
  refine ⟨x, mem_closure_of_tendsto hx (Eventually.of_forall hstart), ?_⟩
  have hy' := hw.tendsto fun n ↦ hvw n (a n).property
  have hTx : Tendsto (fun n ↦ T (a n).val) atTop (𝓝 (T x)) := (hT.tendsto x).comp hx
  have hlim : Tendsto (fun n ↦ y - T (a n).val) atTop (𝓝 (y - T x)) :=
    tendsto_const_nhds.sub hTx
  exact (sub_eq_zero.mp (tendsto_nhds_unique hlim hy')).symm

end Lifting

section OpenMapping

variable {E F : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
  [FirstCountableTopology E] [CompleteSpace E] [Module ℝ E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
  [FirstCountableTopology F] [Module ℝ F] [ContinuousSMul ℝ F]

private theorem image_mem_of_nonmeagre (T : E →L[ℝ] F) (h : ¬ IsMeagre (range T))
    {U : Set E} (hU : U ∈ 𝓝 0) : T '' U ∈ 𝓝 0 := by
  obtain ⟨C, hC, hclosed, hCU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨b, hb, hbadd⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  obtain ⟨k, hk⟩ := hb.mem_iff.1 hC
  let u (n : ℕ) := b (k + n)
  have hu : (𝓝 0).HasAntitoneBasis u := hb.comp_strictMono (fun _ _ hlt ↦ Nat.add_lt_add_left hlt k)
  have hadd (n : ℕ) : u (n + 1) + u (n + 1) ⊆ u n := by
    simpa [u, Nat.add_assoc] using hbadd (k + n)
  obtain ⟨w, hw, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero F
  let v (n : ℕ) := w n ∩ closure (T '' u (n + 1))
  have hv (n : ℕ) : v n ∈ 𝓝 0 := inter_mem (hw.mem n) (closure_image_mem T h (hu.mem _))
  apply mem_of_superset (hv 0)
  apply Subset.trans (lift_from_closures T.toLinearMap.toAddMonoidHom T.continuous hu hadd hw hv
    (fun _ ↦ inter_subset_left) (fun _ ↦ inter_subset_right))
  exact image_mono ((hclosed.closure_subset_iff.mpr (by simpa [u] using hk)).trans hCU)

private theorem onto_of_nonmeagre (T : E →L[ℝ] F) (h : ¬ IsMeagre (range T)) : Surjective T := by
  have hn := image_mem_of_nonmeagre T h (U := univ) univ_mem
  have hr : (T.toLinearMap.range : Set F) ∈ 𝓝 0 := by simpa [LinearMap.coe_range] using hn
  exact LinearMap.range_eq_top.1 ((absorbent_nhds_zero (𝕜 := ℝ) hr).submodule_eq_top)

end OpenMapping

section Consequences

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
  [FirstCountableTopology E] [CompleteSpace E] [Module 𝕜 E] [ContinuousSMul 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F] [T2Space F]
  [FirstCountableTopology F] [CompleteSpace F] [Module 𝕜 F] [ContinuousSMul 𝕜 F]
  [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [ContinuousSMul ℝ F]

omit [T2Space E] [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] in
/-- A continuous linear surjection between Fréchet spaces over the reals or complexes is open.
The open mapping argument does not need local convexity. -/
theorem isOpenMap_of_surjective (T : E →L[𝕜] F) (hT : Surjective T) : IsOpenMap T := by
  have : (uniformity F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have h : ¬ IsMeagre (range T) := hT.range_eq ▸ not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  apply (IsTopologicalAddGroup.isOpenMap_iff_nhds_zero (f := T)).2
  intro U hU
  exact mem_of_superset (image_mem_of_nonmeagre (T.restrictScalars ℝ) h hU)
    (image_preimage_subset _ _)

omit [T2Space E] [ContinuousSMul 𝕜 E] [CompleteSpace F] [ContinuousSMul 𝕜 F] in
/-- If a continuous linear map between Fréchet spaces is not onto, its range is a meagre
subset of the target, even when that range is dense. -/
theorem isMeagre_range_of_not_surjective (T : E →L[𝕜] F) (hT : ¬ Surjective T) :
    IsMeagre (range T) := by
  by_contra h
  exact hT (onto_of_nonmeagre (T.restrictScalars ℝ) h)

/-- Let `E` and `F` be Hausdorff, first countable, complete topological vector spaces over
$\Bbbk = \mathbb R$ or $\mathbb C$, with their additive uniformities, and let $T : E \to F$ be a
continuous linear surjection. The map $x + \ker T \mapsto T x$ is a linear equivalence from the
quotient $E / \ker T$ onto `F` that is a homeomorphism for the quotient topology. -/
noncomputable def quotKerEquiv (T : E →L[𝕜] F) (hT : Surjective T) :
    (E ⧸ T.ker) ≃L[𝕜] F := by
  let e := T.toLinearMap.quotKerEquivOfSurjective hT
  have hc : Continuous e := T.ker.isQuotientMap_mkQ.continuous_iff.2 T.continuous
  have ho : IsOpenMap e := T.ker.isOpenQuotientMap_mkQ.isOpenMap_iff.mpr
    (isOpenMap_of_surjective T hT)
  exact { e with
    continuous_toFun := hc
    continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousOpen hc ho).continuous_symm }

omit [T2Space E] [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] in
@[simp] theorem quotKerEquiv_mk (T : E →L[𝕜] F) (hT : Surjective T) (x : E) :
    quotKerEquiv T hT (T.ker.mkQ x) = T x := by
  exact T.toLinearMap.quotKerEquivOfSurjective_apply_mk hT x

omit [T2Space E] [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] in
/-- A continuous linear bijection of Fréchet spaces has continuous inverse. -/
theorem continuous_symm (e : E ≃ₗ[𝕜] F) (he : Continuous e) : Continuous e.symm := by
  let T : E →L[𝕜] F := ⟨e.toLinearMap, he⟩
  exact (e.toEquiv.toHomeomorphOfContinuousOpen he
    (isOpenMap_of_surjective T e.surjective)).continuous_symm

omit [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] in
/-- A linear map between Fréchet spaces is continuous exactly when its graph is closed
in the product of the original topologies. -/
theorem continuous_iff_isClosed_graph (S : E →ₗ[𝕜] F) :
    Continuous S ↔ IsClosed (S.graph : Set (E × F)) := by
  constructor
  · intro hS
    exact isClosed_eq continuous_snd (hS.comp continuous_fst)
  · intro hg
    let G := (S.restrictScalars ℝ).graph
    have hG : IsClosed (G : Set (E × F)) := hg
    have : FirstCountableTopology G :=
      TopologicalSpace.Subtype.firstCountableTopology (G : Set (E × F))
    have : IsUniformAddGroup G := .comap G.subtype.toAddMonoidHom
    have : CompleteSpace G := completeSpace_coe_iff_isComplete.mpr hG.isComplete
    let p := (LinearMap.fst ℝ E F).comp G.subtype
    have hp : Bijective p := by
      constructor
      · intro a b hab
        apply Subtype.ext
        apply Prod.ext (show a.val.1 = b.val.1 from hab)
        calc a.val.2 = S a.val.1 := a.property
             _ = S b.val.1 := congrArg S hab
             _ = b.val.2 := b.property.symm
      · exact fun x ↦ ⟨⟨(x, S x), rfl⟩, rfl⟩
    let e := LinearEquiv.ofBijective p hp
    have hi : Continuous e.symm := continuous_symm e (continuous_fst.comp continuous_subtype_val)
    have hs : ∀ x, (e.symm x).val.2 = S x := fun x ↦ by
      have hx : (e.symm x).val.1 = x := e.apply_symm_apply x
      exact (show (e.symm x).val.2 = S (e.symm x).val.1 from (e.symm x).property).trans
        (congrArg S hx)
    exact ((continuous_snd.comp continuous_subtype_val).comp hi).congr hs

omit [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] in
/-- Sequential closed graph criterion at zero, using the original space topologies. Let `E` and `F`
be Hausdorff, first countable, complete real topological vector spaces, with their additive
uniformities, that are modules over $\Bbbk = \mathbb R$ or $\mathbb C$ extending their real
structure. A `𝕜`-linear map $S : E \to F$ is continuous if and only if, for every sequence
$x_n \to 0$ in `E` and every $y \in F$, $S x_n \to y$ implies $y = 0$. -/
theorem continuous_iff_seq_graph_zero (S : E →ₗ[𝕜] F) :
    Continuous S ↔ ∀ (a : ℕ → E) (y : F), Tendsto a atTop (𝓝 0) →
      Tendsto (S ∘ a) atTop (𝓝 y) → y = 0 := by
  constructor
  · intro hc a y ha hy
    exact tendsto_nhds_unique hy (by simpa using (hc.tendsto 0).comp ha)
  · intro h
    apply (continuous_iff_isClosed_graph S).2
    apply IsSeqClosed.isClosed
    intro p z hp hz
    have hx := (continuous_fst.tendsto z).comp hz
    have hy := (continuous_snd.tendsto z).comp hz
    have h₁ : Tendsto (fun n ↦ (p n).1 - z.1) atTop (𝓝 0) := by
      simpa using hx.sub (tendsto_const_nhds (x := z.1))
    have h₂ : Tendsto (S ∘ fun n ↦ (p n).1 - z.1) atTop (𝓝 (z.2 - S z.1)) := by
      have hpn (n : ℕ) : S (p n).1 = (p n).2 := (hp n).symm
      simpa [Function.comp_def, map_sub, hpn] using hy.sub (tendsto_const_nhds (x := S z.1))
    exact sub_eq_zero.mp (h _ _ h₁ h₂)

omit [ContinuousSMul 𝕜 E] in
/-- For a linear map of Fréchet spaces, continuity for the original topologies is equivalent
to continuity when both spaces carry the weak topology of their continuous duals. -/
theorem continuous_iff_weak [LocallyConvexSpace ℝ F] (S : E →ₗ[𝕜] F) :
    Continuous S ↔ Continuous (fun x : WeakSpace 𝕜 E ↦
      toWeakSpace 𝕜 F (S ((toWeakSpace 𝕜 E).symm x))) := by
  constructor
  · intro h
    exact (WeakSpace.map (⟨S, h⟩ : E →L[𝕜] F)).continuous
  · intro hw
    have : SeparatingDual 𝕜 F := ⟨fun y hy ↦ by
      obtain ⟨l, hl⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hy
      exact ⟨l, fun h ↦ by simp [h] at hl⟩⟩
    apply (continuous_iff_seq_graph_zero S).2
    intro a y ha hy
    have h₀ := (hw.tendsto (toWeakSpace 𝕜 E 0)).comp
      (((toWeakSpaceCLM 𝕜 E).continuous.tendsto 0).comp ha)
    have h₁ := ((toWeakSpaceCLM 𝕜 F).continuous.tendsto y).comp hy
    apply (toWeakSpace 𝕜 F).injective
    exact tendsto_nhds_unique h₁ (by simpa [Function.comp_def] using h₀)

end Consequences

section Quotients

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
  [FirstCountableTopology E] [CompleteSpace E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

/-- Let `E` be a complete, first countable, locally convex topological vector space over
$\Bbbk = \mathbb R$ or $\mathbb C$, with its additive uniformity. A quotient of `E` by a closed
linear subspace, with its quotient topology and additive uniformity, is a topological vector space
and is Hausdorff, first countable, locally convex and complete. This applies to the kernel of any
continuous linear map into a Hausdorff space. -/
theorem quotient_frechet (N : Submodule 𝕜 E) (hN : IsClosed (N : Set E)) :
    ContinuousSMul 𝕜 (E ⧸ N) ∧ T2Space (E ⧸ N) ∧ FirstCountableTopology (E ⧸ N) ∧
      LocallyConvexSpace ℝ (E ⧸ N) ∧
      @CompleteSpace (E ⧸ N) (IsTopologicalAddGroup.rightUniformSpace (E ⧸ N)) := by
  have : IsClosed (N.toAddSubgroup : Set E) := hN
  refine ⟨inferInstance, inferInstanceAs (T2Space (E ⧸ N.toAddSubgroup)),
    inferInstanceAs (FirstCountableTopology (E ⧸ N.toAddSubgroup)), ?_,
    QuotientAddGroup.completeSpace_right E N.toAddSubgroup⟩
  apply (locallyConvexSpace_iff_exists_convex_subset_zero ℝ (E ⧸ N)).2
  intro U hU
  obtain ⟨V, hV, hc, hsub⟩ := (locallyConvexSpace_iff_exists_convex_subset_zero ℝ E).1
    inferInstance _ ((N.continuous_mkQ.tendsto' 0 0 (map_zero _)) hU)
  exact ⟨N.mkQ '' V, by simpa using N.isOpenMap_mkQ.image_mem_nhds hV,
    hc.linear_image (N.mkQ.restrictScalars ℝ), image_subset_iff.2 hsub⟩

end Quotients

/-- A one-sided comparison of two complete norms implies the reverse comparison. The two
normed realizations of the vector space are identified by `e`; for two norms on the same
vector space this identification is the identity. -/
theorem reverse_norm_bound {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (e : E ≃ₗ[𝕜] F) {C : ℝ} (h : ∀ x, ‖e x‖ ≤ C * ‖x‖) :
    ∃ D > (0 : ℝ), ∀ x, ‖x‖ ≤ D * ‖e x‖ := by
  let T := e.toLinearMap.mkContinuous C h
  obtain ⟨D, hD, hpre⟩ := T.exists_preimage_norm_le e.surjective
  refine ⟨D, hD, fun x ↦ ?_⟩
  obtain ⟨z, hz, hb⟩ := hpre (e x)
  exact e.injective (show e z = e x from hz) ▸ hb

end FrechetOpenMapping
