/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.GDelta.Basic
public import MathlibExt.Analysis.FunctionalAnalysis.ScottishBook15Point1

import MathlibExt.Analysis.LocallyConvex.FrechetOpenMapping
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Open mapping theorem for Fréchet spaces

The complete translation-invariant metric in `IsTypeF` supplies the additive uniformity and
completeness needed by the existing Fréchet results. Quotient metrics are transported from the
target. The reverse comparison uses the Banach open mapping theorem on the two normed
realizations. Multiplication by `4⁻ⁿ` on bounded sequences gives a nonclosed range.

## Main results

* `MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted.open_mapping_frechet`
  proves the open mapping theorem, the quotient and proper-range assertions, the zero-map
  criterion, continuity of inverses, the closed-graph, sequential and weak continuity criteria,
  the comparison of complete scalar-homogeneous norms, and existence of a nonclosed range.

The private helpers are
`MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted.typeF_metric`,
`MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted.reverse_bound`,
`MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted.typeF_of_metric`,
`MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted.typeF_of_equiv`,
`MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted.geometric`,
`MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted.geometricOperator`, and
`MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted.geometricOperator_not_closed`.

Source: Frédéric Paulin, [*Topologie, analyse et calcul
différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf),
ENS, 2008–2009: Definition 3.15(3), pp. 113–114 (invariant complete metric). The closed-subspace
quotient result is posed as an exercise in E.45(i), p. 116, with solution pp. 119–120. Theorem
6.26, its proof and subsequent remark, Corollaries 6.27–6.28, Theorem 6.29 and its sequential
criterion, and Proposition 6.30, pp. 197–199, give the open mapping, proper-range meagreness, norm
and continuity results. For a bounded operator with nonclosed range see J. K. Hunter and B.
Nachtergaele, [*Applied Analysis*, ch.
5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=15), Examples 5.3 and 5.28, pp. 92 and
104: the Volterra integral on the continuous functions on the unit interval, with the supremum
norm. The zero-map surjectivity criterion is elementary, not a separate assertion by Paulin; it is
proved over general scalar fields in
`MathlibExtTest/Analysis/LocallyConvex/FrechetOpenMapping.lean:45–54`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology BoundedContinuousFunction

namespace MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted

open MathlibExt.Analysis.FunctionalAnalysis.ScottishBook15Point1Wanted (IsTypeF)

private theorem typeF_metric (E : Type) [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] (h : IsTypeF E) :
    ∃ m : MetricSpace E, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace E› ∧
      @IsUniformAddGroup E m.toUniformSpace _ ∧ @CompleteSpace E m.toUniformSpace ∧
      (∀ x y z : E, @dist E m.toDist (x + z) (y + z) = @dist E m.toDist x y) := by
  rcases h with ⟨d, -, hzero, hcomm, htri, htrans, hopen, hcomplete, -, -⟩
  let m : MetricSpace E := MetricSpace.ofDistTopology d (fun x ↦ (hzero x x).2 rfl)
    hcomm htri (fun U ↦ by simpa only [hcomm] using hopen U) (fun x y ↦ (hzero x y).1)
  have hsub (x y z : E) : dist (x - z) (y - z) = dist x y := by
    change d (x - z) (y - z) = d x y
    simpa only [sub_add_cancel] using (htrans (x - z) (y - z) z).symm
  have hneg (x y : E) : dist (-x) (-y) = dist x y := by
    calc
      dist (-x) (-y) = dist ((-x) + (x + y)) ((-y) + (x + y)) :=
        (htrans (-x) (-y) (x + y)).symm
      _ = dist y x := by congr 1 <;> abel
      _ = dist x y := hcomm y x
  have hleft (x y z : E) : dist (z - x) (z - y) = dist x y := by
    rw [← hneg, neg_sub, neg_sub]
    exact hsub x y z
  have hbound (p q : E × E) : dist (p.1 - p.2) (q.1 - q.2) ≤ 2 * dist p q := by
    calc
      dist (p.1 - p.2) (q.1 - q.2) ≤
          dist (p.1 - p.2) (q.1 - p.2) + dist (q.1 - p.2) (q.1 - q.2) :=
        dist_triangle _ _ _
      _ = dist p.1 q.1 + dist p.2 q.2 := by rw [hsub, hleft]
      _ ≤ 2 * dist p q := by
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
  let : IsUniformAddGroup E := ⟨Metric.uniformContinuous_iff.2 fun ε hε ↦
    ⟨ε / 2, half_pos hε, fun p q hpq ↦ (hbound p q).trans_lt (by linarith)⟩⟩
  let : CompleteSpace E := Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨y, hy⟩ := hcomplete u (by
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      exact ⟨N, fun m n hm hn ↦ hN m hm n hn⟩)
    exact ⟨y, Metric.tendsto_atTop.2 hy⟩
  exact ⟨m, rfl, inferInstance, inferInstance, htrans⟩

private theorem reverse_bound {𝕜 : Type} [RCLike 𝕜] (V : Type) [AddCommGroup V]
    [Module 𝕜 V] (p q : AddGroupNorm V)
    (hp : ∀ (a : 𝕜) x, p (a • x) = ‖a‖ * p x)
    (hq : ∀ (a : 𝕜) x, q (a • x) = ‖a‖ * q x)
    (hpc : @CompleteSpace V p.toNormedAddCommGroup.toUniformSpace)
    (hqc : @CompleteSpace V q.toNormedAddCommGroup.toUniformSpace)
    (h : ∃ C ≥ (0 : ℝ), ∀ x, q x ≤ C * p x) :
    ∃ D ≥ (0 : ℝ), ∀ x, p x ≤ D * q x := by
  let : NormedAddCommGroup V := p.toNormedAddCommGroup
  let : NormedSpace 𝕜 V := ⟨fun a x ↦ (hp a x).le⟩
  let : CompleteSpace V := hpc
  let : NormedAddCommGroup (ULift.{0} V) := inferInstance
  let : NormedSpace 𝕜 (ULift.{0} V) := inferInstance
  let : CompleteSpace (ULift.{0} V) := inferInstance
  let : NormedAddCommGroup V := q.toNormedAddCommGroup
  let : NormedSpace 𝕜 V := ⟨fun a x ↦ (hq a x).le⟩
  let : CompleteSpace V := hqc
  obtain ⟨C, -, hC⟩ := h
  let e : ULift.{0} V ≃ₗ[𝕜] V := ULift.moduleEquiv
  obtain ⟨D, hD, hb⟩ := FrechetOpenMapping.reverse_norm_bound e (C := C) (fun x ↦ hC x.down)
  exact ⟨D, hD.le, fun x ↦ hb (ULift.up x)⟩

private theorem typeF_of_metric (E : Type) [MetricSpace E] [AddCommGroup E]
    [Module ℝ E] [CompleteSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (htrans : ∀ x y z : E, dist (x + z) (y + z) = dist x y) : IsTypeF E := by
  refine ⟨dist, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm,
    dist_triangle, htrans, fun U ↦ ?_, ?_, continuous_add, continuous_smul⟩
  · simpa only [Metric.ball, subset_def, mem_ofPred_eq, dist_comm] using
      (Metric.isOpen_iff (s := U))
  · intro u hu
    have hc : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦ hN m n hm hn⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨y, Metric.tendsto_atTop.1 hy⟩

private theorem typeF_of_equiv (E F : Type) [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (e : E ≃L[ℝ] F) (hF : IsTypeF F) : IsTypeF E := by
  obtain ⟨m, hm, -, hc, ht⟩ := typeF_metric F hF
  cases hm
  let : MetricSpace F := m
  let e' : E ≃ₜ F := e.toHomeomorph
  let : MetricSpace E := e'.isEmbedding.comapMetricSpace e'
  let : CompleteSpace F := hc
  let ie : E ≃ᵢ F := { e'.toEquiv with isometry_toFun := fun _ _ ↦ rfl }
  let : CompleteSpace E := ie.completeSpace
  exact typeF_of_metric E (fun x y z ↦ by
    change dist (e (x + z)) (e (y + z)) = dist (e x) (e y)
    simpa only [map_add] using ht (e x) (e y) (e z))

private noncomputable def geometric {𝕜 : Type} [RCLike 𝕜] (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) : ℕ →ᵇ 𝕜 :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n ↦ (r : 𝕜) ^ n) 1 (fun n ↦ by
      simp only [norm_pow, RCLike.norm_ofReal, abs_of_nonneg hr]
      exact pow_le_one₀ hr hr1)

private noncomputable def geometricOperator (𝕜 : Type) [RCLike 𝕜] :
    (ℕ →ᵇ 𝕜) →L[𝕜] (ℕ →ᵇ 𝕜) :=
  ContinuousLinearMap.mul 𝕜 (ℕ →ᵇ 𝕜) (geometric (1 / 4) (by norm_num) (by norm_num))

private theorem geometricOperator_not_closed (𝕜 : Type) [RCLike 𝕜] :
    ¬ IsClosed (range (geometricOperator 𝕜)) := by
  let y : ℕ →ᵇ 𝕜 := geometric (1 / 2) (by norm_num) (by norm_num)
  have hyn (n : ℕ) : y n = (1 / 2 : 𝕜) ^ n := by simp [y, geometric, map_ofNat]
  have hy : y ∉ range (geometricOperator 𝕜) := by
    rintro ⟨f, hf⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖f‖ (by norm_num : (1 : ℝ) < 2)
    have he : (1 / 4 : 𝕜) ^ n * f n = (1 / 2 : 𝕜) ^ n := by
      simpa [geometricOperator, geometric, hyn, map_ofNat] using congrArg (fun g : ℕ →ᵇ 𝕜 ↦ g n) hf
    have hfn : f n = (2 : 𝕜) ^ n := by
      apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (1 / 4 : 𝕜) ≠ 0))
      rw [he, ← mul_pow]
      norm_num
    have hb := f.norm_coe_le_norm n
    rw [hfn, norm_pow] at hb
    norm_num at hb
    exact (not_lt_of_ge hb) hn
  have hc : y ∈ closure (range (geometricOperator 𝕜)) := by
    let f (N : ℕ) : ℕ →ᵇ 𝕜 := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n ↦ if n < N then (2 : 𝕜) ^ n else 0) ((2 : ℝ) ^ N) (fun n ↦ by
        split_ifs with hn
        · simp only [norm_pow]
          norm_num
          exact pow_le_pow_right₀ (by norm_num) hn.le
        · simp [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
    have hbound (N : ℕ) : dist (geometricOperator 𝕜 (f N)) y ≤ (1 / 2 : ℝ) ^ N := by
      rw [dist_eq_norm]
      apply (BoundedContinuousFunction.norm_le (by positivity)).2
      intro n
      by_cases hn : n < N
      · have he : (geometricOperator 𝕜 (f N)) n = y n := by
          simp only [geometricOperator, ContinuousLinearMap.mul_apply', mul_apply,
            geometric, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
            f, ite_eq_left hn, hyn]
          rw [← mul_pow]
          norm_num [map_ofNat]
        simp [he]
      · simp only [sub_apply]
        have he : (geometricOperator 𝕜 (f N)) n = 0 := by simp [geometricOperator, geometric, f, hn]
        rw [he, zero_sub, norm_neg, hyn, norm_pow]
        norm_num
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_not_gt hn)
    apply mem_closure_of_tendsto (b := atTop) (f := fun N ↦ geometricOperator 𝕜 (f N))
    · apply tendsto_iff_dist_tendsto_zero.2
      exact squeeze_zero (fun _ ↦ dist_nonneg) hbound
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    · exact Eventually.of_forall fun N ↦ mem_range_self (f N)
  exact fun h ↦ hy (h.closure_eq ▸ hc)

/-- **Open mapping theorem for Fréchet spaces and its consequences.** Let $\Bbbk$ be $\mathbb R$
or $\mathbb C$. A Fréchet space over $\Bbbk$ is a locally convex topological vector space whose
topology is induced by a complete translation-invariant metric. Let $E,F$ be such spaces.

* Let $T:E\to F$ be continuous and linear. If $T$ is onto, it is open, its kernel $N$ is closed,
  and $E/N$ with the quotient topology is Fréchet. The map $x+N\mapsto Tx$ is then a linear
  homeomorphism onto $F$. If $T$ is not onto, its range is meagre in $F$. There exist Fréchet
  spaces and a continuous linear map between them whose range is not closed.
  The zero map from $E$ to $F$ is onto exactly when $F=\{0\}$.
* A continuous linear bijection has continuous inverse. If two complete norms on one vector
  space satisfy $\|x\|_2\le C\|x\|_1$ for all $x$ and some $C\ge0$, then for some $D\ge0$
  one has $\|x\|_1\le D\|x\|_2$ for all $x$.
* For any linear map $S:E\to F$, continuity is equivalent to closedness of its graph in
  $E\times F$. It is also equivalent to the following sequential test in the original topologies:
  if $x_n\to 0$ and $Sx_n\to y$, then $y=0$. Finally, it is equivalent to continuity from
  $\sigma(E,E')$ to $\sigma(F,F')$, where the primes denote continuous linear duals.

Source: Frédéric Paulin, [*Topologie, analyse et calcul
différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf),
ENS, 2008–2009: Definition 3.15(3), pp. 113–114 (invariant complete metric). The closed-subspace
quotient result is posed as an exercise in E.45(i), p. 116, with solution pp. 119–120. Theorem
6.26, its proof and subsequent remark, Corollaries 6.27–6.28, Theorem 6.29 and its sequential
criterion, and Proposition 6.30, pp. 197–199, give the open mapping, proper-range meagreness, norm
and continuity results. For a bounded operator with nonclosed range see J. K. Hunter and B.
Nachtergaele, [*Applied Analysis*, ch.
5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=15), Examples 5.3 and 5.28, pp. 92 and
104: the Volterra integral on the continuous functions on the unit interval, with the supremum
norm. The zero-map surjectivity criterion is elementary, not a separate assertion by Paulin; it is
proved over any nontrivially normed field in
`MathlibExtTest/Analysis/LocallyConvex/FrechetOpenMapping.lean:45–54`. -/
public theorem open_mapping_frechet {𝕜 : Type} [RCLike 𝕜] :
    let Frechet (V : Type) [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] : Prop :=
      letI := Module.restrictScalars ℝ 𝕜 V
      IsTypeF V ∧ LocallyConvexSpace ℝ V ∧ ContinuousSMul 𝕜 V
    (∀ (E F : Type) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
        [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F], Frechet E → Frechet F →
      (∀ T : E →L[𝕜] F, let N := T.toLinearMap.ker
        (Surjective T → IsOpenMap T ∧ IsClosed (N : Set E) ∧ Frechet (E ⧸ N) ∧
          ∃ e : (E ⧸ N) ≃L[𝕜] F, ∀ x : E, e (Submodule.Quotient.mk x) = T x) ∧
        (¬ Surjective T → IsMeagre (range T))) ∧
      (Surjective (0 : E →L[𝕜] F) ↔ Subsingleton F) ∧
      (∀ e : E ≃ₗ[𝕜] F, Continuous e → Continuous e.symm) ∧
      (∀ S : E →ₗ[𝕜] F,
        (Continuous S ↔ IsClosed (S.graph : Set (E × F))) ∧
        (Continuous S ↔ ∀ (x : ℕ → E) (y : F), Tendsto x atTop (𝓝 0) →
          Tendsto (S ∘ x) atTop (𝓝 y) → y = 0) ∧
        (Continuous S ↔ Continuous (fun x : WeakSpace 𝕜 E ↦
          toWeakSpace 𝕜 F (S ((toWeakSpace 𝕜 E).symm x)))))) ∧
    (∀ (V : Type) [AddCommGroup V] [Module 𝕜 V] (p q : AddGroupNorm V),
      (∀ (a : 𝕜) x, p (a • x) = ‖a‖ * p x) → (∀ (a : 𝕜) x, q (a • x) = ‖a‖ * q x) →
      @CompleteSpace V p.toNormedAddCommGroup.toUniformSpace →
      @CompleteSpace V q.toNormedAddCommGroup.toUniformSpace →
      (∃ C ≥ (0 : ℝ), ∀ x, q x ≤ C * p x) → ∃ D ≥ (0 : ℝ), ∀ x, p x ≤ D * q x) ∧
    (∃ (E F : Type) (_ : AddCommGroup E) (_ : Module 𝕜 E) (_ : TopologicalSpace E)
        (_ : AddCommGroup F) (_ : Module 𝕜 F) (_ : TopologicalSpace F),
      Frechet E ∧ Frechet F ∧ ∃ T : E →L[𝕜] F, ¬ IsClosed (range T))
    := by
  dsimp only
  refine ⟨?_, reverse_bound, ?_⟩
  · intro E F _ _ _ _ _ _ hE hF
    let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
    let : Module ℝ F := Module.restrictScalars ℝ 𝕜 F
    let : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
    let : IsScalarTower ℝ 𝕜 F := IsScalarTower.restrictScalars ℝ 𝕜 F
    rcases hE with ⟨htE, hlE, hsE⟩
    rcases hF with ⟨htF, hlF, hsF⟩
    let : LocallyConvexSpace ℝ E := hlE
    let : LocallyConvexSpace ℝ F := hlF
    let : ContinuousSMul 𝕜 E := hsE
    let : ContinuousSMul 𝕜 F := hsF
    let : ContinuousSMul ℝ E := ⟨htE.choose_spec.2.2.2.2.2.2.2.2⟩
    let : ContinuousSMul ℝ F := ⟨htF.choose_spec.2.2.2.2.2.2.2.2⟩
    obtain ⟨mE, hmE, hgE, hcE, -⟩ := typeF_metric E htE
    obtain ⟨mF, hmF, hgF, hcF, -⟩ := typeF_metric F htF
    cases hmE
    cases hmF
    let : MetricSpace E := mE
    let : MetricSpace F := mF
    let : IsUniformAddGroup E := hgE
    let : IsUniformAddGroup F := hgF
    let : CompleteSpace E := hcE
    let : CompleteSpace F := hcF
    refine ⟨?_, ?_, FrechetOpenMapping.continuous_symm, fun S ↦
      ⟨FrechetOpenMapping.continuous_iff_isClosed_graph S,
        FrechetOpenMapping.continuous_iff_seq_graph_zero S,
        FrechetOpenMapping.continuous_iff_weak S⟩⟩
    · intro T
      refine ⟨?_, FrechetOpenMapping.isMeagre_range_of_not_surjective T⟩
      intro hT
      let e := FrechetOpenMapping.quotKerEquiv T hT
      have hN := T.isClosed_ker
      obtain ⟨hqS, -, -, hqL, -⟩ := FrechetOpenMapping.quotient_frechet T.ker hN
      let : ContinuousSMul 𝕜 (E ⧸ T.ker) := hqS
      let : LocallyConvexSpace ℝ (E ⧸ T.ker) := hqL
      let : ContinuousSMul ℝ (E ⧸ T.ker) := ⟨by
        have h := (continuous_smul : Continuous fun p : 𝕜 × (E ⧸ T.ker) ↦ p.1 • p.2)
        exact h.comp ((RCLike.continuous_ofReal : Continuous (algebraMap ℝ 𝕜)).prodMap
          continuous_id)⟩
      let er : (E ⧸ T.ker) ≃L[ℝ] F :=
        { e.toEquiv with
          map_add' := map_add e
          map_smul' := fun c x ↦ LinearMapClass.map_smul_of_tower e c x
          continuous_toFun := e.continuous
          continuous_invFun := e.symm.continuous }
      refine ⟨FrechetOpenMapping.isOpenMap_of_surjective T hT, hN,
        ⟨typeF_of_equiv (E ⧸ T.ker) F er htF, hqL, hqS⟩,
        e, fun x ↦ FrechetOpenMapping.quotKerEquiv_mk T hT x⟩
    · exact (Function.IsConst.of_forall_eq (f := (0 : E →L[𝕜] F)) 0
        (fun _ ↦ rfl)).surjective_iff
  · let E := ℕ →ᵇ 𝕜
    let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    have hF : IsTypeF E ∧ LocallyConvexSpace ℝ E ∧ ContinuousSMul 𝕜 E :=
      ⟨typeF_of_metric E (fun x y z ↦ by simp [dist_eq_norm]),
        inferInstance, inferInstance⟩
    exact ⟨E, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hF, hF, geometricOperator 𝕜, geometricOperator_not_closed 𝕜⟩

end MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted
