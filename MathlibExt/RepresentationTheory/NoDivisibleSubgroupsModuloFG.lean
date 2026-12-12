/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Tactic.Abel

/-!
# No divisible subgroups modulo finitely generated submodules

For a profinite group acting jointly continuously and linearly on a finitely generated
module over the p-adic integers with its adic topology, every continuous cohomology group modulo a
finitely generated submodule has no nontrivial divisible additive subgroup for the
coefficient prime. The proof sums a compatible sequence of divisions in the
continuous cochains and in a finite set of lifts of the submodule generators.

Sources:
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  electronic edition, version 2.3 (May 2020), Chapter II, §7, the setting before
  Proposition (2.7.8) and Proposition (2.7.8), p. 143.
* J. Bellaïche, *An introduction to the conjecture of Bloch and Kato*, Clay
  Mathematics Institute summer school (2009), §2.1.1, Lemma 2.2, p. 16.
-/

@[expose] public section

namespace MathlibExt.RepresentationTheory.NoDivisibleSubgroupsModuloFGWanted

open Filter
open scoped Topology BigOperators UniformConvergence

private def contracts (p : ℕ) (M : Type*) [AddCommGroup M] [TopologicalSpace M] : Prop :=
  ∀ U ∈ 𝓝 (0 : M), ∃ n : ℕ, ∀ x : M, (p ^ n) • x ∈ U

private theorem contracts_tendsto (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    (p : ℕ) (h : contracts p M) (a : ℕ → M) :
    Tendsto (fun n => (p ^ n) • a n) atTop (𝓝 0) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨n, hn⟩ := h U hU
  filter_upwards [eventually_ge_atTop n] with i hi
  change (p ^ i) • a i ∈ U
  rw [← Nat.add_sub_of_le hi, pow_add, ← smul_smul]
  exact hn _

private theorem contracts_summable (M : Type*) [AddCommGroup M] [UniformSpace M]
    [IsUniformAddGroup M] [CompleteSpace M] (p : ℕ) (h : contracts p M) (a : ℕ → M) :
    Summable (fun n => (p ^ n) • a n) := by
  classical
  rw [summable_iff_cauchySeq_finset]
  apply cauchySeq_finset_iff_sum_vanishing.mpr
  intro U hU
  obtain ⟨n, hn⟩ := h U hU
  refine ⟨Finset.range n, fun t ht => ?_⟩
  have heq : (∑ i ∈ t, (p ^ i) • a i) =
      (p ^ n) • (∑ i ∈ t, (p ^ (i - n)) • a i) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hni : n ≤ i := Nat.le_of_not_gt fun hlt =>
      Finset.disjoint_left.mp ht hi (Finset.mem_range.mpr hlt)
    rw [smul_smul, ← pow_add, Nat.add_sub_of_le hni]
  rw [heq]
  exact hn _

private theorem contracts_maps (X M : Type*) [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M]
    (p : ℕ) (h : contracts p M) : contracts p C(X, M) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ :=
    (nhds_basis_uniformity' ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact
      (x := (0 : C(X, M)))).mem_iff.mp hU
  have hV0 : {x : M | (0, x) ∈ V} ∈ 𝓝 (0 : M) :=
    by rw [nhds_eq_comap_uniformity]; exact preimage_mem_comap hV
  obtain ⟨n, hn⟩ := h _ hV0
  refine ⟨n, fun f => hVU ?_⟩
  intro x
  exact hn (f x)

private theorem contracts_inducing (M N : Type*) [AddCommGroup M] [AddCommGroup N]
    [TopologicalSpace M] [TopologicalSpace N] (p : ℕ) (F : M →+ N)
    (hF : Topology.IsInducing F) (h : contracts p N) : contracts p M := by
  intro U hU
  rw [hF.nhds_eq_comap, map_zero, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨n, hn⟩ := h V hV
  refine ⟨n, fun x => hVU ?_⟩
  change F ((p ^ n) • x) ∈ V
  rw [map_nsmul]
  exact hn _

private theorem coeff_contracts (p : ℕ) [Fact p.Prime]
    (G : Type*) [Group G] (T : TopRep (PadicInt p) G)
    (hTopology : (inferInstance : TopologicalSpace T) =
      (Ideal.span ({(p : PadicInt p)} : Set (PadicInt p))).adicModuleTopology T) :
    contracts p T := by
  intro U hU
  change U ∈ @nhds T (inferInstance : TopologicalSpace T) 0 at hU
  rw [hTopology] at hU
  let B : AddGroupFilterBasis T :=
    @ModuleFilterBasis.toAddGroupFilterBasis (PadicInt p) T _
      (Ideal.span {(p : PadicInt p)}).adicTopology _ _
      ((Ideal.span {(p : PadicInt p)}).ringFilterBasis.moduleFilterBasis
        ((Ideal.span {(p : PadicInt p)}).adic_module_basis T))
  obtain ⟨V, ⟨n, rfl⟩, hV⟩ := B.nhds_zero_hasBasis.mem_iff.mp hU
  refine ⟨n, fun x => hV ?_⟩
  change (p ^ n) • x ∈ (Ideal.span {(p : PadicInt p)}) ^ n • (⊤ : Submodule (PadicInt p) T)
  rw [← Nat.cast_smul_eq_nsmul (PadicInt p), Nat.cast_pow]
  exact Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) Submodule.mem_top

private theorem coeff_t2 (p : ℕ) [Fact p.Prime]
    (G : Type*) [Group G] (T : TopRep (PadicInt p) G) [Module.Finite (PadicInt p) T]
    (hTopology : (inferInstance : TopologicalSpace T) =
      (Ideal.span ({(p : PadicInt p)} : Set (PadicInt p))).adicModuleTopology T) :
    T2Space T := by
  have : IsHausdorff (Ideal.span {(p : PadicInt p)}) T :=
    by rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
  let B : AddGroupFilterBasis T :=
    @ModuleFilterBasis.toAddGroupFilterBasis (PadicInt p) T _
      (Ideal.span {(p : PadicInt p)}).adicTopology _ _
      ((Ideal.span {(p : PadicInt p)}).ringFilterBasis.moduleFilterBasis
        ((Ideal.span {(p : PadicInt p)}).adic_module_basis T))
  apply (B.t2Space_iff_sInter_subset hTopology.symm).mpr
  intro x hx
  change x = 0
  apply IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {(p : PadicInt p)}) T)
  intro n
  apply SModEq.zero.mpr
  exact hx _ ⟨n, rfl⟩

private def completeContracting (p : ℕ) (M : Type*) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] : Prop :=
  contracts p M ∧ T2Space M ∧
    @CompleteSpace M (IsTopologicalAddGroup.rightUniformSpace M)

private theorem completeContracting_maps (X M : Type*) [TopologicalSpace X]
    [CompactSpace X] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (p : ℕ) (h : completeContracting p M) : completeContracting p C(X, M) := by
  let : UniformSpace M := IsTopologicalAddGroup.rightUniformSpace M
  have : IsUniformAddGroup M := isUniformAddGroup_of_addCommGroup
  have : T2Space M := h.2.1
  have : CompleteSpace M := h.2.2
  let f : C(X, M) →+ (X →ᵤ M) :=
    { toFun := fun g => UniformFun.ofFun g
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have : IsUniformAddGroup C(X, M) :=
    ContinuousMap.isUniformEmbedding_uniformFunOfFun.isUniformInducing.isUniformAddGroup f
  refine ⟨contracts_maps X M p h.1, inferInstance, ?_⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

private theorem completeContracting_submodule (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (p : ℕ) (h : completeContracting p M) (P : Submodule R M) (hP : IsClosed (P : Set M)) :
    completeContracting p P := by
  let : UniformSpace M := IsTopologicalAddGroup.rightUniformSpace M
  have : IsUniformAddGroup M := isUniformAddGroup_of_addCommGroup
  have : T2Space M := h.2.1
  have : CompleteSpace M := h.2.2
  have : IsUniformAddGroup P := .comap P.subtype.toAddMonoidHom
  refine ⟨contracts_inducing P M p P.subtype.toAddMonoidHom .subtypeVal h.1,
    inferInstance, ?_⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  exact hP.isComplete.completeSpace_coe

private theorem coeff_completeContracting (p : ℕ) [Fact p.Prime]
    (G : Type*) [Group G] (T : TopRep (PadicInt p) G) [Module.Finite (PadicInt p) T]
    (hTopology : (inferInstance : TopologicalSpace T) =
      (Ideal.span ({(p : PadicInt p)} : Set (PadicInt p))).adicModuleTopology T) :
    completeContracting p T := by
  let : UniformSpace T := IsTopologicalAddGroup.rightUniformSpace T
  have : IsUniformAddGroup T := isUniformAddGroup_of_addCommGroup
  have : T2Space T := coeff_t2 p G T hTopology
  have : CompactSpace T := Module.Finite.compactSpace (PadicInt p) T
  exact ⟨coeff_contracts p G T hTopology, inferInstance, inferInstance⟩

private theorem resolution_completeContracting (p : ℕ) [Fact p.Prime]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (T : TopRep (PadicInt p) G) [Module.Finite (PadicInt p) T]
    (hTopology : (inferInstance : TopologicalSpace T) =
      (Ideal.span ({(p : PadicInt p)} : Set (PadicInt p))).adicModuleTopology T)
    (n : ℕ) : completeContracting p (T.resolutionX n) := by
  induction n with
  | zero => exact coeff_completeContracting p G T hTopology
  | succ n ih => exact completeContracting_maps G (T.resolutionX n) p ih

private theorem cochains_completeContracting (p : ℕ) [Fact p.Prime]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (T : TopRep (PadicInt p) G) [Module.Finite (PadicInt p) T]
    (hTopology : (inferInstance : TopologicalSpace T) =
      (Ideal.span ({(p : PadicInt p)} : Set (PadicInt p))).adicModuleTopology T)
    (n : ℕ) : completeContracting p ((T.homogeneousCochains).X n) := by
  have h := resolution_completeContracting p G T hTopology (n + 1)
  have : T2Space (T.resolutionX (n + 1)) := h.2.1
  apply completeContracting_submodule (PadicInt p) (T.resolutionX (n + 1)) p h
  change IsClosed {x : T.resolutionX (n + 1) | ∀ g, (T.resolutionX (n + 1)).ρ g x = x}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_eq ((T.resolutionX (n + 1)).ρ g).continuous continuous_id

private theorem scalar_contracts (p : ℕ) [Fact p.Prime] : contracts p (PadicInt p) := by
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨n, fun x => hεU ?_⟩
  change dist ((p ^ n) • x) 0 < ε
  rw [dist_zero_right, nsmul_eq_mul, Nat.cast_pow, norm_mul, PadicInt.norm_p_pow]
  exact (mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _)
    (PadicInt.norm_le_one x)).trans_lt hn

private theorem no_divisible_cokernel (R M N Q : Type*) [CommRing R] [TopologicalSpace R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T2Space N]
    (p : ℕ) (hM : ∀ a : ℕ → M, Summable (fun i => (p ^ i) • a i))
    (hN : ∀ a : ℕ → N, Tendsto (fun i => (p ^ i) • a i) atTop (𝓝 0))
    [AddCommGroup Q] [Module R Q]
    (F : M →L[R] N) (q : N →ₗ[R] Q) (hq : Function.Surjective q)
    (hker : ∀ z, q z = 0 ↔ z ∈ F.range) (D : AddSubgroup Q)
    (hD : Function.Surjective (fun x : D => p • x)) : D = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  choose div hdiv using hD
  let d : ℕ → D := fun n => (div^[n]) ⟨x, hx⟩
  have hd (n : ℕ) : p • d (n + 1) = d n := by
    simpa only [d, Function.iterate_succ_apply'] using hdiv (d n)
  choose z hz using fun n => hq (d n).val
  have hstep (n : ℕ) : z n - p • z (n + 1) ∈ F.range := by
    apply (hker _).mp
    rw [map_sub, map_nsmul, hz, hz]
    exact sub_eq_zero.mpr (congrArg Subtype.val (hd n)).symm
  choose a ha using hstep
  change ∀ n, F (a n) = z n - p • z (n + 1) at ha
  let s : ℕ → M := fun n => ∑ i ∈ Finset.range n, (p ^ i) • a i
  have htel (n : ℕ) : F (s n) = z 0 - (p ^ n) • z n := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      simp only [s, Finset.sum_range_succ, map_add, map_nsmul] at ih ⊢
      rw [ih, ha, nsmul_sub, pow_succ, mul_nsmul, smul_comm (p ^ n) p]
      abel
  obtain ⟨b, hb⟩ := hM a
  have hlimit : Tendsto (fun n => F (s n)) atTop (𝓝 (z 0)) := by
    simp_rw [htel]
    simpa only [sub_zero] using (tendsto_const_nhds (x := z 0)).sub (hN z)
  have hFb : F b = z 0 := tendsto_nhds_unique
    (F.continuous.tendsto b |>.comp hb.tendsto_sum_nat) hlimit
  have hz0 : q (z 0) = 0 := by
    rw [← hFb]
    exact (hker _).mpr ⟨b, rfl⟩
  exact (hz 0).symm.trans hz0

private theorem no_divisible_fg_cokernel (R M N H : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul R M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousSMul R N] [T2Space N] [AddCommGroup H] [Module R H]
    (p : ℕ) (hR : ∀ a : ℕ → R, Summable (fun i => (p ^ i) • a i))
    (hM : ∀ a : ℕ → M, Summable (fun i => (p ^ i) • a i))
    (hN : ∀ a : ℕ → N, Tendsto (fun i => (p ^ i) • a i) atTop (𝓝 0))
    (b : M →L[R] N) (q : N →ₗ[R] H) (hq : Function.Surjective q)
    (hker : ∀ z, q z = 0 ↔ z ∈ b.range) (Y : Submodule R H) (hY : Y.FG)
    (D : AddSubgroup (H ⧸ Y)) (hD : Function.Surjective (fun x : D => p • x)) : D = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := hY
  choose z hz using fun y : s => hq y.val
  let L : (s → R) →L[R] N :=
    ⟨Fintype.linearCombination R z, by
      change Continuous (fun r : s → R => ∑ j, r j • z j)
      exact continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const⟩
  have hL : q.comp L.toLinearMap = Fintype.linearCombination R (fun y : s => y.val) := by
    ext r
    simp [L, Fintype.linearCombination_apply, hz]
  have hrange : (q.comp L.toLinearMap).range = Y := by
    rw [hL, Fintype.range_linearCombination]
    convert hs using 2
    ext x
    simp
  let F : (M × (s → R)) →L[R] N := b.coprod L
  let q' : N →ₗ[R] (H ⧸ Y) := Y.mkQ.comp q
  have hq' : Function.Surjective q' := Y.mkQ_surjective.comp hq
  have hker' (v : N) : q' v = 0 ↔ v ∈ F.range := by
    change (Submodule.Quotient.mk (q v) : H ⧸ Y) = 0 ↔ v ∈ F.range
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hv
      rw [← hrange] at hv
      obtain ⟨r, hr⟩ := hv
      have hw : q (v - L r) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hr.symm
      obtain ⟨m, hm⟩ := (hker _).mp hw
      refine ⟨(m, r), ?_⟩
      change b m = v - L r at hm
      change b m + L r = v
      rw [hm, sub_add_cancel]
    · rintro ⟨⟨m, r⟩, rfl⟩
      change q (b m + L r) ∈ Y
      have hb : q (b m) = 0 := (hker _).mpr ⟨m, rfl⟩
      rw [map_add, hb, zero_add]
      rw [← hrange]
      exact ⟨r, rfl⟩
  have hsource (a : ℕ → M × (s → R)) : Summable (fun i => (p ^ i) • a i) := by
    obtain ⟨m, hm⟩ := hM (fun i => (a i).1)
    choose r hr using fun j => hR (fun i => (a i).2 j)
    exact ⟨(m, r), hm.prodMk (Pi.hasSum.mpr hr)⟩
  exact no_divisible_cokernel R (M × (s → R)) N (H ⧸ Y) p hsource hN F q' hq' hker' D hD

open CategoryTheory Limits

/-- For a profinite group `G` and a prime `ℓ`, let `T` be a finitely generated
`ℤ_[ℓ]`-module with its natural `ℓ`-adic topology and a continuous `ℤ_[ℓ]`-linear
`G`-action. For every `n : ℕ` and every finitely generated `ℤ_[ℓ]`-submodule `Y`
of `Hⁿ_cts(G, T)`, the quotient by `Y` contains no nontrivial `ℓ`-divisible
additive subgroup.

The natural topology is the module topology for the ideal generated by `ℓ`.
Joint continuity of the action is explicit, since `TopRep` only requires
continuity in the module variable for each fixed group element. Divisibility
means that multiplication by `ℓ` is surjective within the additive subgroup.

Sources: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition, version 2.3 (May 2020), Chapter II, §7, the setting
before Proposition (2.7.8) and Proposition (2.7.8), p. 143;
J. Bellaïche, *An introduction to the conjecture of Bloch and Kato*, Clay
Mathematics Institute summer school (2009), §2.1.1, Lemma 2.2, p. 16. -/
public theorem no_divisible_subgroups_modulo_fg
    (G : ProfiniteGrp) (ℓ : ℕ) [Fact ℓ.Prime]
    (T : TopRep (PadicInt ℓ) G) [Module.Finite (PadicInt ℓ) T]
    (hTopology : (inferInstance : TopologicalSpace T) =
      (Ideal.span ({(ℓ : PadicInt ℓ)} : Set (PadicInt ℓ))).adicModuleTopology T)
    (hAction : Continuous (fun p : G × T => T.ρ p.1 p.2))
    (n : ℕ) (Y : Submodule (PadicInt ℓ) (continuousCohomology n T))
    (hY : Y.FG) (D : AddSubgroup ((continuousCohomology n T) ⧸ Y))
    (hDivisible : Function.Surjective (fun x : D => ℓ • x)) :
    D = ⊥
    := by
  have := hAction
  let K := T.homogeneousCochains
  let S := K.sc n
  let b := S.toCycles
  have hsource := cochains_completeContracting ℓ G T hTopology ((ComplexShape.up ℕ).prev n)
  have hmiddle := cochains_completeContracting ℓ G T hTopology n
  have : T2Space S.X₂ := hmiddle.2.1
  have : T2Space S.X₃ :=
    (cochains_completeContracting ℓ G T hTopology ((ComplexShape.up ℕ).next n)).2.1
  have hker := completeContracting_submodule (PadicInt ℓ) S.X₂ ℓ hmiddle S.g.hom.ker
    S.g.hom.isClosed_ker
  have : T2Space (TopModuleCat.ker S.g) := hker.2.1
  let eZ : S.cycles ≅ TopModuleCat.ker S.g :=
    S.cyclesIsKernel.conePointUniqueUpToIso (TopModuleCat.isLimitKer S.g)
  have : T2Space S.cycles := eZ.toContinuousLinearEquiv.symm.toHomeomorph.t2Space
  have hZ : contracts ℓ S.cycles := contracts_inducing S.cycles (TopModuleCat.ker S.g) ℓ
    eZ.toContinuousLinearEquiv.toAddMonoidHom
    eZ.toContinuousLinearEquiv.toHomeomorph.isInducing hker.1
  let eH : S.homology ≅ TopModuleCat.coker b :=
    S.homologyIsCokernel.coconePointUniqueUpToIso (TopModuleCat.isColimitCoker b)
  let q : S.cycles →ₗ[PadicInt ℓ] S.homology :=
    eH.toContinuousLinearEquiv.symm.toLinearMap.comp b.hom.range.mkQ
  have hq : Function.Surjective q :=
    eH.toContinuousLinearEquiv.symm.surjective.comp b.hom.range.mkQ_surjective
  have hqker (z : S.cycles) : q z = 0 ↔ z ∈ b.hom.range := by
    change eH.toContinuousLinearEquiv.symm (b.hom.range.mkQ z) = 0 ↔ z ∈ b.hom.range
    rw [map_eq_zero_iff]
    · exact Submodule.Quotient.mk_eq_zero b.hom.range
    · exact eH.toContinuousLinearEquiv.symm.injective
  have hM (a : ℕ → S.X₁) : Summable (fun i => (ℓ ^ i) • a i) := by
    let : UniformSpace S.X₁ := IsTopologicalAddGroup.rightUniformSpace S.X₁
    have : IsUniformAddGroup S.X₁ := isUniformAddGroup_of_addCommGroup
    have : CompleteSpace S.X₁ := hsource.2.2
    exact contracts_summable S.X₁ ℓ hsource.1 a
  exact no_divisible_fg_cokernel (PadicInt ℓ) S.X₁ S.cycles S.homology ℓ
    (contracts_summable (PadicInt ℓ) ℓ (scalar_contracts ℓ)) hM
    (contracts_tendsto S.cycles ℓ hZ) b.hom q hq hqker Y hY D hDivisible

end MathlibExt.RepresentationTheory.NoDivisibleSubgroupsModuloFGWanted
