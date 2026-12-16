/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Basic
public import MathlibExt.GroupTheory.LeftInvariantMean

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Order.Filter.Pi
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.WithTopology

/-!
# Day's fixed-point theorem for amenable groups

A discrete group admits a left-invariant mean if and only if every continuous affine action
of the group on a nonempty compact convex subset of a locally convex Hausdorff real
topological vector space has a global fixed point.

## Main results

* `MathlibExt.GroupTheory.DayFixedPointWanted.day_fixedPoint`: the iff statement above.

## References

* Mahlon M. Day, *Fixed-point theorems for compact convex sets*, Illinois J. Math. 5
  (1961), 585–590, DOI 10.1215/ijm/1255631582, Theorem 1.
* Alan L. T. Paterson, *Amenability*, Mathematical Surveys and Monographs, vol. 29,
  American Mathematical Society (1988), DOI 10.1090/surv/029, Chapter 2, Theorem 2.24.
-/

@[expose] public section

universe u

open BoundedContinuousFunction MetaMathlibExt WithTopology

namespace MathlibExt.GroupTheory.DayFixedPointWanted

private theorem mean_le_of_forall_le {G : Type u} [Group G] (M : LeftInvariantMean G)
    {f : WithDiscreteTopology G →ᵇ ℝ} {C : ℝ} (h : ∀ x, f x ≤ C) :
    M.toPositiveLinearMap f ≤ C := by
  have h0 : (0 : WithDiscreteTopology G →ᵇ ℝ) ≤ C • 1 - f := fun x => by
    have hx := sub_nonneg.mpr (h x)
    simpa using hx
  have hnn := PositiveLinearMap.map_nonneg M.toPositiveLinearMap h0
  rw [map_sub, map_smul, M.map_one, smul_eq_mul, mul_one] at hnn
  exact sub_nonneg.mp hnn

private def orbitFun {G : Type u} [Group G] {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) [MulAction G K] (x₀ : K)
    (A : K → ℝ) (B : ℝ) (hB : ∀ x, |A x| ≤ B) : WithDiscreteTopology G →ᵇ ℝ :=
  mkOfDiscrete (fun g => A (ofTopology g • x₀)) (2 * B) (fun g₁ g₂ => by
    rw [Real.dist_eq]
    calc |A (ofTopology g₁ • x₀) - A (ofTopology g₂ • x₀)|
        ≤ |A (ofTopology g₁ • x₀)| + |A (ofTopology g₂ • x₀)| := abs_sub _ _
      _ ≤ B + B := add_le_add (hB _) (hB _)
      _ = 2 * B := by ring)

@[simp] private theorem orbitFun_apply {G : Type u} [Group G] {E : Type u} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] (K : Set E) [MulAction G K] (x₀ : K)
    (A : K → ℝ) (B : ℝ) (hB : ∀ x, |A x| ≤ B)
    (g : WithDiscreteTopology G) : orbitFun K x₀ A B hB g = A (ofTopology g • x₀) := rfl

private def IsAffineOn (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) (A : K → ℝ) : Prop :=
  ∀ (x y : K) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∀ (hmem : t • x.val + (1 - t) • y.val ∈ K),
    A ⟨t • x.val + (1 - t) • y.val, hmem⟩ = t • A x + (1 - t) • A y

private def Aff (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) : Type u :=
  {A : K → ℝ // Continuous A ∧ IsAffineOn E K A}

private abbrev singleOne {J : Type u} [DecidableEq J] (j : J) : J → ℝ :=
  Pi.single (M := fun _ : J => ℝ) j 1

@[simp] private theorem singleOne_apply {J : Type u} [DecidableEq J] (j i : J) :
    singleOne j i = if i = j then (1 : ℝ) else 0 :=
  Pi.single_apply j 1 i

private theorem pi_eq_sum_single {J : Type u} [Fintype J] [DecidableEq J] (w : J → ℝ) :
    w = ∑ j, w j • singleOne j :=
  pi_eq_sum_univ' w

private theorem forward {G : Type u} [Group G] (M : LeftInvariantMean G)
    (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (K : Set E) (hK_nonempty : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K) [MulAction G K]
    (hact_cont : ∀ g : G, Continuous (fun x : K ↦ ((g • x).val : E)))
    (hact_affine : ∀ (g : G) (x y : K) (t : ℝ) (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1)
      (hmem : t • x.val + (1 - t) • y.val ∈ K),
      (g • ⟨t • x.val + (1 - t) • y.val, hmem⟩ : K).val =
        t • (g • x : K).val + (1 - t) • (g • y : K).val) :
    ∃ x : K, ∀ g : G, g • x = x := by
  obtain ⟨x₀v, hx₀v⟩ := hK_nonempty
  have hne : Nonempty K := ⟨⟨x₀v, hx₀v⟩⟩
  have hcs : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  have hneg : ContinuousNeg E := ContinuousNeg.mk (by
    have hsm : Continuous (fun x : E => (-1 : ℝ) • x) :=
      continuous_smul.comp (continuous_const.prodMk continuous_id)
    simpa only [neg_smul, one_smul] using hsm)
  have htop : IsTopologicalAddGroup E := IsTopologicalAddGroup.mk
  have hbdd : ∀ A : Aff E K, ∃ B, ∀ x, |A.1 x| ≤ B := fun A => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn A.2.1.continuousOn
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x (Set.mem_univ x)⟩
  choose Bd hBd using hbdd
  set F : Aff E K → ℝ :=
    fun A => M.toPositiveLinearMap (orbitFun K ⟨x₀v, hx₀v⟩ A.1 (Bd A) (hBd A)) with hF
  have hF_apply : ∀ A : Aff E K,
      F A = M.toPositiveLinearMap (orbitFun K ⟨x₀v, hx₀v⟩ A.1 (Bd A) (hBd A)) :=
    fun A => rfl
  set ι : K → (Aff E K → ℝ) := fun x A => A.1 x with hι
  have hι_cont : Continuous ι := continuous_pi_iff.mpr fun A => A.2.1
  have hS_cpt : IsCompact (Set.range ι) := isCompact_range hι_cont
  have hS_closed : IsClosed (Set.range ι) := hS_cpt.isClosed
  have hfinite : ∀ J : Finset (Aff E K), ∃ x : K, ∀ A ∈ J, A.1 x = F A := by
    classical
    intro J
    set Φ : K → (↥J → ℝ) := fun x j => (j : Aff E K).1 x with hΦ
    have hΦ_cont : Continuous Φ := continuous_pi_iff.mpr fun j => (j : Aff E K).2.1
    have hL_cpt : IsCompact (Set.range Φ) := isCompact_range hΦ_cont
    have hL_closed : IsClosed (Set.range Φ) := hL_cpt.isClosed
    have hL_cvx : Convex ℝ (Set.range Φ) := by
      intro p hp q hq a b ha hb hab
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      have hmem : a • x.val + b • y.val ∈ K := hK_convex x.2 y.2 ha hb hab
      have hb' : b = 1 - a := by linarith
      have hmem' : a • x.val + (1 - a) • y.val ∈ K := by
        rw [← hb']
        exact hmem
      have ha1 : a ≤ 1 := by linarith
      refine ⟨⟨a • x.val + (1 - a) • y.val, hmem'⟩, ?_⟩
      funext j
      simp only [hΦ, Pi.add_apply, Pi.smul_apply]
      rw [hb']
      exact (j : Aff E K).2.2 x y a ha ha1 _
    set v : ↥J → ℝ := fun j => F (j : Aff E K) with hv
    have hv_mem : v ∈ Set.range Φ := by
      by_contra hvn
      obtain ⟨f, ub, hfL, huv⟩ :=
        geometric_hahn_banach_closed_point hL_cvx hL_closed hvn
      set c : ↥J → ℝ := fun j => f (singleOne j) with hc
      set W : K → ℝ := fun x => ∑ j, c j * (j : Aff E K).1 x with hW
      have hW_le : ∀ x, |W x| ≤ ∑ j, |c j| * Bd (j : Aff E K) := by
        intro x
        calc |W x| = |∑ j, c j * (j : Aff E K).1 x| := rfl
          _ ≤ ∑ j, |c j * (j : Aff E K).1 x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, |c j| * Bd (j : Aff E K) := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hBd _ x) (abs_nonneg _)
      have hfv : f v = M.toPositiveLinearMap (orbitFun K ⟨x₀v, hx₀v⟩ W _ hW_le) := by
        have hW_orb : orbitFun (G := G) K ⟨x₀v, hx₀v⟩ W _ hW_le
            = ∑ j, c j • orbitFun (G := G) K ⟨x₀v, hx₀v⟩ (j : Aff E K).1 (Bd _) (hBd _) := by
          ext g
          simp only [hW, sum_apply, smul_apply, smul_eq_mul, orbitFun_apply]
        have hM_sum : M.toPositiveLinearMap (orbitFun K ⟨x₀v, hx₀v⟩ W _ hW_le)
            = ∑ j, c j * F (j : Aff E K) := by
          rw [hW_orb, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, hF_apply]
        have hfv_sum : f v = ∑ j, v j * c j := by
          conv_lhs => rw [pi_eq_sum_single v, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul]
        rw [hfv_sum, hM_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e : v j = F (j : Aff E K) := rfl
        rw [e, mul_comm]
      have hfW : ∀ x : K, f (Φ x) = W x := by
        intro x
        have hdecomp : Φ x = ∑ j, (Φ x) j • singleOne j := pi_eq_sum_single (Φ x)
        rw [hdecomp, map_sum]
        simp only [hW, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e1 : (Φ x) j = (j : Aff E K).1 x := rfl
        have e2 : f (singleOne j) = c j := rfl
        rw [e1, e2, mul_comm]
      have hWu : ∀ x : K, W x < ub := fun x => by
        rw [← hfW x]
        exact hfL _ ⟨x, rfl⟩
      have hMle : M.toPositiveLinearMap (orbitFun K ⟨x₀v, hx₀v⟩ W _ hW_le) ≤ ub := by
        apply mean_le_of_forall_le
        intro g
        rw [orbitFun_apply]
        exact le_of_lt (hWu _)
      rw [hfv] at huv
      exact not_lt_of_ge hMle huv
    obtain ⟨x, hx⟩ := hv_mem
    refine ⟨x, fun A hA => ?_⟩
    exact congrFun hx ⟨A, hA⟩
  have hF_mem : F ∈ Set.range ι := by
    rw [← hS_closed.closure_eq, mem_closure_iff_nhds]
    intro t ht
    rw [nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hIfin, w, hw, hsub⟩ := ht
    obtain ⟨x, hx⟩ := hfinite hIfin.toFinset
    refine ⟨ι x, hsub ?_, ⟨x, rfl⟩⟩
    rw [Set.mem_pi]
    intro A hAI
    have hAx : A.1 x = F A := hx A (hIfin.mem_toFinset.mpr hAI)
    have e : (ι x) A = F A := hAx
    rw [e]
    exact mem_of_mem_nhds (hw A)
  obtain ⟨xbar, hxbar⟩ := hF_mem
  refine ⟨xbar, fun h => ?_⟩
  rw [Subtype.ext_iff, SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro φ
  have hAφ_aff : IsAffineOn E K (fun y : K => φ y.val) := by
    intro x y t ht0 ht1 hmem
    change φ (t • x.val + (1 - t) • y.val) = t • φ x.val + (1 - t) • φ y.val
    rw [map_add, map_smul, map_smul]
  have hA'φ_cont : Continuous (fun y : K => φ (h • y).val) :=
    φ.continuous.comp (hact_cont h)
  have hA'φ_aff : IsAffineOn E K (fun y : K => φ (h • y).val) := by
    intro x y t ht0 ht1 hmem
    change φ (h • ⟨t • x.val + (1 - t) • y.val, hmem⟩ : K).val
      = t • φ (h • x).val + (1 - t) • φ (h • y).val
    rw [hact_affine h x y t ht0 ht1 hmem, map_add, map_smul, map_smul]
  set Aφ : Aff E K :=
    ⟨fun y => φ y.val, φ.continuous.comp continuous_subtype_val, hAφ_aff⟩ with hAφ
  set A'φ : Aff E K := ⟨fun y => φ (h • y).val, hA'φ_cont, hA'φ_aff⟩ with hA'φ
  have e1 : Aφ.1 xbar = F Aφ := congrFun hxbar Aφ
  have e2 : A'φ.1 xbar = F A'φ := congrFun hxbar A'φ
  have hinv : F A'φ = F Aφ := by
    simp only [hF]
    have hcomp : orbitFun (G := G) K ⟨x₀v, hx₀v⟩ A'φ.1 (Bd A'φ) (hBd A'φ)
        = (orbitFun (G := G) K ⟨x₀v, hx₀v⟩ Aφ.1 (Bd Aφ) (hBd Aφ)).compContinuous
          ⟨fun x => toTopology _ ((h⁻¹)⁻¹ * ofTopology x), continuous_of_discreteTopology⟩ := by
      ext g
      have eA' : ∀ y : K, A'φ.1 y = φ (h • y).val := fun y => rfl
      have eA : ∀ y : K, Aφ.1 y = φ y.val := fun y => rfl
      simp only [orbitFun_apply, compContinuous_apply, ContinuousMap.coe_mk,
        inv_inv, eA', eA, mul_smul]
    rw [hcomp]
    exact M.invariant h⁻¹ _
  calc φ (h • xbar).val = A'φ.1 xbar := rfl
    _ = F A'φ := e2
    _ = F Aφ := hinv
    _ = Aφ.1 xbar := e1.symm
    _ = φ xbar.val := rfl

private def leftTrans (G : Type u) [Group G] (g : G) :
    C(WithDiscreteTopology G, WithDiscreteTopology G) :=
  ⟨fun x ↦ toTopology _ (g * ofTopology x), continuous_of_discreteTopology⟩

private abbrev BFun (G : Type u) := (WithDiscreteTopology G →ᵇ ℝ) → ℝ

private def meanSet (G : Type u) [Group G] : Set (BFun G) :=
  {m | (∀ f g, m (f + g) = m f + m g) ∧ (∀ c f, m (c • f) = c * m f) ∧
    (∀ f, (∀ x, 0 ≤ f x) → 0 ≤ m f) ∧ m 1 = 1}

private theorem abs_mean_of_mem {G : Type u} [Group G] {m : (WithDiscreteTopology G →ᵇ ℝ) → ℝ}
    (hadd : ∀ f g, m (f + g) = m f + m g) (hsmul : ∀ c f, m (c • f) = c * m f)
    (hpos : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ m f) (hnorm : m 1 = 1)
    (f : WithDiscreteTopology G →ᵇ ℝ) : |m f| ≤ ‖f‖ := by
  have hfx : ∀ x, |f x| ≤ ‖f‖ := fun x => by simpa using norm_coe_le_norm f x
  have h0 : m 0 = 0 := by
    have h00 := hadd 0 0
    rw [add_zero] at h00
    linarith
  have hneg : ∀ h, m (-h) = -m h := by
    intro h
    have hh := hadd h (-h)
    rw [add_neg_cancel, h0] at hh
    linarith
  have hsub : ∀ h₁ h₂, m (h₁ - h₂) = m h₁ - m h₂ := fun h₁ h₂ => by
    rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]
  have hmono : ∀ h₁ h₂, (∀ x, h₁ x ≤ h₂ x) → m h₁ ≤ m h₂ := by
    intro h₁ h₂ hle
    have hnn : 0 ≤ m (h₂ - h₁) := hpos _ (fun x => by
      have hx := sub_nonneg.mpr (hle x)
      simpa using hx)
    rw [hsub] at hnn
    linarith
  have hup : m f ≤ ‖f‖ := by
    have h := hmono f (‖f‖ • 1) (fun x => by
      have h2 := (abs_le.mp (hfx x)).2
      simpa using h2)
    rw [hsmul, hnorm, mul_one] at h
    exact h
  have hdn : -‖f‖ ≤ m f := by
    have h := hmono ((-‖f‖) • 1) f (fun x => by
      have h1 := (abs_le.mp (hfx x)).1
      simpa using h1)
    rw [hsmul, hnorm, mul_one] at h
    exact h
  exact abs_le.mpr ⟨hdn, hup⟩

private theorem meanSet_closed (G : Type u) [Group G] : IsClosed (meanSet G) := by
  have hadd : ∀ f g : (WithDiscreteTopology G →ᵇ ℝ),
      IsClosed {m : BFun G | m (f + g) = m f + m g} := fun f g => by
    have h1 : Continuous (fun m : BFun G => m (f + g)) := continuous_apply _
    have h2 : Continuous (fun m : BFun G => m f + m g) :=
      (continuous_apply f).add (continuous_apply g)
    exact isClosed_eq h1 h2
  have hsmul : ∀ c : ℝ, ∀ f : (WithDiscreteTopology G →ᵇ ℝ),
      IsClosed {m : BFun G | m (c • f) = c * m f} := fun c f =>
    isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  have hpos : ∀ f : (WithDiscreteTopology G →ᵇ ℝ),
      IsClosed {m : BFun G | (∀ x, 0 ≤ f x) → 0 ≤ m f} := fun f => by
    by_cases hf : ∀ x, 0 ≤ f x
    · have heq : {m : (WithDiscreteTopology G →ᵇ ℝ) → ℝ | (∀ x, 0 ≤ f x) → 0 ≤ m f}
          = {m | 0 ≤ m f} := by
        ext m
        simp [hf]
      rw [heq]
      exact isClosed_le continuous_const (continuous_apply _)
    · have heq : {m : (WithDiscreteTopology G →ᵇ ℝ) → ℝ | (∀ x, 0 ≤ f x) → 0 ≤ m f}
          = Set.univ := by
        ext m
        simp [hf]
      rw [heq]
      exact isClosed_univ
  have hnorm : IsClosed {m : (WithDiscreteTopology G →ᵇ ℝ) → ℝ | m 1 = 1} :=
    isClosed_eq (continuous_apply _) continuous_const
  have heq : meanSet G = (⋂ f, ⋂ g, {m : BFun G | m (f + g) = m f + m g}) ∩
      ((⋂ c, ⋂ f, {m : BFun G | m (c • f) = c * m f}) ∩
      ((⋂ f, {m : BFun G | (∀ x, 0 ≤ f x) → 0 ≤ m f}) ∩
        {m : BFun G | m 1 = 1})) := by
    ext m
    constructor
    · intro hm
      obtain ⟨h1, h2, h3, h4⟩ := hm
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨h1, h2, h3, h4⟩
    · intro hm
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hm
      obtain ⟨h1, h2, h3, h4⟩ := hm
      exact ⟨h1, h2, h3, h4⟩
  rw [heq]
  exact (isClosed_iInter (fun f => isClosed_iInter (hadd f))).inter
    ((isClosed_iInter (fun c => isClosed_iInter (hsmul c))).inter
      ((isClosed_iInter hpos).inter hnorm))

private theorem meanSet_nonempty (G : Type u) [Group G] : (meanSet G).Nonempty := by
  refine ⟨fun f => f (toTopology _ (1 : G)), ?_, ?_, ?_, ?_⟩
  · intro f g
    rfl
  · intro c f
    rfl
  · intro f hf
    exact hf _
  · rfl

private theorem meanSet_compact (G : Type u) [Group G] : IsCompact (meanSet G) := by
  have hsub : meanSet G ⊆ Set.univ.pi
      (fun f : (WithDiscreteTopology G →ᵇ ℝ) => Set.Icc (-‖f‖) ‖f‖) := by
    intro m hm
    rw [Set.mem_pi]
    intro f _
    obtain ⟨hadd, hsmul, hpos, hnorm⟩ := hm
    have hb := abs_le.mp (abs_mean_of_mem hadd hsmul hpos hnorm f)
    change m f ∈ Set.Icc (-‖f‖) ‖f‖
    rw [Set.mem_Icc]
    exact hb
  have hT : IsCompact (Set.univ.pi
      (fun f : (WithDiscreteTopology G →ᵇ ℝ) => Set.Icc (-‖f‖) ‖f‖)) :=
    isCompact_univ_pi (fun f => isCompact_Icc)
  exact hT.of_isClosed_subset (meanSet_closed G) hsub

private theorem meanSet_convex (G : Type u) [Group G] : Convex ℝ (meanSet G) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxa, hxs, hxp, hxn⟩ := hx
  obtain ⟨hya, hys, hyp, hyn⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hxa, hya]
    ring
  · intro c f
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hxs, hys]
    ring
  · intro f hf
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hxp f hf)) (mul_nonneg hb (hyp f hf))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hxn, hyn, mul_one, mul_one]
    exact hab

private instance meanAction (G : Type u) [Group G] : MulAction G ↥(meanSet G) where
  smul g m :=
    ⟨fun f => m.1 (f.compContinuous (leftTrans G g)), by
      obtain ⟨hadd, hsmul, hpos, hnorm⟩ := m.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro f₁ f₂
        have e : (f₁ + f₂).compContinuous (leftTrans G g)
            = (f₁.compContinuous (leftTrans G g)) + (f₂.compContinuous (leftTrans G g)) := by
          ext x
          rfl
        simp only [e, hadd]
      · intro c f
        have e : (c • f).compContinuous (leftTrans G g)
            = c • (f.compContinuous (leftTrans G g)) := by
          ext x
          rfl
        simp only [e, hsmul]
      · intro f hf
        apply hpos
        intro x
        exact hf _
      · simp only [one_compContinuous]
        exact hnorm⟩
  one_smul m := by
    ext f
    have e : f.compContinuous (leftTrans G (1 : G)) = f := by
      ext x
      have hx : leftTrans G (1 : G) x = x := by
        change toTopology _ ((1 : G) * ofTopology x) = x
        rw [one_mul, toTopology_ofTopology]
      simp only [compContinuous_apply, hx]
    change m.1 (f.compContinuous (leftTrans G 1)) = m.1 f
    rw [e]
  mul_smul a b m := by
    ext f
    have e : f.compContinuous (leftTrans G (a * b))
        = (f.compContinuous (leftTrans G a)).compContinuous (leftTrans G b) := by
      ext x
      have hx : leftTrans G (a * b) x = (leftTrans G a) ((leftTrans G b) x) := by
        change toTopology _ ((a * b) * ofTopology x) = toTopology _ (a * (b * ofTopology x))
        rw [← mul_assoc]
      simp only [compContinuous_apply, hx]
    change m.1 (f.compContinuous (leftTrans G (a * b)))
      = m.1 ((f.compContinuous (leftTrans G a)).compContinuous (leftTrans G b))
    rw [e]

private theorem backward {G : Type u} [Group G]
    (hfp : ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [ContinuousAdd E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
      (K : Set E) (_hK_nonempty : K.Nonempty) (_hK_compact : IsCompact K)
      (_hK_convex : Convex ℝ K) [MulAction G K]
      (_hact_cont : ∀ g : G, Continuous (fun x : K ↦ ((g • x).val : E)))
      (_hact_affine : ∀ (g : G) (x y : K) (t : ℝ) (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1)
        (hmem : t • x.val + (1 - t) • y.val ∈ K),
        (g • ⟨t • x.val + (1 - t) • y.val, hmem⟩ : K).val =
          t • (g • x : K).val + (1 - t) • (g • y : K).val),
      ∃ x : K, ∀ g : G, g • x = x) :
    Nonempty (LeftInvariantMean G) := by
  have esmul : ∀ (a : G) (z : ↥(meanSet G)) (f : WithDiscreteTopology G →ᵇ ℝ),
      ((a • z).val) f = z.val (f.compContinuous (leftTrans G a)) := fun a z f => rfl
  have hcont : ∀ g : G,
      Continuous (fun x : ↥(meanSet G) ↦
        ((g • x).val : (WithDiscreteTopology G →ᵇ ℝ) → ℝ)) := by
    intro g
    change Continuous fun x : ↥(meanSet G) =>
      fun (f : WithDiscreteTopology G →ᵇ ℝ) => x.val (f.compContinuous (leftTrans G g))
    exact continuous_pi_iff.mpr fun (f : WithDiscreteTopology G →ᵇ ℝ) =>
      (continuous_apply _).comp continuous_subtype_val
  have haffine : ∀ (g : G) (x y : ↥(meanSet G)) (t : ℝ) (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1)
      (hmem : t • x.val + (1 - t) • y.val ∈ meanSet G),
      (g • ⟨t • x.val + (1 - t) • y.val, hmem⟩ : ↥(meanSet G)).val =
        t • (g • x : ↥(meanSet G)).val + (1 - t) • (g • y : ↥(meanSet G)).val := by
    intro g x y t _ _ hmem
    ext f
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [esmul, esmul, esmul]
    have ew : (⟨t • x.val + (1 - t) • y.val, hmem⟩ : ↥(meanSet G)).val
        = t • x.val + (1 - t) • y.val := rfl
    rw [ew]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨mstar, hfix⟩ :=
    hfp (BFun G) (meanSet G)
      (meanSet_nonempty G) (meanSet_compact G) (meanSet_convex G) hcont haffine
  obtain ⟨hadd, hsmul, hpos, hnorm⟩ := mstar.2
  refine ⟨LeftInvariantMean.mk ?_ ?_ ?_⟩
  · exact PositiveLinearMap.mk₀
      { toFun := mstar.1
        map_add' := hadd
        map_smul' := fun c f => by simp [hsmul c f, smul_eq_mul] }
      (fun f hf => hpos f (fun x => hf x))
  · exact hnorm
  · intro g f
    have hfg : mstar.1 (f.compContinuous (leftTrans G g⁻¹)) = mstar.1 f :=
      congrFun (Subtype.ext_iff.mp (hfix g⁻¹)) f
    exact hfg

set_option linter.unusedVariables false in
/-- **Day's fixed-point theorem for amenable groups.** A discrete group $G$ admits a
left-invariant mean if and only if every continuous affine action of $G$ on a nonempty compact
convex subset of a locally convex Hausdorff real topological vector space has a global fixed
point.

More precisely, for a group $G$ (discrete, in the sense that the mean is defined on bounded
functions on the discrete copy of $G$), `Nonempty (LeftInvariantMean G)` holds if and only if,
for every real locally convex Hausdorff topological vector space $E$ in the same universe as $G$,
every nonempty compact convex $K \subseteq E$, and every action of $G$ on $K$ by continuous
affine transformations — a `MulAction` of $G$ on $K$ where each $g$ acts by a map $K \to K$
continuous for the subspace topology (`hact_cont`, stated through the coercion to $E$) and
preserving convex combinations within $K$ (`hact_affine`) — there is $x \in K$ with
$g \cdot x = x$ for all $g \in G$. The same-universe convention lets Day's proof apply the
fixed-point property to the weak-star dual of the bounded functions on $G$.

Sources: Mahlon M. Day, *Fixed-point theorems for compact convex sets*, Illinois J. Math. 5
(1961), 585–590, DOI 10.1215/ijm/1255631582, Theorem 1; Alan L. T. Paterson, *Amenability*,
Mathematical Surveys and Monographs, vol. 29, American Mathematical Society (1988),
DOI 10.1090/surv/029, Chapter 2, Theorem 2.24. -/
public theorem day_fixedPoint (G : Type u) [Group G] :
    Nonempty (MetaMathlibExt.LeftInvariantMean G) ↔
      ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        [ContinuousAdd E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
        (K : Set E) (hK_nonempty : K.Nonempty) (hK_compact : IsCompact K)
        (hK_convex : Convex ℝ K) [MulAction G K]
        (hact_cont : ∀ g : G, Continuous (fun x : K ↦ ((g • x).val : E)))
        (hact_affine : ∀ (g : G) (x y : K) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
          (hmem : t • x.val + (1 - t) • y.val ∈ K),
          (g • ⟨t • x.val + (1 - t) • y.val, hmem⟩ : K).val =
            t • (g • x : K).val + (1 - t) • (g • y : K).val),
        ∃ x : K, ∀ g : G, g • x = x
    := by
  constructor
  · rintro ⟨M⟩
    exact forward M
  · intro h
    exact backward h

end MathlibExt.GroupTheory.DayFixedPointWanted
