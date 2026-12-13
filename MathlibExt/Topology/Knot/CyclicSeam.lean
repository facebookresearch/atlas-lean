/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenKernel
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.PresentedGroup
public import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedProd
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section
open Set Function Topology TopologicalSpace FundamentalGroup
open MathlibExt.Topology.Homotopy.VanKampenWanted
open Monoid.Coprod
namespace TorusKnot

/-- **The relator of the two core circles.** The word in the free group on $a, b$ is
$a^m b^{-n}$, with $a$ the first core label and $b$ the second.

Source: Follows A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. -/
@[expose] public def coreRelator (m n : ℕ) : FreeGroup Bool :=
  FreeGroup.of false ^ m * (FreeGroup.of true ^ n)⁻¹

private lemma onto {X : Type*} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (cover : U ∪ V = univ) (pu : IsPathConnected U) (pv : IsPathConnected V)
    (pw : IsPathConnected (U ∩ V)) (b : ↥(U ∩ V)) :
    Surjective (lift (map (inclusionSub U) (inclusionInterLeft U V b))
      (map (inclusionSub V) (inclusionInterRight U V b))) := by
  let l := map (inclusionSub U) (inclusionInterLeft U V b)
  let r := map (inclusionSub V) (inclusionInterRight U V b)
  let W : Bool → Opens X := fun i ↦ cond i ⟨V, hV⟩ ⟨U, hU⟩
  have mem (i) : b.val ∈ W i := by cases i; exacts [b.2.1, b.2.2]
  have hc : IsOpenCover W := by
    apply IsOpenCover.mk; ext x; simp [W, Bool.exists_bool, ← Set.ext_iff.mp cover x]
  have pc (i j) : IsPathConnected ((W i : Set X) ∩ W j) := by
    cases i <;> cases j <;> dsimp [W] <;> try rw [inter_self]
    exacts [pu, pw, inter_comm U V ▸ pw, pv]
  let inc (i : Bool) : FundamentalGroup (W i) ⟨b.val, mem i⟩ →* FundamentalGroup X b.val :=
    map (ContinuousMap.subtypeVal (W i : Set X)) (⟨b.val, mem i⟩ : W i)
  let factor : ∀ i, FundamentalGroup (W i) ⟨b.val, mem i⟩ →* Monoid.Coprod _ _
    | false => inl (M := FundamentalGroup U ⟨b.val, b.2.1⟩) (N := FundamentalGroup V ⟨b.val, b.2.2⟩)
    | true => inr
  have fac : (lift l r).comp (Monoid.CoprodI.lift factor) = Monoid.CoprodI.lift inc := by
    apply Monoid.CoprodI.ext_hom; intro i; cases i <;> ext1 q
    · exact (lift_apply_inl l r q).trans
        (Monoid.CoprodI.lift_of (M := fun i ↦ FundamentalGroup (W i) ⟨b.val, mem i⟩) inc _).symm
    · exact (lift_apply_inr l r q).trans
        (Monoid.CoprodI.lift_of (M := fun i ↦ FundamentalGroup (W i) ⟨b.val, mem i⟩) inc _).symm
  intro g; obtain ⟨q, hq⟩ := vanKampen_surjective W mem hc pc g
  exact ⟨Monoid.CoprodI.lift factor q, (DFunLike.congr_fun fac q).trans hq⟩

-- Expressing each local group in its own winding coordinate keeps both core marks.
private lemma cyclic_power {G : Type*} [Group G] (e : G ≃* Multiplicative ℤ) (g : G) :
    g = (e.symm (Multiplicative.ofAdd 1)) ^ (e g).toAdd := by
  apply e.injective; rw [map_zpow, e.apply_symm_apply]
  change (e g).toAdd = (e g).toAdd • (1 : ℤ); simp

/-- **Two cyclic pieces and a cyclic seam give a one-relator fundamental group.**
Let two path-connected open sets cover a space, with path-connected intersection.
Choose infinite cyclic coordinates on all three based fundamental groups. If the positive
seam generator maps to the $m$th and $n$th powers of the two positive generators, the
ambient group has presentation $\langle a, b\mid a^m=b^n\rangle$, with the indicated
based inclusion images as generators.

Source: Derived from the van Kampen computation in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. -/
public theorem cyclic_cover {X : Type*} [TopologicalSpace X] (m n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (cover : U ∪ V = univ) (pu : IsPathConnected U)
    (pv : IsPathConnected V) (pw : IsPathConnected (U ∩ V)) (b : ↥(U ∩ V))
    (L : FundamentalGroup U (inclusionInterLeft U V b) ≃* Multiplicative ℤ)
    (R : FundamentalGroup V (inclusionInterRight U V b) ≃* Multiplicative ℤ)
    (W : FundamentalGroup (U ∩ V : Set X) b ≃* Multiplicative ℤ)
    (hL : map (inclusionInterLeft U V) b (W.symm (.ofAdd 1)) = L.symm (.ofAdd 1) ^ m)
    (hR : map (inclusionInterRight U V) b (W.symm (.ofAdd 1)) = R.symm (.ofAdd 1) ^ n) :
    ∃ e : PresentedGroup {coreRelator m n} ≃* FundamentalGroup X b.val,
      e (.of false) = map (inclusionSub U) _ (L.symm (.ofAdd 1)) ∧
      e (.of true) = map (inclusionSub V) _ (R.symm (.ofAdd 1)) := by
  let l := map (inclusionSub U) (inclusionInterLeft U V b)
  let r := map (inclusionSub V) (inclusionInterRight U V b)
  let F := lift l r
  let A : PresentedGroup {coreRelator m n} := .of false
  let B : PresentedGroup {coreRelator m n} := .of true
  let α := L.symm (Multiplicative.ofAdd 1); let β := R.symm (Multiplicative.ofAdd 1)
  let i := map (inclusionInterLeft U V) b; let j := map (inclusionInterRight U V) b
  have K := ker_vanKampen_two U V hU hV cover pu pv pw b
  have red : A ^ m = B ^ n := by
    apply mul_inv_eq_one.mp
    have h := PresentedGroup.one_of_mem (rels := {coreRelator m n}) (x := coreRelator m n) rfl
    change (PresentedGroup.mk {coreRelator m n}) (FreeGroup.of false ^ m *
      (FreeGroup.of true ^ n)⁻¹) = 1 at h
    rw [map_mul, map_inv, map_pow, map_pow] at h; exact h
  let back := lift ((zpowersHom _ A).comp L.toMonoidHom) ((zpowersHom _ B).comp R.toMonoidHom)
  have backL (u) : back (inl u) = A ^ (L u).toAdd := lift_apply_inl ..
  have backR (v) : back (inr v) = B ^ (R v).toAdd := lift_apply_inr ..
  have small : F.ker ≤ back.ker := by
    rw [show F.ker = _ from K]; apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, rfl⟩; change back (inl (i w) * (inr (j w))⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one, backL, backR]
    dsimp only [i, j]
    have h := cyclic_power W w
    conv_lhs => rw [h, map_zpow, hL, map_zpow, map_pow, L.apply_symm_apply]
    conv_rhs => rw [h, map_zpow, hR, map_zpow, map_pow, R.apply_symm_apply]
    simpa [← zpow_natCast, ← zpow_mul] using congrArg (· ^ (W w).toAdd) red
  have surj := onto U V hU hV cover pu pv pw b
  let G := F.liftOfSurjective surj ⟨back, small⟩
  have split (z) : G (F z) = back z := F.liftOfRightInverse_comp_apply ..
  have rel : (l α)^m = (r β)^n := by
    have hmem : inl (i (W.symm (.ofAdd 1))) * (inr (j (W.symm (.ofAdd 1))))⁻¹ ∈ F.ker := by
      rw [show F.ker = _ from K]; exact Subgroup.subset_normalClosure ⟨_, rfl⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hmem
    change F (inl _) = F (inr _) at hmem
    exact ((map_pow l α m).symm.trans (congrArg l hL.symm)).trans
      (((lift_apply_inl l r _).symm.trans (hmem.trans (lift_apply_inr l r _))).trans
        ((congrArg r hR).trans (map_pow r β n)))
  let gen : Bool → FundamentalGroup X b.val := fun k ↦ cond k (r β) (l α)
  let H : PresentedGroup {coreRelator m n} →* FundamentalGroup X b.val :=
    PresentedGroup.toGroup (f := gen) (by
      rintro t ⟨⟩; simp only [coreRelator, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      exact mul_inv_eq_one.mpr rel)
  have hA : H A = l α := PresentedGroup.toGroup.of ..
  have hB : H B = r β := PresentedGroup.toGroup.of ..
  have gA : G (l α) = A := by
    calc G (l α) = G (F (inl α)) := congrArg G (lift_apply_inl l r α).symm
         _ = A := by rw [split, backL]; simp [α]
  have gB : G (r β) = B := by
    calc G (r β) = G (F (inr β)) := congrArg G (lift_apply_inr l r β).symm
         _ = B := by rw [split, backR]; simp [β]
  have left : G.comp H = MonoidHom.id _ := by
    apply PresentedGroup.ext; rintro (_|_)
    exacts [(congrArg G hA).trans gA, (congrArg G hB).trans gB]
  have whole : (H.comp back) = F := by
    apply hom_ext
    · ext1 u; change H (back (inl u)) = F (inl u); rw [backL, map_zpow, hA]
      exact (map_zpow l α _).symm.trans ((congrArg l (cyclic_power L u).symm).trans
        (lift_apply_inl l r u).symm)
    · ext1 v; change H (back (inr v)) = F (inr v); rw [backR, map_zpow, hB]
      exact (map_zpow r β _).symm.trans ((congrArg r (cyclic_power R v).symm).trans
        (lift_apply_inr l r v).symm)
  refine ⟨MonoidHom.toMulEquiv H G left ?_, hA, hB⟩
  ext1 g; obtain ⟨z, rfl⟩ := surj g
  exact (congrArg H (split z)).trans (DFunLike.congr_fun whole z)

-- When a small ball is added back, every component of the old open set which meets
-- it already contains the whole punctured ball. This also establishes path connectedness
-- before applying the based two-set form of van Kampen.
private lemma old_connected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (U V : Set X) (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = univ)
    [LocallyPathConnectedSpace U] (hw : IsPathConnected (U ∩ V)) : IsPathConnected U := by
  obtain ⟨a, ha⟩ := hw.nonempty
  let x : U := ⟨a, ha.1⟩; let A := pathComponent x
  have ac := IsClopen.pathComponent x
  let D := (Subtype.val : U → X) '' A ∪ V
  have hit (u : U) (h : u.val ∈ V) : u ∈ A :=
    (joinedIn_iff_joined x.2 u.2).mp ((hw.joinedIn a ha u.val ⟨u.2, h⟩).mono inter_subset_left)
  have eq : Dᶜ = (Subtype.val : U → X) '' Aᶜ := by
    ext y; constructor
    · intro h; have hv : y ∉ V := fun hy ↦ h (Or.inr hy)
      have hy := ((Set.ext_iff.mp cov y).mpr trivial).resolve_right hv
      exact ⟨⟨y, hy⟩, fun k ↦ h (Or.inl ⟨_, k, rfl⟩), rfl⟩
    · rintro ⟨u, hu, rfl⟩ (⟨v, hv, eq⟩|h)
      · obtain rfl : v = u := Subtype.ext eq; exact hu hv
      · exact hu (hit u h)
  have cl : IsClopen D :=
    ⟨isOpen_compl_iff.mp (eq ▸ ou.isOpenEmbedding_subtypeVal.isOpenMap _ ac.isClosed.isOpen_compl),
    (ou.isOpenEmbedding_subtypeVal.isOpenMap _ ac.isOpen).union ov⟩
  have full := cl.eq_univ ⟨a, Or.inr ha.2⟩
  have all (u : U) : u ∈ A := by
    by_contra hn; have H : u.val ∈ Dᶜ := eq ▸ ⟨u, hn, rfl⟩; rw [full] at H; exact H trivial
  exact isPathConnected_iff_pathConnectedSpace.mpr ⟨⟨x⟩, fun u v ↦ Joined.trans (Joined.symm
    (all u)) (all v)⟩
private lemma add_ball {X : Type*} [TopologicalSpace X] (U V : Set X) (ou : IsOpen U)
    (ov : IsOpen V) (cov : U ∪ V = univ) (pu : IsPathConnected U) (pv : IsSimplyConnected V)
    (pw : IsSimplyConnected (U ∩ V)) (x : U) : Bijective (map (ContinuousMap.subtypeVal U) x) := by
  let := pv.simplyConnectedSpace; let := pw.simplyConnectedSpace
  obtain ⟨y, hy⟩ := pw.nonempty; let b : ↥(U ∩ V) := ⟨y, hy⟩
  let l := map (inclusionSub U) (inclusionInterLeft U V b)
  let r := map (inclusionSub V) (inclusionInterRight U V b)
  let F := lift l r
  have hi : Injective F := by
    rw [← MonoidHom.ker_eq_bot_iff, show F.ker = _ from ker_vanKampen_two U V ou ov cov pu
      pv.isPathConnected pw.isPathConnected b]; apply Subgroup.normalClosure_eq_bot_iff.mpr
    rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w 1]; simp
  have hs := onto U V ou ov cov pu pv.isPathConnected pw.isPathConnected b
  have hl : Bijective l := by
    constructor
    · rw [← lift_comp_inl l r]; exact hi.comp inl_injective
    · intro g; obtain ⟨w, rfl⟩ := hs g
      let f := lift (MonoidHom.id (FundamentalGroup U (inclusionInterLeft U V b)))
        (1 : FundamentalGroup V (inclusionInterRight U V b) →* _)
      refine ⟨f w, DFunLike.congr_fun (show l.comp f = F from ?_) w⟩
      apply hom_ext
      · ext1 v; change l (f (inl v)) = F (inl v); rw [show f (inl v) = v from lift_apply_inl ..]
        exact (lift_apply_inl l r v).symm
      · ext1 v; rw [Subsingleton.elim v 1]; simp
  have := isPathConnected_iff_pathConnectedSpace.mp pu
  have B :=
    mapOfEq_bijective_of_pathConnected (ContinuousMap.subtypeVal U) (inclusionInterLeft U V b)
    (by rw [mapOfEq_rfl]; exact hl) x
  rwa [mapOfEq_rfl] at B

/-- **Returning a puncture with a three-dimensional chart preserves the fundamental group.**
In a path-connected $T_1$ space suppose a point has an open Euclidean three-space chart
centred there, and its complement is locally path-connected. The complement is path-connected
and its inclusion induces an isomorphism on fundamental groups at every surviving point.

Source: Derived from the compactification-point argument in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, p. 47. -/
public theorem puncture_chart {X : Type*} [TopologicalSpace X] [T1Space X] [PathConnectedSpace X]
    (f : C(EuclideanSpace ℝ (Fin 3), X)) (hf : IsOpenEmbedding f)
    [LocallyPathConnectedSpace ↥({f 0}ᶜ : Set X)] : IsPathConnected ({f 0}ᶜ : Set X) ∧
    ∀ x : ↥({f 0}ᶜ : Set X), Bijective (map (ContinuousMap.subtypeVal ({f 0}ᶜ : Set X)) x) := by
  let U := ({f 0}ᶜ : Set X); let V := range f
  have cov : U ∪ V = univ := eq_univ_of_forall fun x ↦ by
    by_cases h : x = f 0; exacts [Or.inr ⟨0, h.symm⟩, Or.inl h]
  have eq : U ∩ V = f '' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x; constructor
    · rintro ⟨h, ⟨v, rfl⟩⟩; exact ⟨v, fun e ↦ h (congrArg f e), rfl⟩
    · rintro ⟨v, h, rfl⟩; exact ⟨fun e ↦ h (hf.injective e), mem_range_self _⟩
  have sv : IsSimplyConnected V := by
    rw [show V = f '' univ from image_univ.symm, hf.isEmbedding.isSimplyConnected_image]
    have : ContractibleSpace (univ : Set (EuclideanSpace ℝ (Fin 3))) :=
      (Homeomorph.Set.univ _).contractibleSpace
    exact inferInstanceAs (SimplyConnectedSpace (univ : Set (EuclideanSpace ℝ (Fin 3))))
  have ss : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_of_three_le_finrank (by simp)
  have cp : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).contractibleSpace ⟨1, by norm_num⟩
  have sw : IsSimplyConnected (U ∩ V) := by
    rw [eq, hf.isEmbedding.isSimplyConnected_image]
    exact (homeomorphUnitSphereProd _).toHomotopyEquiv.simplyConnectedSpace
  have pu := old_connected U V isOpen_compl_singleton hf.isOpen_range cov sw.isPathConnected
  exact ⟨pu, add_ball U V isOpen_compl_singleton hf.isOpen_range cov pu sv sw⟩

end TorusKnot
end
