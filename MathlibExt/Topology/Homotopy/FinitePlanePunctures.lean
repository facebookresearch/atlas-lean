/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PointedHomeomorph
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenKernel
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Finset.Preimage
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The fundamental group of finitely punctured planar domains -/

noncomputable section
open Function Set Topology TopologicalSpace Metric FundamentalGroup Monoid.Coprod
open MathlibExt.Topology.Homotopy.VanKampenWanted
open scoped unitInterval
namespace FinitePlanePunctures

private def freeSum (A B : Type) : Monoid.Coprod (FreeGroup A) (FreeGroup B) ≃* FreeGroup (A ⊕ B) :=
  MonoidHom.toMulEquiv (lift (FreeGroup.map Sum.inl) (FreeGroup.map Sum.inr))
    (FreeGroup.lift (Sum.elim (inl ∘ FreeGroup.of) (inr ∘ FreeGroup.of)))
    (hom_ext (FreeGroup.ext_hom _ _ fun _ ↦ rfl) (FreeGroup.ext_hom _ _ fun _ ↦ rfl))
    (FreeGroup.ext_hom _ _ (by rintro (a | b) <;> rfl))

private lemma glue {X : Type} [TopologicalSpace X] (U V : Set X) (ho : IsOpen U) (hp : IsOpen V)
    (cover : U ∪ V = univ) (hu : IsPathConnected U) (hv : IsPathConnected V)
    [SimplyConnectedSpace ↥(U ∩ V)] (b : ↥(U ∩ V)) :
    Nonempty (FundamentalGroup X b.val ≃* Monoid.Coprod
      (FundamentalGroup U ⟨b.val, b.2.1⟩) (FundamentalGroup V ⟨b.val, b.2.2⟩)) := by
  let l := map (ContinuousMap.subtypeVal U) (⟨b.val, b.2.1⟩ : U)
  let r := map (ContinuousMap.subtypeVal V) (⟨b.val, b.2.2⟩ : V)
  let F := lift l r
  have hw : IsPathConnected (U ∩ V) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hinj : Injective F := by
    apply (MonoidHom.ker_eq_bot_iff F).mp
    rw [show F.ker = _ from ker_vanKampen_two U V ho hp cover hu hv hw b]
    apply Subgroup.normalClosure_eq_bot_iff.mpr
    rintro _ ⟨q, rfl⟩; rw [Subsingleton.elim q 1]; simp
  let W : Bool → Opens X := fun i ↦ cond i ⟨V, hp⟩ ⟨U, ho⟩
  have mem (i) : b.val ∈ W i := by cases i; exacts [b.2.1, b.2.2]
  have hc : IsOpenCover W := by
    apply IsOpenCover.mk; ext x; simp [W, Bool.exists_bool, ← Set.ext_iff.mp cover x]
  have pc (i j) : IsPathConnected ((W i : Set X) ∩ W j) := by
    cases i <;> cases j <;> dsimp [W] <;> try rw [inter_self]
    exacts [hu, hw, inter_comm U V ▸ hw, hv]
  let inc (i : Bool) : FundamentalGroup (W i) ⟨b.val, mem i⟩ →* FundamentalGroup X b.val :=
    map (ContinuousMap.subtypeVal (W i : Set X)) (⟨b.val, mem i⟩ : W i)
  let factor : ∀ i, FundamentalGroup (W i) ⟨b.val, mem i⟩ →* Monoid.Coprod _ _
    | false => inl (M := FundamentalGroup U ⟨b.val, b.2.1⟩) (N := FundamentalGroup V ⟨b.val, b.2.2⟩)
    | true => inr
  have fac : F.comp (Monoid.CoprodI.lift factor) = Monoid.CoprodI.lift inc := by
    apply Monoid.CoprodI.ext_hom; intro i; cases i <;> ext1 q
    · exact (lift_apply_inl l r q).trans
        (Monoid.CoprodI.lift_of (M := fun i ↦ FundamentalGroup (W i) ⟨b.val, mem i⟩) inc
          (i := false) q).symm
    · exact (lift_apply_inr l r q).trans
        (Monoid.CoprodI.lift_of (M := fun i ↦ FundamentalGroup (W i) ⟨b.val, mem i⟩) inc
          (i := true) q).symm
  have hs := vanKampen_surjective W mem hc pc
  refine ⟨(MulEquiv.ofBijective F ⟨hinj, fun x ↦ ?_⟩).symm⟩
  obtain ⟨z, hz⟩ := hs x
  exact ⟨Monoid.CoprodI.lift factor z, (DFunLike.congr_fun fac z).trans hz⟩

private def pull (S : Finset ℂ) {T : Set ℂ} (e : ℂ ≃ₜ T) : Finset ℂ :=
  S.preimage (fun z ↦ (e z).val) (Subtype.val_injective.comp e.injective).injOn

private lemma pull_card (S : Finset ℂ) (T : Set ℂ) [DecidablePred (· ∈ T)] (e : ℂ ≃ₜ T) :
    (pull S e).card = (S.filter (· ∈ T)).card := by
  classical
  have hr : range (fun z ↦ (e z).val) = T := by
    exact (e.surjective.range_comp (Subtype.val : T → ℂ)).trans Subtype.range_coe
  rw [pull, Finset.card_preimage]; congr 1; exact Finset.filter_congr fun a _ ↦ Set.ext_iff.mp hr a

private def portion (S : Finset ℂ) {T : Set ℂ} (e : ℂ ≃ₜ T) :
    ↥((↑(pull S e) : Set ℂ)ᶜ) ≃ₜ ((Subtype.val : ↥((↑S : Set ℂ)ᶜ) → ℂ) ⁻¹' T) where
  toFun z := ⟨⟨(e z).val, fun h ↦ z.2 (Finset.mem_preimage.mpr h)⟩, (e z).2⟩
  invFun w := ⟨e.symm ⟨w.val.val, w.2⟩, fun h ↦ w.val.2 (by
    have hh := Finset.mem_preimage.mp h; simpa using hh)⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.val)
  right_inv w := by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun z : T ↦ z.val) (e.apply_symm_apply ⟨w.val.val, w.2⟩)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma connected (S : Finset ℂ) : PathConnectedSpace ↥((S : Set ℂ)ᶜ) :=
  isPathConnected_iff_pathConnectedSpace.mp (Set.Countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) S.finite_toSet.countable)

private def halfRight (y : ℝ) : ℝ ≃ₜ Ioi y :=
  Real.expOrderIso.toHomeomorph.trans ((Homeomorph.addRight y).subtype
    (p := fun x : ℝ ↦ 0 < x) (q := fun x : ℝ ↦ y < x) (fun x ↦ by
      change 0 < x ↔ y < x + y; simp))
private def halfLeft (y : ℝ) : ℝ ≃ₜ Iio y :=
  (halfRight (-y)).trans ((Homeomorph.neg ℝ).subtype
    (p := fun x : ℝ ↦ -y < x) (q := fun x : ℝ ↦ x < y) (fun x ↦ by
      change -y < x ↔ -x < y; constructor <;> intro h <;> linarith))

private def halfChart (f : ℂ ≃ₜ ℝ × ℝ) (T : Set ℝ) (e : ℝ ≃ₜ T) :
    ℂ ≃ₜ (fun z : ℂ ↦ (f z).1) ⁻¹' T := by
  let g : T × ℝ ≃ₜ (fun z : ℂ ↦ (f z).1) ⁻¹' T :=
    { toFun := fun z ↦ ⟨f.symm (z.1.val, z.2), by change (f (f.symm _)).1 ∈ T; simp⟩
      invFun := fun z ↦ (⟨(f z.val).1, z.2⟩, (f z.val).2)
      left_inv := fun z ↦ by apply Prod.ext <;> simp
      right_inv := fun z ↦ Subtype.ext (f.symm_apply_apply z.val)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (f.trans (e.prodCongr (.refl ℝ))).trans g

private def coord (p q : ℂ) (hne : p ≠ q) : ℂ ≃ₜ ℝ × ℝ :=
  (Homeomorph.subRight p).trans ((Homeomorph.mulRight₀ (q - p)⁻¹
    (inv_ne_zero (sub_ne_zero.mpr hne.symm))).trans Complex.equivRealProdCLM.toHomeomorph)

private lemma cut (S : Finset ℂ) (p q : ℂ) (hne : p ≠ q) :
    let f := coord p q hne
    ∃ l r : ℝ, (f p).1 < l ∧ l < r ∧ r < (f q).1 ∧ ∀ z ∈ S, (f z).1 < l ∨ r < (f z).1 := by
  classical
  intro f
  have p0 : (f p).1 = 0 := by simp [f, coord]
  have q1 : (f q).1 = 1 := by simp [f, coord, mul_inv_cancel₀ (sub_ne_zero.mpr hne.symm)]
  let levels := S.image (fun z ↦ (f z).1)
  obtain ⟨t, ht, ht'⟩ := (Ioo_infinite (by norm_num : (0:ℝ)<1)).exists_notMem_finset levels
  have op : IsOpen ((↑levels : Set ℝ)ᶜ ∩ Ioo 0 1) :=
    levels.finite_toSet.isClosed.isOpen_compl.inter isOpen_Ioo
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp op t ⟨ht', ht⟩
  have interval : Icc (t - δ/2) (t + δ/2) ⊆ (↑levels : Set ℝ)ᶜ ∩ Ioo 0 1 := by
    intro x hx; apply hd; rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have bounds : t - δ/2 ≤ t + δ/2 := by linarith
  refine ⟨t-δ/2, t+δ/2, p0 ▸ (interval (left_mem_Icc.mpr bounds)).2.1, by linarith,
    q1 ▸ (interval (right_mem_Icc.mpr bounds)).2.2, fun z hz ↦ ?_⟩
  by_contra! h; exact (interval ⟨h.1, h.2⟩).1 (Finset.mem_image_of_mem _ hz)

private def onePuncture (a : ℂ) : ContinuousMap.HomotopyEquiv ↥({a}ᶜ : Set ℂ) Circle := by
  let move := (Homeomorph.subRight a).subtype (p := fun x : ℂ ↦ x ≠ a)
    (q := fun x : ℂ ↦ x ≠ 0) (fun x ↦ not_congr sub_eq_zero.symm)
  have : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  let drop := (ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
    (ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))).some
  exact (move.trans (homeomorphUnitSphereProd ℂ)).toHomotopyEquiv.trans
    (drop.trans (Homeomorph.prodUnique Circle Unit).toHomotopyEquiv)

private lemma plane_calc (n : ℕ) : ∀ (S : Finset ℂ), S.card = n → ∀ x : ↥((S : Set ℂ)ᶜ),
    Nonempty (FundamentalGroup _ x ≃* FreeGroup (Fin n)) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hn x
    rcases n with _ | n
    · have he := Finset.card_eq_zero.mp hn; subst S
      have e : ↥(((∅ : Finset ℂ) : Set ℂ)ᶜ) ≃ₜ ℂ :=
        (Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ ℂ)
      have : ContractibleSpace ↥(((∅ : Finset ℂ) : Set ℂ)ᶜ) := e.contractibleSpace
      let := uniqueOfSubsingleton (1 : FundamentalGroup _ x)
      let := uniqueOfSubsingleton (1 : FreeGroup (Fin 0))
      exact ⟨MulEquiv.ofUnique⟩
    rcases n with _ | n
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hn
      have eq : ((↑({a} : Finset ℂ) : Set ℂ)ᶜ) = {a}ᶜ := by simp
      let e := (Homeomorph.setCongr eq).toHomotopyEquiv.trans (onePuncture a)
      let c := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
      let w := (AddCircle.windingNumberIso (c (e x))).trans
        (FreeGroup.mulEquivIntOfUnique (α := Fin 1)).symm
      exact ⟨(mulEquivOfHomotopyEquivAt e x _ rfl).trans
        ((mulEquivOfHomeomorphAt c (e x) _ rfl).trans w)⟩
    -- An empty strip separates two punctures, even if some of the other points are collinear.
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    let f := coord p q hpq
    obtain ⟨l, r, hl, hlr, hr, gap⟩ := cut S p q hpq
    let L : Set ℂ := (fun z ↦ (f z).1) ⁻¹' Iio r
    let R : Set ℂ := (fun z ↦ (f z).1) ⁻¹' Ioi l
    let eL : ℂ ≃ₜ L := halfChart f _ (halfLeft r)
    let eR : ℂ ≃ₜ R := halfChart f _ (halfRight l)
    let S₁ := pull S eL; let S₂ := pull S eR
    have c₁ : S₁.card = (S.filter (· ∈ L)).card := pull_card S L eL
    have c₂ : S₂.card = (S.filter (· ∈ R)).card := pull_card S R eR
    have hpart : S.filter (· ∈ R) = S.filter (· ∉ L) := by
      apply Finset.filter_congr; intro z hz; change l < (f z).1 ↔ ¬(f z).1 < r
      rcases gap z hz with h | h <;> constructor <;> intro hh <;> linarith
    have sum : S₁.card + S₂.card = S.card := by
      rw [c₁, c₂, hpart, Finset.card_filter_add_card_filter_not]
    have pos₁ : 0 < S₁.card :=
      c₁ ▸ Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hl.trans hlr⟩⟩
    have pos₂ : 0 < S₂.card :=
      c₂ ▸ Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hlr.trans hr⟩⟩
    let U : Set ↥((S : Set ℂ)ᶜ) := Subtype.val ⁻¹' L
    let V : Set ↥((S : Set ℂ)ᶜ) := Subtype.val ⁻¹' R
    have ou : IsOpen U := isOpen_Iio.preimage (f.continuous.fst.comp continuous_subtype_val)
    have ov : IsOpen V := isOpen_Ioi.preimage (f.continuous.fst.comp continuous_subtype_val)
    have cov : U ∪ V = univ := eq_univ_of_forall fun z ↦ by
      change (f z.val).1 < r ∨ l < (f z.val).1
      by_cases h : (f z.val).1 < r
      · exact Or.inl h
      · exact Or.inr (hlr.trans_le (le_of_not_gt h))
    let eU := portion S eL; let eV := portion S eR
    have pcu : IsPathConnected U := by
      have := connected S₁
      exact isPathConnected_iff_pathConnectedSpace.mpr eU.pathConnectedSpace
    have pcv : IsPathConnected V := by
      have := connected S₂
      exact isPathConnected_iff_pathConnectedSpace.mpr eV.pathConnectedSpace
    let strip : (Ioo l r × ℝ) ≃ₜ ↥(U ∩ V) :=
      { toFun := fun w ↦ ⟨⟨f.symm (w.1.val, w.2), fun hz ↦ by
            rcases gap _ hz with h | h
            all_goals simp only [show coord p q hpq = f from rfl, Homeomorph.apply_symm_apply] at h
            exacts [(not_lt_of_ge w.1.2.1.le h), (not_lt_of_ge w.1.2.2.le h)]⟩,
          by change (f (f.symm _)).1 < r ∧ l < (f (f.symm _)).1; simpa using w.1.2.symm⟩
        invFun := fun z ↦ (⟨(f z.val.val).1, z.2.2, z.2.1⟩, (f z.val.val).2)
        left_inv := fun w ↦ by apply Prod.ext <;> simp
        right_inv := fun z ↦ Subtype.ext (Subtype.ext (f.symm_apply_apply z.val.val))
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have : ContractibleSpace (Ioo l r) :=
      (convex_Ioo l r).contractibleSpace (Set.nonempty_Ioo.mpr hlr)
    have : ContractibleSpace ↥(U ∩ V) := strip.symm.contractibleSpace
    let b : ↥(U ∩ V) := Classical.arbitrary _
    obtain ⟨g⟩ := glue U V ou ov cov pcu pcv b
    let u : U := ⟨b.val, b.2.1⟩; let v : V := ⟨b.val, b.2.2⟩
    obtain ⟨a₁⟩ := ih S₁.card (by omega) S₁ rfl (eU.symm u)
    obtain ⟨a₂⟩ := ih S₂.card (by omega) S₂ rfl (eV.symm v)
    have := connected S
    refine ⟨(fundamentalGroupMulEquivOfPathConnected x b.val).trans (g.trans ?_)⟩
    exact (((mulEquivOfHomeomorphAt eU.symm u _ rfl).trans a₁).coprodCongr
      ((mulEquivOfHomeomorphAt eV.symm v _ rfl).trans a₂)).trans ((freeSum _ _).trans
        (FreeGroup.freeGroupCongr (finSumFinEquiv.trans (finCongr (sum.trans hn)))))

/-- **A finitely punctured plane has free fundamental group of rank the number of punctures.**
For any finite set of complex numbers and any basepoint in its complement, the actual
fundamental group is isomorphic to a free group with one generator for each deleted point.
The statement includes the empty set. The isomorphism is not a canonical choice of meridians.

Source: Derived for the computation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 4, p. 53, using the two-open-set form of Theorem 1.20, pp. 43–44. -/
public theorem fundamental_group (S : Finset ℂ) (x : ↥((S : Set ℂ)ᶜ)) :
    Nonempty (FundamentalGroup _ x ≃* FreeGroup (Fin S.card)) := plane_calc S.card S rfl x

end FinitePlanePunctures
end
