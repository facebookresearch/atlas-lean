/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.ComponentCrossings
public import MathlibExt.Topology.Homotopy.ConeSuspension
import MathlibExt.Topology.Convenient.QuotientProduct
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-! # A marked free basis for the fundamental group of the unreduced suspension -/
noncomputable section
open Set Function Topology FundamentalGroup MetaMathlibExt
open scoped unitInterval
namespace SuspensionBasis

variable {X : Type*} [TopologicalSpace X]

public instance quotientTopology : TopologicalSpace (Suspension X) :=
  inferInstanceAs (TopologicalSpace (Quotient (suspensionSetoid X)))
@[expose] public def project : C(X × I, Suspension X) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
public theorem quotient_map : IsQuotientMap (project (X := X)) := isQuotientMap_quotient_mk'
public theorem project_eq (a b : X × I) : project a = project b ↔
    a.2 = b.2 ∧ (a.2 = 0 ∨ a.2 = 1 ∨ a.1 = b.1) := by
  rw [show project a = project b ↔ (suspensionSetoid X).r a b from Quotient.eq]
  change (a = b ∨ ((a.2.val = 0 ∧ b.2.val = 0) ∨ (a.2.val = 1 ∧ b.2.val = 1))) ↔ _
  constructor
  · rintro (rfl | ⟨h, k⟩ | ⟨h, k⟩)
    · exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨Subtype.ext (h.trans k.symm), Or.inl (Subtype.ext h)⟩
    · exact ⟨Subtype.ext (h.trans k.symm), Or.inr (Or.inl (Subtype.ext h))⟩
  · rintro ⟨e, h | h | h⟩
    · exact Or.inr (Or.inl ⟨congrArg Subtype.val h, congrArg Subtype.val (e.symm.trans h)⟩)
    · exact Or.inr (Or.inr ⟨congrArg Subtype.val h, congrArg Subtype.val (e.symm.trans h)⟩)
    · exact Or.inl (Prod.ext h e)
private lemma zero_eq (x y : X) : project (x, 0) = project (y, 0) :=
  (project_eq ..).mpr ⟨rfl, Or.inl rfl⟩
private lemma one_eq (x y : X) : project (x, 1) = project (y, 1) :=
  (project_eq ..).mpr ⟨rfl, Or.inr (Or.inl rfl)⟩
public def meridian (x₀ x : X) : Path (project (x₀, 0)) (project (x₀, 1)) where
  toFun t := project (x, t)
  continuous_toFun := project.continuous.comp (continuous_const.prodMk continuous_id)
  source' := zero_eq ..
  target' := one_eq ..
@[simp] public theorem meridian_apply (x₀ x : X) (t : I) : meridian x₀ x t = project (x, t) := by
  unfold meridian; rfl
public def circuit (x₀ x : X) : FundamentalGroup (Suspension X) (project (x₀, 0)) :=
  fromPath (.mk ((meridian x₀ x).trans (meridian x₀ x₀).symm))

public theorem circuit_eq (x₀ x : X) : circuit x₀ x = fromPath (.mk
    ((meridian x₀ x).trans (meridian x₀ x₀).symm)) := by rfl

private def moveMeridian (x₀ : X) {a b : X} (p : Path a b) :
    (meridian x₀ a).Homotopy (meridian x₀ b) where
  toFun z := project (p z.1, z.2)
  continuous_toFun :=
    project.continuous.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
  map_zero_left t := by rw [p.source]; rfl
  map_one_left t := by rw [p.target]; rfl
  prop' t z hz := by
    rcases hz with rfl | hz
    · exact zero_eq ..
    · obtain rfl := hz; exact one_eq ..
public theorem circuit_of_joined (x₀ : X) {a b : X} (h : Joined a b) :
    circuit x₀ a = circuit x₀ b := by
  apply CategoryTheory.End.ext; exact Path.Homotopic.Quotient.eq.mpr
    ⟨(moveMeridian x₀ h.somePath).hcomp (.refl _)⟩
@[simp] public theorem circuit_self (x : X) : circuit x x = 1 := by
  apply CategoryTheory.End.ext; exact Path.Homotopic.Quotient.eq.mpr
    ⟨Path.Homotopy.reflTransSymm _ |>.symm⟩

-- Use the native quotient and restrict it to the open bands before descending a
-- homotopy. Only the extra time factor needs to be locally compact.
private lemma time_ok : FactorsThrough (ContinuousMap.snd : C(X × I, I)) project :=
  fun _ _ h ↦ ((project_eq ..).mp h).1
private def height : C(Suspension X, I) := quotient_map.lift ContinuousMap.snd time_ok
private lemma hproj (p : X × I) : height (project p) = p.2 := by
  exact DFunLike.congr_fun (quotient_map.lift_comp ContinuousMap.snd time_ok) p
private def side (k : Bool) : Set (Suspension X) :=
  if k then {z | 0 < height z} else {z | height z < 1}
private lemma side_open (k : Bool) : IsOpen (side k : Set (Suspension X)) := by
  cases k; exacts [isOpen_lt height.continuous continuous_const,
    isOpen_lt continuous_const height.continuous]
private lemma mem_side (x : X) (t : I) (k : Bool) : project (x, t) ∈ side k ↔
    (if k then 0 < t else t < 1) := by
      cases k <;> simp only [side, Bool.false_eq_true, ite_false, ite_true, mem_ofPred_eq, hproj]
private def midSet : Set (Suspension X) := side false ∩ side true
private def half : I := ⟨1/2, by norm_num⟩
private def mid (x : X) : midSet (X :=
  X) := ⟨project (x, half), (mem_side ..).mpr (by change (1/2:ℝ) < 1; norm_num),
  (mem_side ..).mpr (by change (0:ℝ) < 1/2; norm_num)⟩
private lemma mid_ok : FactorsThrough (fun z : project ⁻¹' (midSet : Set (Suspension X)) ↦ z.val.1)
    (project.restrictPreimage midSet) := by
  intro a b h; obtain ⟨_, eq⟩ := (project_eq ..).mp (congrArg Subtype.val h)
  exact (eq.resolve_left ((mem_side ..).mp a.2.2).ne').resolve_left ((mem_side ..).mp a.2.1).ne
private lemma midQ (X : Type*) [TopologicalSpace X] : IsQuotientMap ((project (X :=
  X)).restrictPreimage midSet) :=
  (quotient_map (X := X)).restrictPreimage_isOpen ((side_open false).inter (side_open true))
private def readX : C(midSet (X := X), X) := (midQ X).lift
  ⟨fun z : ↥(project ⁻¹' (midSet : Set
    (Suspension X))) ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩ mid_ok
private lemma mid_read (p : X × I) (h : project p ∈ midSet) : readX ⟨project p, h⟩ = p.1 := by
  let f : C(project ⁻¹' (midSet : Set (Suspension X)), X) :=
    ⟨_, continuous_fst.comp continuous_subtype_val⟩
  exact DFunLike.congr_fun ((midQ X).lift_comp f mid_ok) ⟨p, h⟩
private def interp (k : Bool) (s t : I) := if k then σ (s * σ t) else s * t
private def shrinkRaw (k : Bool) : C(I × ↥(project ⁻¹' (side k : Set (Suspension X))),
    (side k : Set (Suspension X))) := by
  let f (p : I × ↥(project ⁻¹' (side k : Set (Suspension X)))) :=
    project (p.2.val.1, interp k p.1 p.2.val.2)
  have hf : Continuous f := by
    cases k <;> unfold f interp <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have hm (p) : f p ∈ side k := by
    apply (mem_side ..).mpr
    have h := (mem_side ..).mp p.2.2; cases k
    · exact (unitInterval.mul_le_right).trans_lt h
    · have h' : σ p.2.val.2 < 1 := (unitInterval.strictAnti_symm h).trans_eq unitInterval.symm_zero
      have h'' := unitInterval.strictAnti_symm ((unitInterval.mul_le_right (x := p.1)).trans_lt h')
      change 0 < σ (p.1 * σ p.2.val.2); simpa only [unitInterval.symm_one] using h''
  exact ⟨fun p ↦ ⟨f p, hm p⟩, hf.subtype_mk hm⟩
private def tq (k : Bool) : C(I × ↥(project ⁻¹' (side k : Set (Suspension X))), I × (side k : Set
    (Suspension X))) :=
  (ContinuousMap.id I).prodMap (project.restrictPreimage (side k))
private lemma isTQ (k : Bool) : IsQuotientMap (tq (X := X) k) :=
  (quotient_map.restrictPreimage_isOpen (side_open k)).prodMap_right
private lemma fixes (k : Bool) : FactorsThrough (shrinkRaw (X := X) k) (tq k) := by
  rintro ⟨s, ⟨⟨x, t⟩, h⟩⟩ ⟨s', ⟨⟨y, u⟩, _⟩⟩ eq
  obtain rfl : s = s' := congrArg (fun p : I × (side k : Set (Suspension X)) ↦ p.1) eq
  have e := congrArg (fun p : I × (side k : Set (Suspension X)) ↦ p.2.val) eq
  obtain ⟨eq, he⟩ := (project_eq ..).mp e; change t = u at eq; subst u
  apply Subtype.ext; change project (x, interp k s t) = project (y, interp k s t)
  apply (project_eq ..).mpr; refine ⟨rfl, ?_⟩
  rcases he with h₀|h₁|hxy
  · change t = 0 at h₀; subst t; cases k
    · exact Or.inl (mul_zero _)
    · exact (lt_irrefl _ ((mem_side x 0 true).mp h : (0:I) < 0)).elim
  · change t = 1 at h₁; subst t; cases k
    · exact (lt_irrefl _ ((mem_side x 1 false).mp h : (1:I) < 1)).elim
    · right;left; simp [interp]
  · exact Or.inr (Or.inr hxy)
private def shrink (k : Bool) := (isTQ (X := X) k).lift (shrinkRaw k) (fixes k)
private lemma shrink_at (k : Bool) (s : I) (p : X × I) (h : project p ∈ side k) :
    (shrink k (s, ⟨project p, h⟩)).val = project (p.1, interp k s p.2) :=
  congrArg Subtype.val (DFunLike.congr_fun ((isTQ k).lift_comp (shrinkRaw k) (fixes k)) (s,
    (⟨p, h⟩ : ↥(project ⁻¹' (side k : Set (Suspension X))))))
private def pole (k : Bool) (x : X) : (side k : Set (Suspension X)) :=
  ⟨project (x, if k then 1 else 0),
  (mem_side ..).mpr (by cases k <;> exact zero_lt_one)⟩
private lemma contract (k : Bool) (x₀ : X) : ContractibleSpace (side k : Set (Suspension X)) := by
  rw [contractible_iff_id_nullhomotopic]; refine ⟨pole k x₀, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩
  refine ⟨shrink k, ?_, ?_⟩ <;> rintro ⟨z, hz⟩ <;> obtain
    ⟨⟨x, t⟩, rfl⟩ := quotient_map.surjective z <;>
    apply Subtype.ext <;> change (shrink k (_ , ⟨project (x, t), hz⟩)).val = _ <;> rw [shrink_at]
  · cases k
    · change project (x, 0*t) = project (x₀, 0); rw [zero_mul]; exact zero_eq ..
    · change project (x, σ (0 * σ t)) = project (x₀, 1)
      rw [zero_mul, unitInterval.symm_zero]; exact one_eq ..
  · cases k <;> simp [interp]

private def coord (z : midSet (X := X)) := ZerothHomotopy.mk (readX z)
private lemma read_mid (x : X) : readX (mid x) = x := mid_read (x, half) _
private lemma joined_mid (z : midSet (X := X)) : Joined z (mid (readX z)) := by
  obtain ⟨⟨⟨x, t⟩, h⟩, rfl⟩ := (midQ X).surjective z
  have lo : 0 < t := (mem_side x t true).mp h.2
  have hi : t < 1 := (mem_side x t false).mp h.1
  let f : C(Ioo (0:ℝ) 1, midSet (X := X)) := ⟨fun s ↦
    ⟨project (x, ⟨s.val, s.2.1.le, s.2.2.le⟩), (mem_side ..).mpr s.2.2, (mem_side ..).mpr s.2.1⟩,
    by fun_prop⟩
  have : PathConnectedSpace (Ioo (0:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo ..).isPathConnected ⟨1/2, by norm_num⟩)
  change Joined (⟨project (x, t), h⟩ : midSet) (mid (readX ⟨project (x, t), h⟩)); rw [mid_read]
  exact (PathConnectedSpace.joined (⟨t.val, lo, hi⟩ : Ioo (0:ℝ) 1)
    ⟨1/2, by norm_num⟩).map f.continuous
private lemma classes (a b : midSet (X := X)) : coord a = coord b ↔ Joined a b := by
  constructor
  · intro eq; have j : Joined (readX a) (readX b) := Quotient.exact eq
    have h : Continuous (mid (X := X)) := by unfold mid; fun_prop
    exact (joined_mid a).trans ((j.map h).trans (joined_mid b).symm)
  · rintro ⟨p⟩; exact ZerothHomotopy.sound (p.map readX.continuous)
-- The two affine halves concatenate to the original parametrized meridian.
private def cut₁ (t : I) : I := ⟨t.val/2, by constructor <;> linarith [t.2.1, t.2.2]⟩
private def cut₂ (t : I) : I := ⟨(1+t.val)/2, by constructor <;> linarith [t.2.1, t.2.2]⟩
private def southHalf (x₀ x : X) : Path (pole false x₀) (⟨(mid x).val,
    (mid x).2.1⟩ : side false) where
  toFun t := ⟨project (x, cut₁ t), (mem_side ..).mpr (by change t.val/2 < 1; linarith [t.2.2])⟩
  continuous_toFun := by unfold cut₁; fun_prop
  source' := Subtype.ext (by
    change project (x, cut₁ 0) = project (x₀, 0)
    rw [show cut₁ 0 = 0 from Subtype.ext (by dsimp [cut₁]; norm_num)]; exact zero_eq ..)
  target' := Subtype.ext (by change project (x, cut₁ 1) = project (x, half); rfl)
private def northHalf (x₀ x : X) : Path (⟨(mid x).val, (mid x).2.2⟩ : side true)
    (pole true x₀) where
  toFun t := ⟨project (x, cut₂ t), (mem_side ..).mpr (by change 0 < (1+t.val)/2; linarith [t.2.1])⟩
  continuous_toFun := by unfold cut₂; fun_prop
  source' := Subtype.ext (by
    change project (x, cut₂ 0) = project (x, half)
    rw [show cut₂ 0 = half from Subtype.ext (by dsimp [cut₂, half]; norm_num)])
  target' := Subtype.ext (by
    change project (x, cut₂ 1) = project (x₀, 1)
    rw [show cut₂ 1 = 1 from Subtype.ext (by dsimp [cut₂]; norm_num)]; exact one_eq ..)
private lemma walk (x₀ x : X) : ((southHalf x₀ x).map continuous_subtype_val).trans
    ((northHalf x₀ x).map continuous_subtype_val) = meridian x₀ x := by
  ext t; rw [Path.trans_apply]; split_ifs with h
  · apply congrArg (fun r : I ↦ project (x, r)); apply Subtype.ext
    change (2*t.val)/2 = t.val; ring
  · apply congrArg (fun r : I ↦ project (x, r)); apply Subtype.ext
    change (1+(2*t.val-1))/2 = t.val; ring

/-- **The unreduced suspension has a free fundamental group on all but one path component.**
Fix $x_0$ in the original space and use the south suspension point as basepoint.
There is one free generator for every path component other than that of $x_0$. For
any point of such a component, its generator goes up the meridian over that point and
back down the meridian over $x_0$. No local path-connectedness assumption is made.

Source: Derived for the unreduced suspension calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 18(a), p. 54; Chapter 0, pp. 8–9 for the suspension. -/
public theorem component_basis (x₀ : X) :
    ∃ e : FreeGroup {c : ZerothHomotopy X // c ≠ ZerothHomotopy.mk x₀} ≃*
        FundamentalGroup (Suspension X) (project (x₀, 0)),
      ∀ (x : X) (h : ZerothHomotopy.mk x ≠ ZerothHomotopy.mk x₀),
        e (.of ⟨ZerothHomotopy.mk x, h⟩) = circuit x₀ x := by
  classical
  let i₀ := ZerothHomotopy.mk x₀
  let rep (i : ZerothHomotopy X) :=
    mid (if i = i₀ then x₀ else (ZerothHomotopy.mk_surjective i).choose)
  have sec (i) : coord (rep i) = i := by
    dsimp only [coord, rep]; rw [read_mid]; split_ifs with e
    exacts [e.symm, (ZerothHomotopy.mk_surjective i).choose_spec]
  have base_eq : rep i₀ = mid x₀ := by simp [rep]
  have := contract false x₀; have := contract true x₀
  have cov : (side false : Set (Suspension X)) ∪ side true = univ := eq_univ_of_forall fun z ↦ by
    by_cases h : height z < 1; · exact Or.inl h
    exact Or.inr (lt_of_lt_of_le zero_lt_one (le_of_not_gt h))
  obtain ⟨E, mark⟩ := crossing_basis _ _ (side_open false) (side_open true) cov
    (pole false x₀) (pole true x₀) coord rep sec classes i₀
  refine ⟨E, fun x h ↦ ?_⟩; have eq : coord (mid x) = ZerothHomotopy.mk x := congrArg _ (read_mid x)
  have hw : coord (mid x) ≠ i₀ := eq ▸ h
  have M := mark (mid x) hw (southHalf x₀ x) (northHalf x₀ x)
  rw [base_eq] at M
  have H := M (southHalf x₀ x₀) (northHalf x₀ x₀); rw [walk, walk] at H
  exact (congrArg (fun i ↦ E (FreeGroup.of i)) (Subtype.ext eq.symm)).trans H

/-- **Two meridian circuits agree exactly when their original points are joined by a path.**
Both circuits return along the meridian over the same reference point of the original
space. A circuit is trivial exactly on the reference path component.

Source: Derived for the unreduced suspension problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 18(a), p. 54. -/
public theorem circuit_eq_iff (x₀ a b : X) : circuit x₀ a = circuit x₀ b ↔ Joined a b := by
  refine ⟨fun h ↦ ?_, circuit_of_joined x₀⟩
  obtain ⟨e, M⟩ := component_basis x₀
  have trivial_iff (x : X) (hx : circuit x₀ x = 1) :
      ZerothHomotopy.mk x = ZerothHomotopy.mk x₀ := by
    by_contra ne
    exact FreeGroup.of_ne_one _ (e.injective (((M x ne).trans hx).trans e.map_one.symm))
  by_cases ha : ZerothHomotopy.mk a = ZerothHomotopy.mk x₀
  · have one := (circuit_of_joined x₀ (Quotient.exact ha)).trans (circuit_self x₀)
    have hb := trivial_iff b (h.symm.trans one)
    exact Quotient.exact (ha.trans hb.symm)
  by_cases hb : ZerothHomotopy.mk b = ZerothHomotopy.mk x₀
  · have one := (circuit_of_joined x₀ (Quotient.exact hb)).trans (circuit_self x₀)
    exact (ha (trivial_iff a (h.trans one))).elim
  have eq := FreeGroup.of_injective (e.injective ((M a ha).trans (h.trans (M b hb).symm)))
  exact Quotient.exact (congrArg Subtype.val eq)

end SuspensionBasis
end
