/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.ConeSuspension
public import MathlibExt.Topology.Homotopy.PathOpenCoverGrid
public import MathlibExt.Topology.Convenient.QuotientProduct
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import MathlibExt.Topology.Sphere.SuspensionQuotient
public import MathlibExt.Topology.Covering.DeckTransformations
public import MathlibExt.GroupTheory.FreeBasisCayleyTree
public import Mathlib.Tactic

/-! # Universal covers of a sphere with a diameter or an intersecting circle

The first model is a line of embedded two-spheres; the second has one sphere at each
vertex of the free Cayley tree on two letters. A positively oriented connector goes from
the south pole on sheet $g$ to the north pole on sheet $g a_j$. The geometric covering
maps send both marks and whole lifted arcs to the prescribed subspaces.

Both constructions are posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 4, printed p. 79. The labelled models and readouts are derived here.
-/
public section
noncomputable section
open Set Function Topology MetaMathlibExt AlgebraicTopology
namespace SphereConnectors
local notation "I" => unitInterval
local notation "S₁" => Set.Elem (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
local notation "S₂" => Set.Elem (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
local notation "G" J:arg => FreeGroup J
variable {J : Type} [TopologicalSpace J]
local notation "A" J:arg => S₁ ⊕ J
local notation "B" J:arg => MetaMathlibExt.Suspension (A J)
instance suspensionTopology (J : Type) [TopologicalSpace J] : TopologicalSpace (B J) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

def raw (p : A J × I) : B J :=
  Quotient.mk (suspensionSetoid _) p

private lemma qraw : IsQuotientMap (raw (J := J)) :=
  isQuotientMap_quotient_mk'

private lemma eq_raw (p q : A J × I) :
    raw p = raw q ↔ p = q ∨ (p.2 = 0 ∧ q.2 = 0) ∨ (p.2 = 1 ∧ q.2 = 1) := by
  change (@Quotient.mk _ (suspensionSetoid _) p = Quotient.mk _ q) ↔ _; rw [Quotient.eq]
  change _ ∨ (_ ∧ _) ∨ (_ ∧ _) ↔ _; simp only [Subtype.ext_iff]; rfl

private def refPoint : A J :=
  .inl (southPt 1)

private def height : C(B J, I) :=
  ⟨Quotient.lift Prod.snd
      (by
        intro a b e; change a = b ∨ (_ ∧ _) ∨ (_ ∧ _) at e
        rcases e with rfl | ⟨x, y⟩ | ⟨x, y⟩ <;>
          first | rfl | exact Subtype.ext (x.trans y.symm)),
    qraw.continuous_iff.mpr continuous_snd⟩

private def pole (d : Bool) : B J :=
  raw (refPoint, if d then 1 else 0)

private lemma pole_at (z : A J) (d : Bool) : raw (z, if d then 1 else 0) = pole d := by
  apply (eq_raw _ _).mpr; cases d
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private def zone (d : Bool) : Set (B J) :=
  if d then {x | 0 < (height x).val} else {x | (height x).val < 1}

private lemma opZone (d : Bool) : IsOpen (zone d : Set (B J)) := by
  cases d
  · exact isOpen_lt (continuous_subtype_val.comp height.continuous) continuous_const
  · exact isOpen_lt continuous_const (continuous_subtype_val.comp height.continuous)

private lemma pole_zone (d : Bool) : (pole d : B J) ∈ zone d := by
  cases d <;> change (0 : ℝ) < 1 <;> norm_num

def tag : A J → G J :=
  Sum.elim (fun _ ↦ 1) FreeGroup.of

-- Away from the two poles the direction of a meridian is unique; the transition
-- multiplies a sheet label on the right by the generator of that connector.
private def changeAt (x : B J) : G J :=
  tag (Quotient.out x).1

private lemma tag_at (z : A J) (t : I) (lo : 0 < t.val) (hi : t.val < 1) :
    changeAt (raw (z, t)) = tag z := by
  have h : raw (Quotient.out (raw (z, t))) = raw (z, t) := Quotient.out_eq _
  rcases (eq_raw _ _).mp h with eq | ⟨_, o⟩ | ⟨_, o⟩
  · exact congrArg (tag ∘ Prod.fst) eq
  · exact (lo.ne' (congrArg Subtype.val o)).elim
  · exact (hi.ne (congrArg Subtype.val o)).elim

abbrev wordTopology (J : Type) : TopologicalSpace (G J) :=
  ⊥

attribute [local instance] wordTopology
private local instance discG : DiscreteTopology (G J) :=
  ⟨rfl⟩

variable [DiscreteTopology J]
private lemma contTag : Continuous (tag (J := J)) :=
  Continuous.sumElim continuous_const continuous_of_discreteTopology

private lemma contChangeAt : ContinuousOn (changeAt (J := J)) (zone false ∩ zone true) := by
  let V : Set (B J) := zone false ∩ zone true
  have qr := qraw.restrictPreimage_isOpen ((opZone false).inter (opZone true) : IsOpen V)
  apply continuousOn_iff_continuous_domRestrict.mpr; apply qr.continuous_iff.mpr
  exact
    ((contTag.comp continuous_fst).comp continuous_subtype_val).congr fun p ↦
      (tag_at p.val.1 p.val.2 p.property.2 p.property.1).symm

private def change (i j : Bool) (x : B J) (g : G J) : G J :=
  if i = j then g else if j then g * changeAt x else g * (changeAt x)⁻¹

def core (J : Type) [TopologicalSpace J] [DiscreteTopology J] :
    FiberBundleCore Bool (B J) (G J) where
  baseSet := zone
  isOpen_baseSet := opZone
  indexAt x := decide (1 / 2 ≤ (height x).val)
  mem_baseSet_at
    x := by
    by_cases h : (1 : ℝ) / 2 ≤ (height x).val
    · rw [show decide ((1 : ℝ) / 2 ≤ (height x).val) = true from decide_eq_true h]
      change 0 < (height x).val; linarith
    · rw [show decide ((1 : ℝ) / 2 ≤ (height x).val) = false from decide_eq_false h]
      change (height x).val < 1; linarith
  coordChange := change
  coordChange_self := by simp [change]
  coordChange_comp := by
    intro i j k x _ g
    cases i <;> cases j <;> cases k <;> simp [change]
  continuousOn_coordChange := by
    have c :
      ContinuousOn (fun p : B J × G J ↦ changeAt p.1) ((zone false ∩ zone true) ×ˢ univ) :=
      contChangeAt.comp continuous_fst.continuousOn (fun _ h ↦ h.1)
    intro i j; cases i <;> cases j
    · exact continuous_snd.continuousOn
    · exact continuous_snd.continuousOn.mul c
    · have hi :
        ContinuousOn (fun p : B J × G J ↦ p.2 * (changeAt p.1)⁻¹)
          ((zone false ∩ zone true) ×ˢ univ) :=
        continuous_snd.continuousOn.mul c.inv
      rw [inter_comm] at hi; exact hi
    · exact continuous_snd.continuousOn

local notation:max "TreeSpace" J:arg => FiberBundleCore.TotalSpace (core J)
def projection : TreeSpace J → B J :=
  (core J).proj

lemma covering : IsCoveringMap (projection (J := J)) :=
  FiberBundle.isCoveringMap (F := G J) (E := (core J).Fiber)

private def chart (d : Bool) (x : TreeSpace J) : B J × G J :=
  (core J).localTriv d x

private def plant (d : Bool) (p : B J × G J) : TreeSpace J :=
  ((core J).localTriv d).toOpenPartialHomeomorph.symm p

private lemma coordinates (i j : Bool) (p : B J × G J) (hi : p.1 ∈ zone i)
    (hj : p.1 ∈ zone j) : chart j (plant i p) = (p.1, change i j p.1 p.2) := by
  change
    (_, change ((core J).indexAt p.1) j p.1 (change i ((core J).indexAt p.1) p.1 p.2)) = _
  exact
    Prod.ext rfl
      ((core J).coordChange_comp i _ j p.1 ⟨⟨hi, (core J).mem_baseSet_at _⟩, hj⟩ _)

private lemma plant_cont (d : Bool) : ContinuousOn (plant (J := J) d) (zone d ×ˢ univ) :=
  ((core J).localTriv d).toOpenPartialHomeomorph.symm.continuousOn

private lemma chart_cont (d : Bool) :
    ContinuousOn (chart (J := J) d) (projection ⁻¹' zone d) :=
  ((core J).localTriv d).continuousOn

private lemma plant_chart (d : Bool) (x : TreeSpace J) (hx : projection x ∈ zone d) :
    plant d (chart d x) = x :=
  ((core J).localTriv d).toOpenPartialHomeomorph.left_inv hx

private lemma samePlant (d e : Bool) (x : B J) (hd : x ∈ zone d) (he : x ∈ zone e)
    (g : G J) : plant d (x, g) = plant e (x, change d e x g) := by
  rw [← coordinates d e (x, g) hd he]; exact (plant_chart e _ he).symm

def node (d : Bool) (g : G J) : TreeSpace J :=
  plant d (pole d, g)

def meridian (g : G J) (z : A J) (t : I) : TreeSpace J :=
  if t.val ≤ 1 / 2 then plant false (raw (z, t), g) else plant true (raw (z, t), g * tag z)

private lemma left_mer (g : G J) (z : A J) (t : I) (h : t.val < 1) :
    meridian g z t = plant false (raw (z, t), g) := by
  unfold meridian; split_ifs with e
  · rfl
  · have lo : 0 < t.val := by linarith
    exact (samePlant false true (raw (z, t)) h lo g |>.trans
      (by simp [change, tag_at z t lo h])).symm

private lemma right_mer (g : G J) (z : A J) (t : I) (h : 0 < t.val) :
    meridian g z t = plant true (raw (z, t), g * tag z) := by
  unfold meridian; split_ifs with e
  · have hi : t.val < 1 := by linarith
    exact
      (samePlant false true (raw (z, t)) hi h g).trans (by simp [change, tag_at z t h hi])
  · rfl

private lemma contMer (g : G J) : Continuous (fun q : A J × I ↦ meridian g q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr; intro q
  have ht : Continuous (fun q : A J × I ↦ q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  by_cases h : q.2.val < 1
  · have hh : (zone false ×ˢ univ : Set (B J × G J)) ∈ 𝓝 (raw q, g) :=
      prod_mem_nhds ((opZone false).mem_nhds h) Filter.univ_mem
    have c : Continuous (fun v : A J × I ↦ (raw v, g)) :=
      qraw.continuous.prodMk continuous_const
    have atq := ((plant_cont false).continuousAt hh).comp (x := q) c.continuousAt
    apply atq.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt ht (continuous_const (y := (1 : ℝ)))).mem_nhds h] with v hv
    exact left_mer g v.1 v.2 hv
  · have lo : 0 < q.2.val := by linarith [q.2.2.2]
    have hh : (zone true ×ˢ univ : Set (B J × G J)) ∈ 𝓝 (raw q, g * tag q.1) :=
      prod_mem_nhds ((opZone true).mem_nhds lo) Filter.univ_mem
    have c : Continuous (fun v : A J × I ↦ (raw v, g * tag v.1)) :=
      qraw.continuous.prodMk (continuous_const.mul (contTag.comp continuous_fst))
    apply
      (((plant_cont true).continuousAt hh).comp (x := q)
          c.continuousAt).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) ht).mem_nhds lo] with v hv
    exact right_mer g v.1 v.2 hv

lemma mer_zero (g : G J) (z : A J) : meridian g z 0 = node false g := by
  rw [left_mer g z 0 zero_lt_one]
  exact congrArg (fun x ↦ plant false (x, g)) (pole_at z false)

lemma mer_one (g : G J) (z : A J) : meridian g z 1 = node true (g * tag z) := by
  rw [right_mer g z 1 zero_lt_one]
  exact congrArg (fun x ↦ plant true (x, g * tag z)) (pole_at z true)

lemma mer_over (g : G J) (z : A J) (t : I) : projection (meridian g z t) = raw (z, t) := by
  unfold meridian; split <;> rfl

private def endTime (d : Bool) : I :=
  if d then 1 else 0

-- The open polar zones exclude the opposite pole. Move the height to the retained end
-- and descend the homotopy through the restricted quotient.
private def squeeze (d : Bool) (s t : I) : I :=
  Icc.convexComb t (endTime d) s

omit [DiscreteTopology J] in
private lemma squeeze_zone (d : Bool) (s t : I) (z : A J) (h : raw (z, t) ∈ zone d) :
    raw (z, squeeze d s t) ∈ zone d := by
  cases d
  · change t.val < 1 at h; change (squeeze false s t).val < 1; apply lt_of_le_of_lt _ h
    change (Icc.convexComb t 0 s).val ≤ t.val; simp [Icc.convexComb]
    nlinarith [mul_nonneg t.2.1 s.2.1]
  · change 0 < t.val at h; change 0 < (squeeze true s t).val; apply lt_of_lt_of_le h
    exact Icc.le_convexComb (show t ≤ endTime true from t.2.2) s

private def shrink (d : Bool) (s : I) (x : B J) : B J :=
  raw ((Quotient.out x).1, squeeze d s (height x))

omit [DiscreteTopology J] in
private lemma shrink_at (d : Bool) (s : I) (p : A J × I) (h : raw p ∈ zone d) :
    shrink d s (raw p) = raw (p.1, squeeze d s p.2) := by
  change raw ((Quotient.out (raw p)).1, squeeze d s p.2) = _
  have H : raw (Quotient.out (raw p)) = raw p := Quotient.out_eq _
  rcases (eq_raw _ _).mp H with eq | ⟨_, x0⟩ | ⟨_, x1⟩
  · rw [eq]
  · cases d
    · apply (eq_raw _ _).mpr; right; left; simp [x0, squeeze, endTime]
    · have hh : 0 < p.2.val := h; rw [x0] at hh; exact (lt_irrefl _ hh).elim
  · cases d
    · have hh : p.2.val < 1 := h; rw [x1] at hh; exact (lt_irrefl _ hh).elim
    · apply (eq_raw _ _).mpr; right; right; simp [x1, squeeze, endTime]

private def retractPole (d : Bool) : C(I × (zone d : Set (B J)), (zone d : Set (B J))) := by
  let V := zone (J := J) d
  have inside (s : I) (x : V) : shrink d s x.val ∈ V := by
    rcases x with ⟨x, h⟩
    obtain ⟨p, rfl⟩ := qraw.surjective x; rw [shrink_at d s p h]
    exact squeeze_zone d s _ _ h
  refine ⟨fun x ↦ ⟨_, inside x.1 x.2⟩, Continuous.subtype_mk ?_ _⟩
  have Q : IsQuotientMap (Prod.map (id : I → I) (V.restrictPreimage raw)) :=
    (qraw.restrictPreimage_isOpen (opZone d)).prodMap_right
  apply Q.continuous_iff.mpr
  have c :
    Continuous (fun x : I × (raw ⁻¹' V) ↦ raw (x.2.val.1, squeeze d x.1 x.2.val.2)) := by
    apply qraw.continuous.comp
    apply
      Continuous.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    unfold squeeze; fun_prop
  exact c.congr fun x ↦ (shrink_at d x.1 x.2.val x.2.property).symm

private instance contract (d : Bool) : ContractibleSpace (zone (J := J) d) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine
    ⟨⟨pole d, pole_zone d⟩,
      ⟨{ toContinuousMap := retractPole d, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · rintro ⟨x, h⟩; obtain ⟨p, rfl⟩ := qraw.surjective x; apply Subtype.ext
    change shrink d 0 (raw p) = raw p; rw [shrink_at _ _ _ h]; simp [squeeze]
  · rintro ⟨x, h⟩; obtain ⟨p, rfl⟩ := qraw.surjective x; apply Subtype.ext
    change shrink d 1 (raw p) = pole d; rw [shrink_at _ _ _ h]
    simpa [squeeze, endTime] using pole_at p.1 d

private def basePath (z : A J) : Path (pole (J := J) false) (pole true) :=
  ⟨⟨fun t ↦ raw (z, t), qraw.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    pole_at z false, pole_at z true⟩

private def upPath (g : G J) (z : A J) : Path (node false g) (node true (g * tag z)) :=
  ⟨⟨meridian g z, (contMer g).comp (continuous_const.prodMk continuous_id)⟩, mer_zero ..,
    mer_one ..⟩

private def subPath {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) (U : Set X)
    (h : ∀ t, p t ∈ U) : Path (⟨a, p.source ▸ h 0⟩ : U) ⟨b, p.target ▸ h 1⟩ :=
  ⟨⟨fun t ↦ ⟨p t, h t⟩, p.continuous.subtype_mk _⟩, Subtype.ext p.source,
    Subtype.ext p.target⟩

local notation:max "Cl" => Path.Homotopic.Quotient
local notation:max "mkP" => Path.Homotopic.Quotient.mk
private def localPath (d : Bool) {x : B J} (h : x ∈ zone d) : Cl (pole d) x :=
  (mkP (PathConnectedSpace.somePath (⟨pole d, pole_zone d⟩ : zone d) ⟨x, h⟩)).map
    (ContinuousMap.subtypeVal _)

omit [DiscreteTopology J] in
private lemma local_eq (d : Bool) {x : B J} (h : x ∈ zone d) (p : Path (pole d) x)
    (hp : ∀ t, p t ∈ zone d) : localPath d h = mkP p := by
  have eq :
    mkP (PathConnectedSpace.somePath (⟨pole d, pole_zone d⟩ : zone d) ⟨x, h⟩) =
      mkP (subPath p _ hp) :=
    Subsingleton.elim _ _
  exact congrArg (fun c ↦ Path.Homotopic.Quotient.map c (ContinuousMap.subtypeVal _)) eq

omit [DiscreteTopology J] in
private lemma local_append (d : Bool) {x y : B J} (hx : x ∈ zone d) (hy : y ∈ zone d)
    (p : Path x y) (h : ∀ t, p t ∈ zone d) :
    (localPath d hx).trans (mkP p) = localPath d hy := by
  let s := PathConnectedSpace.somePath (⟨pole d, pole_zone d⟩ : zone d) ⟨x, hx⟩
  let t := subPath p _ h
  have eq :
    mkP (s.trans t) =
      mkP (PathConnectedSpace.somePath (⟨pole d, pole_zone d⟩ : zone d) ⟨y, hy⟩) :=
    Subsingleton.elim _ _
  have he :=
    congrArg (fun c ↦ Path.Homotopic.Quotient.map c (ContinuousMap.subtypeVal _)) eq
  rw [← Path.Homotopic.Quotient.mk_map, Path.map_trans,
    Path.Homotopic.Quotient.mk_trans] at he
  exact he

omit [DiscreteTopology J] in
private lemma split_base (z : A J) (t : I) (h0 : raw (z, t) ∈ zone false)
    (h1 : raw (z, t) ∈ zone true) :
    (localPath false h0).trans (localPath true h1).symm = mkP (basePath z) := by
  let p := basePath z
  let lo : Path (pole false) (raw (z, t)) := (p.subpath 0 t).cast p.source.symm rfl
  let hi : Path (pole true) (raw (z, t)) := (p.subpath t 1).symm.cast p.target.symm rfl
  have hl (s : I) : lo s ∈ zone false := by
    change (Icc.convexComb 0 t s).val < 1
    exact lt_of_le_of_lt (Icc.convexComb_le (show (0 : I) ≤ t from t.2.1) s) h0
  have hh (s : I) : hi s ∈ zone true := by
    change 0 < (Icc.convexComb t 1 (unitInterval.symm s)).val
    exact lt_of_lt_of_le h1 (Icc.le_convexComb t.2.2 _)
  rw [local_eq false h0 lo hl, local_eq true h1 hi hh, ← Path.Homotopic.Quotient.mk_symm, ←
    Path.Homotopic.Quotient.mk_trans]
  have eq := Path.Homotopic.mk_subpath_trans_mk_subpath p 0 t 1
  rw [← Path.Homotopic.Quotient.mk_trans, Path.subpath_zero_one] at eq
  have H : ((p.subpath 0 t).trans (p.subpath t 1)).Homotopic (p.cast p.source p.target) :=
    Path.Homotopic.Quotient.exact eq
  have hhi : hi.symm = (p.subpath t 1).cast rfl p.target.symm := by
    ext u
    change (p.subpath t 1) (unitInterval.symm (unitInterval.symm u)) = _
    rw [unitInterval.symm_symm]; rfl
  rw [hhi]; exact Quotient.sound (H.pathCast p.source.symm p.target.symm)

omit [DiscreteTopology J] in
private lemma sphere_paths (z : S₁) :
    mkP (basePath (J := J) (.inl z)) = mkP (basePath refPoint) := by
  let _ : PathConnectedSpace S₁ :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) _ zero_le_one)
  let a := PathConnectedSpace.somePath z (southPt 1)
  apply Quotient.sound
  refine
    ⟨{ toFun := fun p ↦ raw (.inl (a p.1), p.2),
        continuous_toFun :=
          qraw.continuous.comp
            ((continuous_inl.comp (a.continuous.comp continuous_fst)).prodMk
              continuous_snd),
        map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro t; change raw (.inl (a 0), t) = _; rw [a.source]; rfl
  · intro t; change raw (.inl (a 1), t) = _; rw [a.target]; rfl
  · rintro s t (rfl | ht)
    · exact (pole_at _ false).trans (pole_at _ false).symm
    · have e : t = 1 := ht; subst t; exact (pole_at _ true).trans (pole_at _ true).symm

-- Fundamental-group multiplication composes paths in reverse traversal order. The
-- two inversions here make the path for g·a_j append the forward connector circuit.
private def words : G J →* FundamentalGroup (B J) (pole false) :=
  FreeGroup.lift fun j ↦
    (FundamentalGroup.fromPath
        ((mkP (basePath (.inr j))).trans (mkP (basePath refPoint)).symm))⁻¹

private def wordPath (g : G J) : Cl (pole (J := J) false) (pole false) :=
  ((words g)⁻¹).asHom

omit [DiscreteTopology J] in
private lemma word_step (g : G J) (z : A J) :
    (wordPath (g * tag z)).trans (mkP (basePath refPoint)) =
      (wordPath g).trans (mkP (basePath z)) := by
  cases z with
  | inl z => rw [show tag (.inl z : A J) = 1 from rfl, mul_one, sphere_paths]
  | inr j =>
    change (((words (g * FreeGroup.of j))⁻¹).asHom).trans _ = _
    rw [map_mul, mul_inv_rev, show words (FreeGroup.of j) = _ from FreeGroup.lift_apply_of]
    simp only [inv_inv]
    change
      ((wordPath g).trans
              ((mkP (basePath (.inr j))).trans (mkP (basePath refPoint)).symm)).trans
          _ =
        _
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

private lemma chart_change (d e : Bool) (x : TreeSpace J) (hd : projection x ∈ zone d)
    (he : projection x ∈ zone e) :
    (chart e x).2 = change d e (projection x) (chart d x).2 := by
  have h := congrArg Prod.snd (coordinates d e (chart d x) hd he)
  rw [plant_chart d x hd] at h; exact h

private def reachPole (d : Bool) (g : G J) : Cl (pole (J := J) false) (pole d) :=
  match d with
  | false => wordPath g
  | true => (wordPath g).trans (mkP (basePath refPoint))

private def value (d : Bool) {x : B J} (h : x ∈ zone d) (g : G J) : Cl (pole false) x :=
  (reachPole d g).trans (localPath d h)

omit [DiscreteTopology J] in
private lemma switch {x : B J} (hs : x ∈ zone false) (hn : x ∈ zone true) (g : G J) :
    value false hs g = value true hn (g * changeAt x) := by
  obtain ⟨⟨z, t⟩, rfl⟩ := qraw.surjective x; rw [tag_at z t hn hs]
  change
    (wordPath g).trans (localPath false hs) =
      ((wordPath (g * tag z)).trans (mkP (basePath refPoint))).trans (localPath true hn)
  rw [word_step, ← split_base z t hs hn, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

private lemma compatible (i j : Bool) (x : TreeSpace J) (hi : projection x ∈ zone i)
    (hj : projection x ∈ zone j) : value i hi (chart i x).2 = value j hj (chart j x).2 := by
  cases i <;> cases j
  · rfl
  · rw [chart_change false true x hi hj]; exact switch hi hj _
  · rw [chart_change false true x hj hi]; exact (switch hj hi _).symm
  · rfl

-- A point upstairs determines a downstairs path class from the south pole. The two
-- chart formulas agree by the crossing identity; subdivision then tracks every path.
private def potential (x : TreeSpace J) : Cl (pole false) (projection x) :=
  value _ ((core J).mem_baseSet_at (projection x))
    (chart ((core J).indexAt (projection x)) x).2

private lemma value_at (d : Bool) (x : TreeSpace J) (h : projection x ∈ zone d) :
    potential x = value d h (chart d x).2 :=
  compatible _ _ _ _ _

private def Tracks {x y : TreeSpace J} (p : Path x y) :=
  (potential x).trans (mkP (p.map covering.continuous)) = potential y

private lemma small_tracks (d : Bool) {x y : TreeSpace J} (p : Path x y)
    (h : ∀ t, projection (p t) ∈ zone d) : Tracks p := by
  have hx : projection x ∈ zone d := p.source ▸ h 0
  have hy : projection y ∈ zone d := p.target ▸ h 1
  have c : Continuous (fun t ↦ (chart d (p t)).2) :=
    continuous_snd.comp ((chart_cont d).comp_continuous p.continuous h)
  have eq : (chart d x).2 = (chart d y).2 := by
    simpa using c.isConst_of_preconnectedSpace 0 1
  unfold Tracks; rw [value_at d x hx, value_at d y hy]; unfold value
  rw [Path.Homotopic.Quotient.trans_assoc, local_append d hx hy _ h, eq]

private lemma tracks_trans {x y z : TreeSpace J} {p : Path x y} {q : Path y z}
    (h : Tracks p) (k : Tracks q) : Tracks (p.trans q) := by
  unfold Tracks
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, ←
    Path.Homotopic.Quotient.trans_assoc, h]
  exact k

private lemma tracks_congr {x y : TreeSpace J} {p q : Path x y} (h : mkP p = mkP q) :
    Tracks p ↔ Tracks q := by
  unfold Tracks
  rw [show mkP (p.map covering.continuous) = mkP (q.map covering.continuous) from
      Quotient.sound
        ((Path.Homotopic.Quotient.exact h).map ⟨projection, covering.continuous⟩)]

private lemma tracks_cast {x y x' y' : TreeSpace J} (p : Path x y) (a : x' = x)
    (b : y' = y) : Tracks (p.cast a b) ↔ Tracks p := by subst x'; subst y'; rfl

private lemma tracks_all {x y : TreeSpace J} (p : Path x y) : Tracks p := by
  let U (d : Bool) : TopologicalSpace.Opens (TreeSpace J) :=
    ⟨projection ⁻¹' zone d, (opZone d).preimage covering.continuous⟩
  have cov : TopologicalSpace.IsOpenCover U := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique; intro x _; apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨_, (core J).mem_baseSet_at (projection x)⟩
  obtain ⟨N, hN, hs⟩ := exists_uniformGrid_subordinate U cov p
  let t := unitInterval.uniformGrid N
  have step (k : ℕ) : Tracks (p.subpath (t k) (t (k + 1))) := by
    obtain ⟨d, hd⟩ := hs k
    exact small_tracks d _ (fun u ↦ hd (mem_range_self u))
  have work (k : ℕ) : Tracks (p.subpath (t 0) (t (k + 1))) := by
    induction k with
    | zero => exact step 0
    | succ k ih =>
      apply (tracks_congr _).mp (tracks_trans ih (step (k + 1)))
      rw [Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.mk_subpath_trans_mk_subpath ..
  have H := work (N - 1)
  rw [show t 0 = 0 from unitInterval.uniformGrid_zero _,
    show t (N - 1 + 1) = 1 from unitInterval.uniformGrid_top hN (by omega),
    Path.subpath_zero_one] at H
  exact (tracks_cast ..).mp H

private lemma reached (g : G J) : ∀ h : G J, Joined (node false h) (node false (h * g)) := by
  induction g using FreeGroup.induction_on with
  | one => intro h; simpa only [mul_one] using Joined.refl (node false h)
  | of j =>
    intro h
    let k := h * FreeGroup.of j
    have e : k * tag (refPoint : A J) = k := mul_one k
    exact
      ⟨(upPath h (.inr j)).trans
          (((upPath k refPoint).cast rfl (congrArg (node true) e.symm)).symm)⟩
  | inv_of j ih => intro h; have H := ih (h * (FreeGroup.of j)⁻¹); simpa using H.symm
  | mul g k ih ik => intro h; simpa only [mul_assoc] using (ih h).trans (ik (h * g))

private lemma described (x : TreeSpace J) : ∃ g z t, meridian g z t = x := by
  obtain ⟨⟨z, t⟩, ht⟩ := qraw.surjective (projection x); by_cases h : t.val < 1
  · have m : projection x ∈ zone false := ht ▸ h
    refine ⟨_, z, t, (left_mer (chart false x).2 z t h).trans ?_⟩; rw [ht]
    exact plant_chart _ _ m
  · have lo : 0 < t.val := by linarith [t.2.2]
    have m : projection x ∈ zone true := ht ▸ lo
    refine ⟨_, z, t, (right_mer ((chart true x).2 * (tag z)⁻¹) z t lo).trans ?_⟩
    rw [inv_mul_cancel_right, ht]; exact plant_chart _ _ m

instance treePathConnected : PathConnectedSpace (TreeSpace J) := by
  have conn (x : TreeSpace J) : Joined (node false (1 : G J)) x := by
    obtain ⟨g, z, t, rfl⟩ := described x
    have H : Joined (node false (1 : G J)) (node false g) := by simpa using reached g 1
    exact H.trans ⟨((upPath g z).subpath 0 t).cast (mer_zero g z).symm rfl⟩
  exact ⟨⟨node false (1 : G J)⟩, fun x y ↦ (conn x).symm.trans (conn y)⟩

instance treeSimplyConnected : SimplyConnectedSpace (TreeSpace J) := by
  rw [simply_connected_iff_loops_nullhomotopic]; refine ⟨inferInstance, ?_⟩; intro x p
  apply Path.Homotopic.Quotient.exact; apply covering.injective_path_homotopic_map x x
  change mkP (p.map covering.continuous) = Path.Homotopic.Quotient.refl (projection x)
  have H := tracks_all p; unfold Tracks at H
  have eq := congrArg (fun c ↦ (potential x).symm.trans c) H
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at eq
  exact eq

/-! ## The sheets of the sphere and the lifts of the connectors -/
private def sphereRaw (p : S₁ × I) : B J :=
  raw (.inl p.1, p.2)

private def upSphereRaw (g : G J) : C(S₁ × I, TreeSpace J) :=
  ⟨fun p ↦ meridian g (.inl p.1) p.2,
    (contMer g).comp ((continuous_inl.comp continuous_fst).prodMk continuous_snd)⟩

private lemma sphere_factors_up (g : G J) (p q : S₁ × I)
    (eq : sphereSuspensionQuotientMap 1 p = sphereSuspensionQuotientMap 1 q) :
    upSphereRaw g p = upSphereRaw g q := by
  obtain ⟨et, h⟩ := sphereSuspensionQuotientMap_eq 1 _ _ eq
  change meridian _ _ _ = meridian _ _ _
  rcases h with h | h | h
  · rw [← et, h, mer_zero, mer_zero]
  · rw [← et, h, mer_one, mer_one]; rfl
  · rw [h, et]

def sphere (g : G J) : C(S₂, TreeSpace J) :=
  (sphereSuspensionQuotientMap_isQuotientMap 1).lift (upSphereRaw g) (sphere_factors_up g)

lemma sphere_at (g : G J) (z : S₁) (t : I) :
    sphere g (sphereSuspensionQuotientMap 1 (z, t)) = meridian g (.inl z) t :=
  DFunLike.congr_fun
    ((sphereSuspensionQuotientMap_isQuotientMap 1).lift_comp (upSphereRaw g)
      (sphere_factors_up g))
    (z, t)

lemma sphere_south (g : G J) : sphere g (southPt 2) = node false g := by
  rw [← sphereSuspensionQuotientMap_zero 1 (southPt 1), sphere_at, mer_zero]

lemma sphere_north (g : G J) : sphere g (northPt 2) = node true g := by
  rw [← sphereSuspensionQuotientMap_one 1 (southPt 1), sphere_at, mer_one]
  exact congrArg (node true) (mul_one g)

def connector (g : G J) (j : J) :
    Path (sphere g (southPt 2)) (sphere (g * FreeGroup.of j) (northPt 2)) :=
  (upPath g (.inr j)).cast (sphere_south g) (sphere_north _)

lemma connector_at (g : G J) (j : J) (t : I) : connector g j t = meridian g (.inr j) t := by
  rfl

/-- **Every point of the universal covering model lies on a lifted sphere or a connector.**

Attach a family of intervals between the south and north poles of a two-sphere and label them
by a discrete set $J$. In the covering model, each word $g$ of the free group on $J$ indexes a
lifted sphere. Every point of the total space lies on one of these spheres or on an interval
from the south pole of sphere $g$ to the north pole of sphere $ga_j$, where $a_j$ is the
generator for $j\in J$.

Source: Derived here for the covering constructions posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 4, printed p. 79. -/
lemma pieces (x : TreeSpace J) : (∃ g z, sphere g z = x) ∨ ∃ g j t, connector g j t = x := by
  obtain ⟨g, z, t, rfl⟩ := described x
  cases z with
  | inl z => exact Or.inl ⟨g, _, sphere_at g z t⟩
  | inr j => exact Or.inr ⟨g, j, t, rfl⟩

private lemma chart_sphere (d : Bool) (g : G J) (p : S₁ × I)
    (h : sphereRaw (J := J) p ∈ zone d) :
    (chart d (sphere g (sphereSuspensionQuotientMap 1 p))).2 = g := by
  obtain ⟨z, t⟩ := p; rw [sphere_at]; cases d
  · rw [left_mer g (.inl z) t h]
    exact congrArg Prod.snd (coordinates false false (raw (.inl z, t), g) h h)
  · rw [right_mer g (.inl z) t h, show g * tag (.inl z) = g from mul_one _]
    exact congrArg Prod.snd (coordinates true true (raw (.inl z, t), g) h h)

/-- **Distinct word labels give disjoint copies of the sphere in the covering space.**

In the covering model of a two-sphere with intervals attached between its poles, let $S_g(x)$
be the point with sphere coordinate $x$ in the copy indexed by the free group element $g$.
Then $S_g(x)=S_h(y)$ if and only if $g=h$ and $x=y$. In particular, attaching an interval does
not identify its endpoints with each other.

Source: Derived here for the covering constructions posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 4, printed p. 79. -/
lemma separated_spheres (g h : G J) (x y : S₂) : sphere g x = sphere h y ↔ g = h ∧ x = y := by
  refine ⟨?_, fun ⟨e, t⟩ ↦ e ▸ t ▸ rfl⟩; intro e
  obtain ⟨⟨z, t⟩, rfl⟩ := (sphereSuspensionQuotientMap_isQuotientMap 1).surjective x
  obtain ⟨⟨w, u⟩, rfl⟩ := (sphereSuspensionQuotientMap_isQuotientMap 1).surjective y
  have heq := congrArg projection e; rw [sphere_at, sphere_at, mer_over, mer_over] at heq
  let d := (core J).indexAt (raw (.inl z, t))
  have hd : raw (.inl z, t) ∈ zone d := (core J).mem_baseSet_at _
  have hu : raw (J := J) (.inl w, u) ∈ zone d := by rw [← heq]; exact hd
  refine
    ⟨(chart_sphere d g (z, t) hd).symm.trans
        ((congrArg (fun v ↦ (chart d v).2) e).trans (chart_sphere d h (w, u) hu)),
      ?_⟩
  rcases (eq_raw _ _).mp heq with eq | ⟨t0, u0⟩ | ⟨t1, u1⟩
  · exact
      congrArg (sphereSuspensionQuotientMap 1)
        (Prod.ext (Sum.inl.inj (congrArg Prod.fst eq))
          (congrArg (fun p : A J × I ↦ p.2) eq))
  · change t = 0 at t0; change u = 0 at u0; rw [t0, u0]; simp
  · change t = 1 at t1; change u = 1 at u1; rw [t1, u1]; simp

private def deckMove (k : G J) (x : TreeSpace J) : TreeSpace J :=
  ⟨projection x, k * (show G J from x.2)⟩

private lemma chart_move (k : G J) (d : Bool) (x : TreeSpace J) :
    chart d (deckMove k x) = (projection x, k * (chart d x).2) := by
  refine Prod.ext ?_ ?_
  · rfl
  · change
      change ((core J).indexAt x.1) d x.1 (k * (show G J from x.2)) =
        k * change _ _ _ (show G J from x.2)
    unfold change
    split_ifs <;>
      first
      | rfl
      | exact mul_assoc k (show G J from x.2) _

private lemma move_cont (k : G J) : Continuous (deckMove k) := by
  apply continuous_iff_continuousAt.mpr; intro x; let d := (core J).indexAt (projection x)
  have m : projection x ∈ zone d := (core J).mem_baseSet_at _
  have nh : projection ⁻¹' zone d ∈ 𝓝 x :=
    ((opZone d).preimage covering.continuous).mem_nhds m
  have c :=
    ((plant_cont d).continuousAt (x := (projection x, k * (chart d x).2))
          (prod_mem_nhds ((opZone d).mem_nhds m) Filter.univ_mem)).comp
      (x := x)
      (covering.continuous.continuousAt.prodMk
        (continuousAt_const.mul
          (continuous_snd.continuousAt.comp ((chart_cont d).continuousAt nh))))
  apply c.congr_of_eventuallyEq; filter_upwards [nh] with v hv
  exact (plant_chart d (deckMove k v) hv).symm.trans (congrArg (plant d) (chart_move k d v))

def translate (k : G J) : deck (projection (J := J)) :=
  ⟨{ toFun := deckMove k, invFun := deckMove k⁻¹,
      left_inv := by
        rintro ⟨x, g⟩
        change (⟨x, k⁻¹ * (k * (show G J from g))⟩ : TreeSpace J) = _
        rw [inv_mul_cancel_left],
      right_inv := by
        rintro ⟨x, g⟩
        change (⟨x, k * (k⁻¹ * (show G J from g))⟩ : TreeSpace J) = _
        rw [mul_inv_cancel_left],
      continuous_toFun := move_cont k, continuous_invFun := move_cont k⁻¹ },
    rfl⟩

private lemma translate_plant (k g : G J) (d : Bool) (x : B J) (m : x ∈ zone d) :
    translate k • plant d (x, g) = plant d (x, k * g) := by
  change deckMove k (plant d (x, g)) = _
  rw [← plant_chart d (deckMove k (plant d (x, g))) m, chart_move, coordinates d d _ m m]
  simp [change]; rfl

lemma translate_meridian (k g : G J) (z : A J) (t : I) :
    translate k • meridian g z t = meridian (k * g) z t := by
  by_cases h : t.val < 1
  · rw [left_mer _ _ _ h, left_mer _ _ _ h, translate_plant _ _ _ _ h]
  · have lo : 0 < t.val := by linarith [t.2.2]
    rw [right_mer _ _ _ lo, right_mer _ _ _ lo, translate_plant _ _ _ _ lo, mul_assoc]

/-- **Deck translations act on sphere labels by left multiplication and fix sphere coordinates.**

In the covering model of a two-sphere with a discrete family of oriented intervals between its
poles, index the lifted spheres by the free group on the intervals. The deck transformation
corresponding to the group element $k$ sends the point with sphere label $g$ and sphere
coordinate $x$ to the point with label $kg$ and the same coordinate $x$.

Source: Derived here for the covering constructions posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 4, printed p. 79. -/
lemma translate_sphere (k g : G J) (x : S₂) : translate k • sphere g x = sphere (k * g) x := by
  obtain ⟨⟨z, t⟩, rfl⟩ := (sphereSuspensionQuotientMap_isQuotientMap 1).surjective x
  rw [sphere_at, sphere_at, translate_meridian]

def deckEquiv : G J ≃* deck (projection (J := J)) := by
  let f : G J →* deck (projection (J := J)) :=
    { toFun := translate,
      map_one' := by
        apply Subtype.ext; apply Homeomorph.ext; rintro ⟨x, g⟩
        exact congrArg (fun w : G J ↦ (⟨x, w⟩ : TreeSpace J)) (one_mul (show G J from g)),
      map_mul' := by
        intro a b; apply Subtype.ext; apply Homeomorph.ext; rintro ⟨x, g⟩
        exact
          congrArg (fun w : G J ↦ (⟨x, w⟩ : TreeSpace J))
            (mul_assoc a b (show G J from g)) }
  apply MulEquiv.ofBijective f; constructor
  · intro a b e
    have h :=
      congrArg (fun T : deck (projection (J := J)) ↦ T • sphere (1 : G J) (southPt 2)) e
    change translate a • _ = translate b • _ at h
    rw [translate_sphere, translate_sphere, mul_one, mul_one] at h
    exact ((separated_spheres ..).mp h).1
  · intro D; let o := sphere (1 : G J) (southPt 2)
    let k : G J := (show G J from (D • o).2) * (show G J from o.2)⁻¹
    refine ⟨k, covering.deck_eq_of_smul_eq (e := o) ?_⟩
    have h := deck.proj_smul D o
    cases eq : D • o with
    | mk x g =>
      rw [eq] at h; change x = projection o at h; subst x
      change (⟨_, k * (show G J from o.2)⟩ : TreeSpace J) = _; dsimp only [k]; rw [eq]
      change
        (⟨_, (show G J from g) * (show G J from o.2)⁻¹ * (show G J from o.2)⟩ :
            TreeSpace J) =
          _
      rw [inv_mul_cancel_right]

/-! ## Realization over the prescribed geometric union -/

variable {X : Type} [TopologicalSpace X] [T2Space X]
private structure Attachment (J X : Type) [TopologicalSpace X] where
  body : C(S₂, X)
  side : J → C(I, X)
  faithful : Injective body
  start : ∀ j, side j 0 = body (southPt 2)
  finish : ∀ j, side j 1 = body (northPt 2)
  side_eq : ∀ j k t u, side j t = side k u → t = u ∧ (t = 0 ∨ t = 1 ∨ j = k)
  meets : ∀ j t z, body z = side j t → z = southPt 2 ∨ z = northPt 2

private def shape (D : Attachment J X) :=
  range D.body ∪ ⋃ j, range (D.side j)

private def faceMap (D : Attachment J X) : C(A J × I, X) where
  toFun
    p :=
    Sum.elim (fun z ↦ D.body (sphereSuspensionQuotientMap 1 (z, p.2)))
      (fun j ↦ D.side j p.2) p.1
  continuous_toFun := by
    have k : Continuous (fun v : J × I ↦ D.side v.1 v.2) :=
      continuous_prod_of_discrete_left.mpr fun j ↦ (D.side j).continuous
    apply
      (((D.body.continuous.comp (sphereSuspensionQuotientMap 1).continuous).sumElim k).comp
          Homeomorph.sumProdDistrib.continuous).congr
    rintro ⟨z, t⟩; cases z <;> rfl

omit [T2Space X] in
private lemma face_end (D : Attachment J X) (z : A J) (d : Bool) :
    faceMap D (z, endTime d) = D.body (if d then northPt 2 else southPt 2) := by
  cases d <;> cases z <;> simp [faceMap, endTime, D.start, D.finish]

omit [T2Space X] in
private lemma face_eq (D : Attachment J X) (p q : A J × I) :
    raw p = raw q ↔ faceMap D p = faceMap D q := by
  rw [eq_raw]; constructor
  · rintro (rfl | ⟨e, v⟩ | ⟨e, v⟩)
    · rfl
    · obtain ⟨z, t⟩ := p; obtain ⟨w, u⟩ := q; change t = 0 at e; change u = 0 at v; subst t
      subst u; exact (face_end D z false).trans (face_end D w false).symm
    · obtain ⟨z, t⟩ := p; obtain ⟨w, u⟩ := q; change t = 1 at e; change u = 1 at v; subst t
      subst u; exact (face_end D z true).trans (face_end D w true).symm
  · let Good (p q : A J × I) : Prop := p = q ∨ p.2 = 0 ∧ q.2 = 0 ∨ p.2 = 1 ∧ q.2 = 1
    have same {z w : A J} {t u : I} (et : t = u) (h : t = 0 ∨ t = 1 ∨ z = w) :
      Good (z, t) (w, u) := by
      subst u; rcases h with h | h | h
      · exact Or.inr (Or.inl ⟨h, h⟩)
      · exact Or.inr (Or.inr ⟨h, h⟩)
      · exact Or.inl (Prod.ext h rfl)
    have cross (z : S₁) (j : J) (t u : I)
      (e : D.body (sphereSuspensionQuotientMap 1 (z, t)) = D.side j u) :
      Good (.inl z, t) (.inr j, u) := by
      rcases D.meets j u _ e with eq | eq
      · have h : t = 0 :=
          (sphereSuspensionQuotientMap_eq 1 _ (z, 0)
              (eq.trans (sphereSuspensionQuotientMap_zero 1 z).symm)).1
        exact
          Or.inr
            (Or.inl
              ⟨h,
                (D.side_eq j j _ _
                    ((e.symm.trans (congrArg D.body eq)).trans (D.start j).symm)).1⟩)
      · have h : t = 1 :=
          (sphereSuspensionQuotientMap_eq 1 _ (z, 1)
              (eq.trans (sphereSuspensionQuotientMap_one 1 z).symm)).1
        exact
          Or.inr
            (Or.inr
              ⟨h,
                (D.side_eq j j _ _
                    ((e.symm.trans (congrArg D.body eq)).trans (D.finish j).symm)).1⟩)
    obtain ⟨z, t⟩ := p; obtain ⟨w, u⟩ := q
    cases z with
    | inl z =>
      cases w with
      | inl w =>
        intro e
        obtain ⟨et, h⟩ := sphereSuspensionQuotientMap_eq 1 (z, t) (w, u) (D.faithful e)
        exact same et (h.imp_right (fun k ↦ k.imp_right (congrArg Sum.inl)))
      | inr j => exact cross z j t u
    | inr i =>
      cases w with
      | inl w =>
        intro e; rcases cross w i u t e.symm with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      | inr j =>
        intro e; obtain ⟨et, h⟩ := D.side_eq i j t u e
        exact same et (h.imp_right fun k ↦ k.imp_right (congrArg Sum.inr))

omit [T2Space X] in
private lemma face_range (D : Attachment J X) : range (faceMap D) = shape D := by
  ext y; constructor
  · rintro ⟨⟨z, t⟩, rfl⟩
    cases z with
    | inl z => exact Or.inl ⟨_, rfl⟩
    | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, t, rfl⟩)
  · rintro (⟨z, rfl⟩ | h)
    · obtain ⟨⟨w, t⟩, rfl⟩ := (sphereSuspensionQuotientMap_isQuotientMap 1).surjective z
      exact ⟨(.inl w, t), rfl⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.mp h; exact ⟨(.inr j, t), rfl⟩

private def geom [Finite J] (D : Attachment J X) : B J ≃ₜ shape D := by
  let Q : C(A J × I, B J) := ⟨raw, qraw.continuous⟩
  let F : C(A J × I, shape D) :=
    ⟨fun p ↦ ⟨faceMap D p, face_range D ▸ mem_range_self p⟩,
      (faceMap D).continuous.subtype_mk _⟩
  have sur : Surjective F := by
    intro y; have m : y.val ∈ range (faceMap D) := by rw [face_range D]; exact y.property
    obtain ⟨p, e⟩ := m; exact ⟨p, Subtype.ext e⟩
  have qr : IsQuotientMap F := F.continuous.isClosedMap.isQuotientMap F.continuous sur
  have eq (p q : A J × I) : Setoid.ker Q p q ↔ Setoid.ker F p q :=
    (face_eq D p q).trans
      (show (faceMap D p = faceMap D q) ↔ F p = F q from
        ⟨fun e ↦ Subtype.ext e, congrArg Subtype.val⟩)
  exact
    ((show IsQuotientMap Q from qraw).homeomorph.symm.trans
          (Homeomorph.Quotient.congrRight eq)).trans
      qr.homeomorph

private lemma geom_at [Finite J] (D : Attachment J X) (p : A J × I) :
    (geom D (raw p)).val = faceMap D p := by
  unfold geom
  dsimp only [Homeomorph.trans_apply]
  rw [show qraw.homeomorph.symm (raw p) = Quotient.mk _ p from
      qraw.homeomorph.symm_apply_eq.mpr rfl]
  rfl

-- Stereographic coordinates centred at each first mark send it to infinity. An affine
-- homeomorphism of the finite hyperplanes can then match the two remaining marks.
open OnePoint Submodule in
private lemma repoint {n : ℕ}
    (a b c d : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (ab : a ≠ b)
    (cd : c ≠ d) : ∃ H : _ ≃ₜ _, H a = c ∧ H b = d := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let F (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    onePointHyperplaneHomeoUnitSphere (mem_sphere_zero_iff_norm.mp v.property)
  have poleF (v) : F v ∞ = v := OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty ..
  obtain ⟨u, hu⟩ :=
    OnePoint.ne_infty_iff_exists.mp
      (show (F a).symm b ≠ ∞ from fun e ↦
        ab
          ((poleF a).symm.trans ((congrArg (F a) e.symm).trans ((F a).apply_symm_apply _))))
  obtain ⟨w, hw⟩ :=
    OnePoint.ne_infty_iff_exists.mp
      (show (F c).symm d ≠ ∞ from fun e ↦
        cd
          ((poleF c).symm.trans ((congrArg (F c) e.symm).trans ((F c).apply_symm_apply _))))
  have nz (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : v.val ≠ 0 := by
    intro h; have eq := mem_sphere_zero_iff_norm.mp v.property; rw [h, norm_zero] at eq
    norm_num at eq
  let L : (ℝ ∙ a.val)ᗮ ≃L[ℝ] (ℝ ∙ c.val)ᗮ :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
        ((finrank_orthogonal_span_singleton (n := n) (nz a)).trans
          (finrank_orthogonal_span_singleton (n := n) (nz c)).symm)).some
  let T := L.toHomeomorph.trans (Homeomorph.addRight (w - L u))
  let H := ((F a).symm.trans T.onePointCongr).trans (F c)
  refine ⟨H, ?_, ?_⟩
  · change F c (T.onePointCongr ((F a).symm a)) = c
    rw [(F a).symm_apply_eq.mpr (poleF a).symm]; exact poleF c
  · change F c (T.onePointCongr ((F a).symm b)) = d; rw [← hu]
    change F c (↑(L u + (w - L u))) = d; rw [add_sub_cancel, hw, (F c).apply_symm_apply]

private def circSide (f : C(S₁, X)) (b : Bool) : C(I, X) :=
  f.comp
    ((sphereSuspensionQuotientMap 0).comp
      ((ContinuousMap.const I (metricSphereZeroHomeoBool.symm b)).prodMk
        (ContinuousMap.id I)))

private def meeting (f : C(S₂, X)) (k : C(S₁, X)) (fi : Injective f) (ki : Injective k)
    (a b : X) (ne : a ≠ b) (eq : range f ∩ range k = { a, b }) :
    { D : Attachment Bool X //
      shape D = range f ∪ range k ∧
        D.body (southPt 2) = a ∧
          D.body (northPt 2) = b ∧
            (⋃ j, range (D.side j)) = range k ∧ range D.body = range f } := by
  have ha : a ∈ range f ∩ range k := eq ▸ Or.inl rfl
  have hb : b ∈ range f ∩ range k := eq ▸ Or.inr rfl
  choose x hx using ha.1; choose u hu using ha.2; choose y hy using hb.1
  choose v hv using hb.2
  have dataH :=
    repoint (southPt 2) (northPt 2) x y (northPt_ne_southPt 2).symm
      (fun e ↦ ne (hx.symm.trans ((congrArg f e).trans hy)))
  let H := dataH.choose
  have hH : H (southPt 2) = x ∧ H (northPt 2) = y := dataH.choose_spec
  have dataK :=
    repoint (southPt 1) (northPt 1) u v (northPt_ne_southPt 1).symm
      (fun e ↦ ne (hu.symm.trans ((congrArg k e).trans hv)))
  let K := dataK.choose
  have hK : K (southPt 1) = u ∧ K (northPt 1) = v := dataK.choose_spec
  let F := f.comp ⟨H, H.continuous⟩; let Ck := k.comp ⟨K, K.continuous⟩
  have btm : F (southPt 2) = a := (congrArg f hH.1).trans hx
  have top : F (northPt 2) = b := (congrArg f hH.2).trans hy
  have F_inj : Injective F := fi.comp H.injective
  have sideRange : (⋃ j, range (circSide Ck j)) = range k := by
    ext y; constructor
    · intro m; obtain ⟨j, t, rfl⟩ := mem_iUnion.mp m; exact ⟨_, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨⟨z, t⟩, h⟩ :=
        (sphereSuspensionQuotientMap_isQuotientMap 0).surjective (K.symm v)
      apply mem_iUnion.mpr; refine ⟨metricSphereZeroHomeoBool z, t, ?_⟩
      change k (K (sphereSuspensionQuotientMap 0 (_, t))) = k v
      rw [metricSphereZeroHomeoBool.symm_apply_apply]
      exact congrArg k ((congrArg K h).trans (K.apply_symm_apply v))
  refine
    ⟨{ body := F, side := circSide Ck, faithful := F_inj, start := ?_, finish := ?_,
        side_eq := ?_, meets := ?_ },
      ?_, btm, top, ?_, ?_⟩
  · intro j; change k (K (sphereSuspensionQuotientMap 0 (_, 0))) = _
    rw [sphereSuspensionQuotientMap_zero, hK.1, hu, btm]
  · intro j; change k (K (sphereSuspensionQuotientMap 0 (_, 1))) = _
    rw [sphereSuspensionQuotientMap_one, hK.2, hv, top]
  · intro j l t v e
    obtain ⟨et, h⟩ :=
      sphereSuspensionQuotientMap_eq 0 (metricSphereZeroHomeoBool.symm j, t)
        (metricSphereZeroHomeoBool.symm l, v) (K.injective (ki e))
    exact
      ⟨et,
        h.imp_right fun w ↦
          w.imp_right (fun e ↦ metricSphereZeroHomeoBool.symm.injective e)⟩
  · intro j t z heq; have m : F z ∈ range f ∩ range k := ⟨⟨H z, rfl⟩, ⟨_, heq.symm⟩⟩
    rw [eq] at m
    exact m.imp (fun e ↦ F_inj (e.trans btm.symm)) (fun e ↦ F_inj (e.trans top.symm))
  · exact congrArg₂ (fun S T : Set X ↦ S ∪ T) (H.surjective.range_comp f) sideRange
  · exact sideRange
  · exact H.surjective.range_comp f

private lemma geom_sphere [Finite J] (D : Attachment J X) (g : G J) (z : S₂) :
    (geom D (projection (sphere g z))).val = D.body z := by
  obtain ⟨⟨w, t⟩, rfl⟩ := (sphereSuspensionQuotientMap_isQuotientMap 1).surjective z
  rw [sphere_at, mer_over, geom_at]; rfl

private lemma geom_side [Finite J] (D : Attachment J X) (g : G J) (j : J) (t : I) :
    (geom D (projection (connector g j t))).val = D.side j t := by
  rw [connector_at, mer_over, geom_at]; rfl

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
def diameterSet (v : S₂) : Set E₃ :=
  Metric.sphere 0 1 ∪ segment ℝ (-v.val) v.val

private def diameterSide (v : S₂) : C(I, E₃) :=
  ⟨fun t ↦ (2 * t.val - 1) • v.val, by fun_prop⟩

private lemma diam_inj (v : S₂) : Injective (diameterSide v) := by
  have nz : v.val ≠ 0 := by
    intro h; have := mem_sphere_zero_iff_norm.mp v.property
    rw [h, norm_zero] at this; norm_num at this
  intro t u e; have H : 2 * t.val - 1 = 2 * u.val - 1 := (smul_left_injective ℝ nz) e
  apply Subtype.ext; linarith

private def diameter (v : S₂) :
    { D : Attachment Unit E₃ //
      shape D = diameterSet v ∧
        D.body (southPt 2) = -v.val ∧ D.body (northPt 2) = v.val } := by
  let w : S₂ := ⟨-v.val, by simp⟩
  have wv : w ≠ v := by
    intro e; have eq : -v.val = v.val := congrArg Subtype.val e
    have ho : v.val = 0 := by
      ext i
      have h : -(v.val i) = v.val i := congrArg (fun p : E₃ ↦ p i) eq
      exact (show v.val i = 0 by linarith)
    have h := mem_sphere_zero_iff_norm.mp v.property; rw [ho, norm_zero] at h; norm_num at h
  have hh := repoint (southPt 2) (northPt 2) w v (northPt_ne_southPt 2).symm wv
  let H := hh.choose
  let F : C(S₂, E₃) := (ContinuousMap.subtypeVal _).comp ⟨H, H.continuous⟩
  have bo : F (southPt 2) = -v.val := congrArg Subtype.val hh.choose_spec.1
  have topVal : F (northPt 2) = v.val := congrArg Subtype.val hh.choose_spec.2
  have st : diameterSide v 0 = -v.val := by simp [diameterSide]
  have ft : diameterSide v 1 = v.val := by norm_num [diameterSide]
  refine
    ⟨{ body := F, side := fun _ ↦ diameterSide v,
        faithful := Subtype.val_injective.comp H.injective,
        start := fun _ ↦ st.trans bo.symm, finish := fun _ ↦ ft.trans topVal.symm,
        side_eq := fun i j t u e ↦ ⟨diam_inj v e, Or.inr (Or.inr (Subsingleton.elim i j))⟩,
        meets := ?_ },
      ?_, bo, topVal⟩
  · intro _ t z e; have hn : ‖F z‖ = 1 := mem_sphere_zero_iff_norm.mp (H z).property
    rw [e] at hn; change ‖(2 * t.val - 1) • v.val‖ = 1 at hn
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp v.property, mul_one] at hn
    rcases abs_eq_abs.mp (show |2 * t.val - 1| = |(1 : ℝ)| by simpa using hn) with h | h
    · have t1 : t = 1 := Subtype.ext (show t.val = 1 by linarith); right; apply H.injective
      apply Subtype.ext; exact e.trans ((t1 ▸ ft).trans topVal.symm)
    · have t0 : t = 0 := Subtype.ext (show t.val = 0 by linarith); left; apply H.injective
      apply Subtype.ext; exact e.trans ((t0 ▸ st).trans bo.symm)
  · change range F ∪ ⋃ _j : Unit, range (diameterSide v) = diameterSet v
    have fr : range F = Metric.sphere 0 1 :=
      (H.surjective.range_comp (Subtype.val : S₂ → E₃)).trans Subtype.range_coe
    rw [fr, Set.iUnion_const, diameterSet]; apply congrArg (Metric.sphere 0 1 ∪ ·)
    rw [segment_eq_image]; ext x
    have val (a : ℝ) : (1 - a) • (-v.val) + a • v.val = (2 * a - 1) • v.val := by
      rw [smul_neg, ← neg_smul, ← add_smul]; congr 1; ring
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t.val, t.property, val _⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (val _).symm⟩

def diameterBase (v : S₂) : B Unit ≃ₜ diameterSet v :=
  (geom (diameter v).val).trans (Homeomorph.setCongr (diameter v).property.1)

def diameterCover (v : S₂) :=
  (diameterBase v) ∘ (projection (J := Unit))

/-- **A line of two-spheres universally covers the unit sphere together with a diameter.**

In Euclidean three-space let $v$ be any unit vector. The union of the unit two-sphere with the
full line segment from $-v$ to $v$ has a simply connected covering space. It consists of a
sphere for each integer $m$ and a lifted diameter joining the first marked point of sphere $m$
to the second marked point of sphere $m+1$. These points project to $-v$ and $v$,
respectively.

Source: Both covering constructions are posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 4, printed p. 79. The marked parametrizations are derived here. -/
theorem diameter_universal (v : S₂) :
    IsCoveringMap (diameterCover v) ∧
      Surjective (diameterCover v) ∧ SimplyConnectedSpace (TreeSpace Unit) :=
  ⟨covering.homeomorph_comp _,
    (diameterBase v).surjective.comp (fun x ↦ ⟨⟨x, (1 : G Unit)⟩, rfl⟩), inferInstance⟩

/-- **A lifted diameter has its original affine parametrization on every sheet.**

Let $v$ be a unit vector in Euclidean three-space, and take the union of the unit two-sphere
and the segment $[-v,v]$. At parameter $0\leq t\leq 1$, the lift of the oriented diameter from
any starting sphere in the universal cover projects to $(2t-1)v$.

Source: Derived here for the covering constructions posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 4, printed p. 79. -/
lemma diameter_edge (v : S₂) (g : G Unit) (t : I) :
    (diameterCover v (connector g () t)).val = (2 * t.val - 1) • v.val :=
  geom_side (diameter v).val g () t

lemma diameter_poles (v : S₂) (g : G Unit) :
    (diameterCover v (sphere g (southPt 2))).val = -v.val ∧
      (diameterCover v (sphere g (northPt 2))).val = v.val :=
  ⟨(geom_sphere (diameter v).val g _).trans (diameter v).property.2.1,
    (geom_sphere (diameter v).val g _).trans (diameter v).property.2.2⟩

variable (f : C(S₂, X)) (k : C(S₁, X)) (fi : Injective f) (ki : Injective k)
  (a b : X) (ne : a ≠ b) (eq : range f ∩ range k = {a, b})
def circleBase : B Bool ≃ₜ Set.Elem (range f ∪ range k) :=
  let D := meeting f k fi ki a b ne eq
  (geom D.val).trans (Homeomorph.setCongr D.property.1)

def circleCover :=
  circleBase f k fi ki a b ne eq ∘ (projection (J := Bool))

/-- **A tree of two-spheres universally covers a sphere and circle meeting in two points.**

Let a two-sphere and a circle be embedded in a Hausdorff space with precisely two distinct
common points $a,b$. Their union has a simply connected covering by spheres indexed by the
free group on two letters. From the first mark of sphere $g$, the two lifts of the circle arcs
end at the second marks of spheres $gu$ and $gv$, for the two generators $u,v$. The marks
project to $a,b$ in that order; no assumption that they are antipodal is required.

Source: Both covering constructions are posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 4, printed p. 79. The marked parametrizations are derived here. -/
theorem circle_universal :
    IsCoveringMap (circleCover f k fi ki a b ne eq) ∧
      Surjective (circleCover f k fi ki a b ne eq) ∧
        SimplyConnectedSpace (TreeSpace Bool) :=
  ⟨covering.homeomorph_comp _,
    (circleBase f k fi ki a b ne eq).surjective.comp (fun x ↦ ⟨⟨x, (1 : G Bool)⟩, rfl⟩),
    inferInstance⟩

lemma circle_poles (g : G Bool) :
    (circleCover f k fi ki a b ne eq (sphere g (southPt 2))).val = a ∧
      (circleCover f k fi ki a b ne eq (sphere g (northPt 2))).val = b := by
  let D := meeting f k fi ki a b ne eq
  exact
    ⟨(geom_sphere D.val g _).trans D.property.2.1,
      (geom_sphere D.val g _).trans D.property.2.2.1⟩

lemma circle_arcs (g : G Bool) :
    range (fun t ↦ (circleCover f k fi ki a b ne eq (connector g false t)).val) ∪
        range (fun t ↦ (circleCover f k fi ki a b ne eq (connector g true t)).val) =
      range k := by
  let D := meeting f k fi ki a b ne eq
  have edge (j : Bool) (t : I) :
    (circleCover f k fi ki a b ne eq (connector g j t)).val = D.val.side j t :=
    geom_side D.val g j t
  simp only [edge]; apply Eq.trans _ D.property.2.2.2.1; ext y
  exact
    (mem_union _ _ _).trans
      ((show
            (∃ j : Bool, y ∈ range (D.val.side j)) ↔
              y ∈ range (D.val.side false) ∨ y ∈ range (D.val.side true)
            from Bool.exists_bool).symm.trans
        mem_iUnion.symm)

lemma meridian_eq (g h : G J) (z w : A J) (t u : I) :
    meridian g z t = meridian h w u ↔
      t = u ∧ ((t = 0 ∧ g = h) ∨ (t = 1 ∧ g * tag z = h * tag w) ∨ (z = w ∧ g = h)) := by
  constructor
  · intro e; have he := congrArg projection e; rw [mer_over, mer_over] at he
    have et : t = u := congrArg (height (J := J)) he; subst u; refine ⟨rfl, ?_⟩
    by_cases e0 : t = 0
    · subst t; left; refine ⟨rfl, ?_⟩; rw [mer_zero, mer_zero] at e
      have h0 := congrArg (fun v : TreeSpace J ↦ (chart false v).2) e
      change
        (chart false (plant false (pole false, g))).2 =
          (chart false (plant false (pole false, h))).2 at h0
      rw [coordinates false false _ (pole_zone _) (pole_zone _),
        coordinates false false _ (pole_zone _) (pole_zone _)] at h0
      exact h0
    by_cases e1 : t = 1
    · subst t; right; left; refine ⟨rfl, ?_⟩; rw [mer_one, mer_one] at e
      have h1 := congrArg (fun v : TreeSpace J ↦ (chart true v).2) e
      change
        (chart true (plant true (pole true, g * tag z))).2 =
          (chart true (plant true (pole true, h * tag w))).2 at h1
      rw [coordinates true true _ (pole_zone _) (pole_zone _),
        coordinates true true _ (pole_zone _) (pole_zone _)] at h1
      exact h1
    right; right; rcases (eq_raw _ _).mp he with E | ⟨o, _⟩ | ⟨o, _⟩
    · have zw : z = w := congrArg Prod.fst E; subst w; refine ⟨rfl, ?_⟩
      have ht : t.val < 1 := lt_of_le_of_ne t.2.2 (fun e ↦ e1 (Subtype.ext e))
      rw [left_mer _ _ _ ht, left_mer _ _ _ ht] at e
      have H := congrArg (fun v : TreeSpace J ↦ (chart false v).2) e
      change
        (chart false (plant false (raw (z, t), g))).2 =
          (chart false (plant false (raw (z, t), h))).2 at H
      rw [coordinates false false (raw (z, t), g) ht ht,
        coordinates false false (raw (z, t), h) ht ht] at H
      exact H
    · exact (e0 o).elim
    · exact (e1 o).elim
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, e⟩ | ⟨rfl, rfl⟩⟩
    · simp only [mer_zero]
    · simp only [mer_one, e]
    · rfl

-- Incidence uses the actual lifted connector endpoint. Compare with the native Cayley graph
-- only after reading both labels off the embedded spheres.
def incidence (J : Type) [TopologicalSpace J] [DiscreteTopology J] : SimpleGraph (G J) :=
  SimpleGraph.fromRel fun g h ↦ ∃ j : J, connector g j 1 = sphere h (northPt 2)

private lemma target_label (g h : G J) (j : J) :
    connector g j 1 = sphere h (northPt 2) ↔ g * FreeGroup.of j = h := by
  rw [(connector g j).target, separated_spheres]; simp

omit [TopologicalSpace J] [DiscreteTopology J] in
private lemma letters_move (g : G J) (j : J) : g * FreeGroup.of j ≠ g := by
  intro h
  have e : FreeGroup.of j = 1 := mul_left_cancel (h.trans (mul_one g).symm)
  let length := FreeGroup.lift (fun _ : J ↦ Multiplicative.ofAdd (1 : ℤ))
  have v := congrArg length e
  simpa [length] using congrArg Multiplicative.toAdd v

lemma adjacent (g h : G J) : (incidence J).Adj g h ↔
    ∃ j : J, g * FreeGroup.of j = h ∨ h * FreeGroup.of j = g := by
  rw [incidence, SimpleGraph.fromRel_adj]; simp only [target_label]
  constructor
  · rintro ⟨_, ⟨j, e⟩ | ⟨j, e⟩⟩
    · exact ⟨j, Or.inl e⟩
    · exact ⟨j, Or.inr e⟩
  · rintro ⟨j, e | e⟩
    · exact ⟨fun eq ↦ letters_move g j (e.trans eq.symm), Or.inl ⟨j, e⟩⟩
    · exact ⟨fun eq ↦ letters_move h j (e.trans eq), Or.inr ⟨j, e⟩⟩

/-- **The connector incidence graph on sphere labels is a free Cayley tree.**

For a two-sphere with connectors between the two poles indexed by a discrete set $J$, the
vertices of the undirected incidence graph of its covering model are the elements of the free
group on $J$. Two labels are adjacent when one is the other multiplied on the right by a
generator. This graph is a tree; its vertices index whole spheres, not just points of the
covering space.

Source: Derived here for the covering constructions posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 4, printed p. 79. -/
lemma incidence_tree (J : Type) [TopologicalSpace J] [DiscreteTopology J] :
    (incidence J).IsTree := by
  have eq : incidence J = SimpleGraph.mulCayley (range (FreeGroup.of : J → G J)) := by
    ext g h; rw [adjacent, SimpleGraph.mulCayley_adj']; constructor
    · rintro ⟨j, H⟩
      have ne : g ≠ h := fun e ↦ by subst h; exact letters_move g j (H.elim id id)
      exact ⟨ne, _, ⟨j, rfl⟩, H.imp_right Eq.symm⟩
    · rintro ⟨_, _, ⟨j, rfl⟩, H⟩; exact ⟨j, H.imp_right Eq.symm⟩
  rw [eq]; exact (FreeGroupBasis.ofFreeGroup J).isTree_mulCayley

lemma line_step (g : G Unit) :
    FreeGroup.equivIntOfUnique (g * FreeGroup.of ()) = FreeGroup.equivIntOfUnique g + 1 := by
  change
    FreeGroup.sum (FreeGroup.map 1 (g * FreeGroup.of ())) =
      FreeGroup.sum (FreeGroup.map 1 g) + 1
  simp

lemma deckEquiv_apply (k : G J) : deckEquiv k = translate k := by rfl

lemma circle_sphere_image (g : G Bool) :
    range (fun z ↦ (circleCover f k fi ki a b ne eq (sphere g z)).val) = range f := by
  let D := meeting f k fi ki a b ne eq
  change range (fun z ↦ (geom D.val (projection (sphere g z))).val) = range f
  simp only [geom_sphere]; exact D.property.2.2.2.2

lemma diameter_sphere_image (v : S₂) (g : G Unit) :
    range (fun z ↦ (diameterCover v (sphere g z)).val) = Metric.sphere 0 1 := by
  change range (fun z ↦ (geom (diameter v).val (projection (sphere g z))).val) = _
  simp only [geom_sphere]; unfold diameter; dsimp only
  exact
    ((_ : S₂ ≃ₜ S₂).surjective.range_comp (Subtype.val : S₂ → E₃)).trans Subtype.range_coe

private def squeezeCircle (z : A J) : S₁ :=
  Sum.elim id (fun _ ↦ southPt 1) z

private def backMap : C(A J × I, S₂) :=
  (sphereSuspensionQuotientMap 1).comp
    ⟨fun p ↦ (squeezeCircle p.1, p.2),
      ((continuous_id.sumElim continuous_const).comp continuous_fst).prodMk continuous_snd⟩

omit [DiscreteTopology J] in
private lemma back_factors : FactorsThrough (backMap (J := J)) raw := by
  intro p q e; rcases (eq_raw _ _).mp e with rfl | ⟨p0, q0⟩ | ⟨p1, q1⟩
  · rfl
  · change sphereSuspensionQuotientMap 1 (_, p.2) = sphereSuspensionQuotientMap 1 (_, q.2)
    rw [p0, q0]; simp
  · change sphereSuspensionQuotientMap 1 (_, p.2) = sphereSuspensionQuotientMap 1 (_, q.2)
    rw [p1, q1]; simp

private def retractSphere : C(B J, S₂) :=
  (show IsQuotientMap (⟨raw, qraw.continuous⟩ : C(A J × I, B J)) from qraw).lift backMap
    back_factors

omit [DiscreteTopology J] in
private lemma retract_at_sphere (z : S₁) (t : I) :
    retractSphere (raw (J := J) (.inl z, t)) = sphereSuspensionQuotientMap 1 (z, t) := by
  let Q : C(A J × I, B J) := ⟨raw, qraw.continuous⟩
  have eq : retractSphere.comp Q = backMap :=
    (show IsQuotientMap Q from qraw).lift_comp backMap back_factors
  have ev := DFunLike.congr_fun eq ((Sum.inl z, t) : A J × I)
  change retractSphere (Q (.inl z, t)) = backMap (J := J) (.inl z, t) at ev
  exact ev

lemma sphere_embedding (g : G J) : IsEmbedding (sphere g) := by
  let R : C(TreeSpace J, S₂) := retractSphere.comp ⟨projection, covering.continuous⟩
  have h : R ∘ sphere g = id := by
    funext x
    obtain ⟨⟨z, t⟩, rfl⟩ := (sphereSuspensionQuotientMap_isQuotientMap 1).surjective x
    change retractSphere (projection (sphere g _)) = sphereSuspensionQuotientMap 1 (z, t)
    rw [sphere_at, mer_over]; exact retract_at_sphere z t
  exact IsEmbedding.of_comp (sphere g).continuous R.continuous (h ▸ IsEmbedding.id)

/-- **The two projected connector arcs coincide only at matching endpoints.**

For an embedded sphere and circle with exactly two common points, orient the two circle arcs
from the first intersection to the second. In the marked universal cover, a point at time $t$
on the lift of arc $i$ and a point at time $u$ on the lift of arc $j$ have the same projection
if and only if $t=u$ and either $i=j$, $t=0$, or $t=1$. The starting sphere labels may be
arbitrary.

Source: Derived here for the covering constructions posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 4, printed p. 79. -/
lemma circle_arc_eq (g h : G Bool) (i j : Bool) (t u : I) :
    circleCover f k fi ki a b ne eq (connector g i t) =
        circleCover f k fi ki a b ne eq (connector h j u) ↔
      t = u ∧ (t = 0 ∨ t = 1 ∨ i = j) := by
  let D := meeting f k fi ki a b ne eq
  have e (v : G Bool) (l : Bool) (w : I) :
    (circleCover f k fi ki a b ne eq (connector v l w)).val = D.val.side l w :=
    geom_side D.val v l w
  rw [Subtype.ext_iff, e, e]; refine ⟨D.val.side_eq i j t u, ?_⟩
  rintro ⟨rfl, ht | ht | rfl⟩
  · rw [ht, D.val.start, D.val.start]
  · rw [ht, D.val.finish, D.val.finish]
  · rfl

def circleLap (g : G Bool) :
    Path (sphere g (southPt 2))
      (sphere (g * FreeGroup.of false * (FreeGroup.of true)⁻¹) (southPt 2)) :=
  (connector g false).trans
    ((connector (g * FreeGroup.of false * (FreeGroup.of true)⁻¹) true).symm.cast
      (by rw [inv_mul_cancel_right]) rfl)

lemma lap_projects_closed (g : G Bool) :
    circleCover f k fi ki a b ne eq (circleLap g 0) =
      circleCover f k fi ki a b ne eq (circleLap g 1) := by
  rw [(circleLap g).source, (circleLap g).target]; apply Subtype.ext
  exact
    (circle_poles f k fi ki a b ne eq _).1.trans (circle_poles f k fi ki a b ne eq _).1.symm

lemma deck_post {Z : Type} [TopologicalSpace Z] (H : B J ≃ₜ Z) :
    deck (H ∘ projection) = deck (projection (J := J)) := by
  ext D
  change (H ∘ projection) ∘ D = H ∘ projection ↔ projection ∘ D = projection
  exact
    ⟨fun h ↦ funext fun x ↦ H.injective (congrFun h x), fun h ↦
      funext fun x ↦ congrArg H (congrFun h x)⟩

lemma diameter_deck (v : S₂) : Nonempty (deck (diameterCover v) ≃* Multiplicative ℤ) := by
  change Nonempty (deck (diameterBase v ∘ projection) ≃* _); rw [deck_post]
  exact ⟨deckEquiv.symm.trans FreeGroup.mulEquivIntOfUnique⟩

/-- **The deck group over the sphere-circle union is free on two generators.**

Let an embedded two-sphere and an embedded circle in a Hausdorff space meet in two distinct
points and nowhere else. The deck transformations of the tree-of-spheres covering of their
union form a group isomorphic to the free group on two generators.

Source: Derived here for the covering constructions posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 4, printed p. 79. -/
lemma circle_deck : Nonempty (deck (circleCover f k fi ki a b ne eq) ≃* G Bool) := by
  change Nonempty (deck (circleBase f k fi ki a b ne eq ∘ projection) ≃* _); rw [deck_post]
  exact ⟨deckEquiv.symm⟩


private def similarity (c : E₃) (r : ℝ) (hr : 0 < r) : E₃ ≃ₜ E₃ :=
  (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight c)

private lemma similarity_set (v : S₂) (c : E₃) (r : ℝ) (hr : 0 < r) :
    similarity c r hr '' diameterSet v = Metric.sphere c r ∪ segment ℝ (c - r • v.val)
      (c + r • v.val) := by
  let T := similarity c r hr
  have form (x : E₃) : T x = r • x + c := by rfl
  have ball : T '' Metric.sphere 0 1 = Metric.sphere c r := by
    ext x; obtain ⟨z, rfl⟩ := T.surjective x
    rw [T.injective.mem_set_image, mem_sphere_zero_iff_norm, Metric.mem_sphere,
      dist_eq_norm, form, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    constructor
    · intro h; rw [h, mul_one]
    · intro h; exact (mul_left_cancel₀ hr.ne' (h.trans (mul_one r).symm))
  let L : E₃ →ᵃ[ℝ] E₃ := (AffineMap.const ℝ E₃ c) +
    (r • (LinearMap.id : E₃ →ₗ[ℝ] E₃)).toAffineMap
  have funEq : (T : E₃ → E₃) = L := by funext z; exact add_comm _ _
  change T '' (Metric.sphere 0 1 ∪ segment ℝ (-v.val) v.val) = _
  rw [image_union, ball, funEq, image_segment]
  change _ ∪ segment ℝ (c + r • -v.val) (c + r • v.val) = _
  rw [smul_neg, sub_eq_add_neg]

def scaledCover (v : S₂) (c : E₃) (r : ℝ) (hr : 0 < r) :=
  ((similarity c r hr).image (diameterSet v)).trans (Homeomorph.setCongr
    (similarity_set v c r hr)) ∘ diameterCover v

theorem scaled_universal (v : S₂) (c : E₃) (r : ℝ) (hr : 0 < r) :
    IsCoveringMap (scaledCover v c r hr) ∧ Surjective (scaledCover v c r hr) ∧
      SimplyConnectedSpace (TreeSpace Unit) := by
  let H := ((similarity c r hr).image (diameterSet v)).trans
    (Homeomorph.setCongr (similarity_set v c r hr))
  exact ⟨(diameter_universal v).1.homeomorph_comp H, H.surjective.comp
    (diameter_universal v).2.1, inferInstance⟩

lemma scaled_edge (v : S₂) (c : E₃) (r : ℝ) (hr : 0 < r) (g : G Unit) (t : I) :
    (scaledCover v c r hr (connector g () t)).val = c + (r * (2 * t.val - 1)) • v.val := by
  change r • (diameterCover v (connector g () t)).val + c = _
  rw [diameter_edge, smul_smul, add_comm]

end SphereConnectors
