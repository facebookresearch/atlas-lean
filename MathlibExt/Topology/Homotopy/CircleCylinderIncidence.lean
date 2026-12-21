/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.CircleCylinderCells
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Tactic

/-! # Reading the oriented attaching boundary on the cylinder one-skeleton -/

public noncomputable section

open Function Set Topology MappingCylinder

namespace CircleCylinder

local notation "I" => unitInterval
local notation "T" => UnitAddCircle
local notation "W" => T ⊕ T ⊕ I
variable (f : C(T, T)) (x : T)

private def wire : C(W, MappingCylinder f) :=
  ⟨Sum.elim (source f) (Sum.elim (target f) (fun t : I ↦ cylinder f (x, t))),
    (source f).continuous.sumElim
      ((target f).continuous.sumElim
        ((cylinder f).continuous.comp (continuous_const.prodMk continuous_id)))⟩

private lemma wire_mem (p : W) : wire f x p ∈ spine f x := by
  rcases p with y | y | t
  · exact .inl (.inl ⟨y, rfl⟩)
  · exact .inl (.inr ⟨y, rfl⟩)
  · exact .inr ⟨t, rfl⟩

private def wires : C(W, spine f x) :=
  ⟨fun p ↦ ⟨wire f x p, wire_mem f x p⟩, (wire f x).continuous.subtype_mk _⟩

private lemma wiresQ : IsQuotientMap (wires f x) := by
  apply IsQuotientMap.of_surjective_continuous _ (wires f x).continuous
  rintro ⟨_, (⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨c, rfl⟩⟩
  · exact ⟨.inl a, rfl⟩
  · exact ⟨.inr (.inl b), rfl⟩
  · exact ⟨.inr (.inr c), rfl⟩

private def track (i : Fin 3) : C(W, T) := by
  let a : C(T, T) :=
    if i = 0 then ⟨fun y ↦ y - x, continuous_id.sub continuous_const⟩ else .const _ 0
  let b : C(T, T) :=
    if i = 1 then ⟨fun y ↦ y - f x, continuous_id.sub continuous_const⟩ else .const _ 0
  let c : C(I, T) :=
    if i = 2 then
      ⟨fun t ↦ (t.val : T), (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩
    else .const _ 0
  exact
    ⟨Sum.elim a (Sum.elim b c), a.continuous.sumElim (b.continuous.sumElim c.continuous)⟩

private lemma d0 (i : Fin 3) (y : T) :
    track f x i (.inl y) = if i = 0 then y - x else 0 := by
  unfold track
  by_cases h : i = 0 <;> simp [h]

private lemma d1 (i : Fin 3) (y : T) :
    track f x i (.inr (.inl y)) = if i = 1 then y - f x else 0 := by
  unfold track
  by_cases h : i = 1 <;> simp [h]

private lemma d2 (i : Fin 3) (t : I) :
    track f x i (.inr (.inr t)) = if i = 2 then (t.val : T) else 0 := by
  unfold track
  by_cases h : i = 2 <;> simp [h]; rfl

private lemma same_read (i : Fin 3) : FactorsThrough (track f x i) (wires f x) := by
  intro p q eq; have h : wire f x p = wire f x q := congrArg Subtype.val eq
  have bot {a b : T} {s t : I} (e : cylinder f (a, s) = cylinder f (b, t)) (l : s ≠ 1) :
    a = b ∧ s = t := by
    obtain ⟨a, b⟩ := (cylinder_eq f ..).mp e
    exact ⟨b.resolve_right (fun h ↦ l h.1), a⟩
  have sep {a b : T} : source f a ≠ target f b := fun e ↦
    zero_ne_one ((at_target f a b 0).mp e).1
  rcases p with a | a | s <;> rcases q with b | b | t
  · rw [(bot h (zero_ne_one : (0 : I) ≠ 1)).1]
  · exact (sep h).elim
  · obtain ⟨r, u⟩ := bot h (zero_ne_one : (0 : I) ≠ 1); change a = x at r
    change 0 = t at u; rw [r, ← u, d0, d2]; simp
  · exact (sep h.symm).elim
  · have eq : a = b := (deformation_retracts_onto_target f).1.injective h; rw [eq]
  · obtain ⟨r, u⟩ := (at_target f x a t).mp h.symm; rw [r, ← u, d1, d2]
    simp [AddCircle.coe_period]
  · obtain ⟨r, u⟩ := bot h.symm (zero_ne_one : (0 : I) ≠ 1); change b = x at r
    change 0 = s at u; rw [r, ← u, d2, d0]; simp
  · obtain ⟨r, u⟩ := (at_target f x b s).mp h; rw [r, ← u, d2, d1]
    simp [AddCircle.coe_period]
  · have eq : s = t := ((cylinder_eq f x x s t).mp h).1; rw [eq]

/-- The three circle-valued readers on the spine. `reader f x 0` sends a source point $y$ to
$y-x$, `reader f x 1` sends a target point $y$ to $y-f(x)$, and `reader f x 2` sends the connector
point at height $t$ to $[t]$; each sends the other two pieces to $0$. -/
def reader (i : Fin 3) : C(spine f x, T) :=
  (wiresQ f x).lift (track f x i) (same_read f x i)

private lemma raw_read (i : Fin 3) (p : W) :
    reader f x i (wires f x p) = track f x i p :=
  DFunLike.congr_fun ((wiresQ f x).lift_comp (track f x i) (same_read f x i)) p

/-- The loop at $a$ in $\mathbb R/\mathbb Z$ that goes once around in the positive direction,
$t\mapsto a+[t]$. -/
def walk (a : T) : Path a a where
  toFun t := a + (t.val : T)
  continuous_toFun :=
    continuous_const.add ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)
  source' := by simp
  target' := by simp [AddCircle.coe_period]

/-- The source vertex $x$, as a point of the spine. -/
def baseV : spine f x :=
  wires f x (.inl x)

/-- The target vertex $f(x)$, as a point of the spine. -/
def endV : spine f x :=
  wires f x (.inr (.inl (f x)))

/-- The loop in the spine that goes once around the source circle from $x$ in the positive
direction. -/
def rimBottom : Path (baseV f x) (baseV f x) :=
  (walk x).map ((wires f x).continuous.comp continuous_inl)

/-- The loop in the spine at $f(x)$ that runs through the target points $f(x+[t])$, following
$f$ along one positive turn of the source from $x$. -/
def rimTarget : Path (endV f x) (endV f x) :=
  ((walk x).map f.continuous).map
    ((wires f x).continuous.comp (continuous_inr.comp continuous_inl))

/-- The path in the spine up the connector over $x$, from the source vertex $x$ at height $0$
to the target vertex $f(x)$ at height $1$. -/
def bridge : Path (baseV f x) (endV f x) where
  toFun t := wires f x (.inr (.inr t))
  continuous_toFun := (wires f x).continuous.comp (continuous_inr.comp continuous_inr)
  source' := rfl
  target' := Subtype.ext (cylinder_one ..)

/-- The oriented boundary loop of the square in the spine: forward along `rimBottom`, up
`bridge`, backwards along `rimTarget`, and down `bridge`. -/
def boundary : Path (baseV f x) (baseV f x) :=
  (((rimBottom f x).trans (bridge f x)).trans (rimTarget f x).symm).trans
    (bridge f x).symm

lemma walk_apply (a : T) (t : I) : walk a t = a + (t.val : T) := by unfold walk; rfl

lemma base_vertex : (baseV f x).val = source f x := by unfold baseV; rfl

lemma target_vertex : (endV f x).val = target f (f x) := by unfold endV; rfl

lemma boundary_eq :
    boundary f x =
      (((rimBottom f x).trans (bridge f x)).trans (rimTarget f x).symm).trans
        (bridge f x).symm :=
  by unfold boundary; rfl

lemma boundary_sides (s : I) :
    (rimBottom f x s).val = square f x (s, 0) ∧
      (rimTarget f x s).val = square f x (s, 1) ∧
        (bridge f x s).val = square f x (1, s) ∧
          (bridge f x s).val = square f x (0, s) :=
  by obtain ⟨hb, ht, hl, hr⟩ := sides f x s; exact ⟨hb.symm, ht.symm, hr.symm, hl.symm⟩

lemma reader_edges (i : Fin 3) (a b : T) (t : I) :
    reader f x i ⟨source f a, Or.inl (Or.inl ⟨a, rfl⟩)⟩ = (if i = 0 then a - x else 0) ∧
      reader f x i ⟨target f b, Or.inl (Or.inr ⟨b, rfl⟩)⟩ =
          (if i = 1 then b - f x else 0) ∧
        reader f x i ⟨cylinder f (x, t), Or.inr ⟨t, rfl⟩⟩ =
          (if i = 2 then (t.val : T) else 0) := by
  exact
    ⟨(raw_read f x i (.inl a)).trans (d0 ..),
      (raw_read f x i (.inr (.inl b))).trans (d1 ..),
      (raw_read f x i (.inr (.inr t))).trans (d2 ..)⟩

private lemma v0 (i : Fin 3) : reader f x i (baseV f x) = 0 :=
  (raw_read ..).trans (by rw [d0]; simp)

private lemma v1 (i : Fin 3) : reader f x i (endV f x) = 0 :=
  (raw_read ..).trans (by rw [d1]; simp)

private def loopClass {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b)
    (f : C(X, T)) (ha : f a = 0) (hb : f b = 0) : FundamentalGroup T 0 :=
  FundamentalGroup.fromPath (.mk ((p.map f.continuous).cast ha.symm hb.symm))

private lemma travel {X : Type*} [TopologicalSpace X] {a b c : X} (p : Path a b)
    (q : Path b c) (g : C(X, T)) (ha : g a = 0) (hb : g b = 0) (hc : g c = 0) :
    loopClass (p.trans q) g ha hc = loopClass q g hb hc * loopClass p g ha hb := by
  rw [FundamentalGroup.mul_def]; apply CategoryTheory.End.ext
  change
    Path.Homotopic.Quotient.mk _ =
      (Path.Homotopic.Quotient.mk _).trans (Path.Homotopic.Quotient.mk _)
  rw [← Path.Homotopic.Quotient.mk_trans]; apply congrArg Path.Homotopic.Quotient.mk
  exact (congrArg (fun q => q.cast ha.symm hc.symm) (Path.map_trans p q g.continuous)).trans
    (Path.cast_trans _ _ _ _ _)

private lemma backwards {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b)
    (g : C(X, T)) (ha : g a = 0) (hb : g b = 0) :
    loopClass p.symm g hb ha = (loopClass p g ha hb)⁻¹ := by
  rw [FundamentalGroup.inv_def]; apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk _ = (Path.Homotopic.Quotient.mk _).symm
  rw [← Path.Homotopic.Quotient.mk_symm]; rfl

private def winding (p : Path (0 : T) 0) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.fromPath (.mk p))

private def shifted {z : T} (p : Path z z) : Path (0 : T) 0 :=
  ⟨p.toContinuousMap - ContinuousMap.const _ z, by simp, by simp⟩

/-- The winding number of the loop $t\mapsto f(x+[t])$ in $\mathbb R/\mathbb Z$, that is, of $f$
applied to one positive turn from $x$. -/
def degree : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.fromPath (.mk ((walk x).map f.continuous)))

lemma degree_winding :
    degree f x =
      AddCircle.windingNumber
        (FundamentalGroup.fromPath (.mk ((walk x).map f.continuous))) :=
  by unfold degree; rfl

private lemma shifted_winding {z : T} (p : Path z z) :
    AddCircle.windingNumber (FundamentalGroup.fromPath (.mk p)) = winding (shifted p) := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective z; have az : (a : T) = z := ha
  obtain ⟨L, hL, _⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts p.toContinuousMap a
      (p.source.trans az.symm)
  let F : C(I, ℝ) := ⟨fun t ↦ L t - a, L.continuous.sub continuous_const⟩
  have h := AddCircle.windingNumber_eq_div p L hL
  have q :=
    AddCircle.windingNumber_eq_div (shifted p) F
      (by
        funext t; change ((L t - a : ℝ) : T) = p t - z
        rw [AddCircle.coe_sub, az, show (L t : T) = p t from congrFun hL t])
  apply Int.cast_injective (α := ℝ); rw [h]; change _ = (AddCircle.windingNumber _ : ℝ)
  rw [q]; change _ = ((L 1 - a) - (L 0 - a)) / 1; ring

private def turn : Path (0 : T) 0 :=
  (AddCircle.zsmulLoop 1 0 1).cast (by simp) (by simp)

private lemma turn_at (t : I) : turn t = (t.val : T) := by
  change (((1 : ℤ) • (t.val * 1 : ℝ) + 0 : ℝ) : T) = _; simp

private lemma turn_wind : winding turn = 1 :=
  AddCircle.windingNumber_zsmulLoop 0 1

private lemma zero_wind : winding (Path.refl (0 : T)) = 0 := by
  change (AddCircle.windingNumberIso (0 : T) 1).toAdd = 0
  rw [map_one]; rfl

private def windClass (a : FundamentalGroup T 0) : ℤ :=
  AddCircle.windingNumber a

private lemma w_mul (a b : FundamentalGroup T 0) :
    windClass (a * b) = windClass a + windClass b :=
  congrArg Multiplicative.toAdd (map_mul (AddCircle.windingNumberIso (0 : T)) a b)

private lemma w_inv (a : FundamentalGroup T 0) : windClass a⁻¹ = -windClass a :=
  congrArg Multiplicative.toAdd (map_inv (AddCircle.windingNumberIso (0 : T)) a)

private lemma detect {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b)
    (g : C(X, T)) (ha : g a = 0) (hb : g b = 0) (l : Path (0 : T) 0)
    (h : ∀ t, g (p t) = l t) : windClass (loopClass p g ha hb) = winding l := by
  change winding _ = winding l; apply congrArg winding; apply Path.ext; funext t
  exact h t

private lemma bottom_read (i : Fin 3) :
    windClass (loopClass (rimBottom f x) (reader f x i) (v0 ..) (v0 ..)) =
      if i = 0 then (1 : ℤ) else 0 := by
  by_cases e : i = 0
  · rw [ite_eq_left e, ← turn_wind]; apply detect; intro t
    change reader f x i (wires f x (.inl (walk x t))) = _
    rw [raw_read, d0, ite_eq_left e, turn_at]; change x + (t.val : T) - x = _; abel
  · rw [ite_eq_right e, ← zero_wind]; apply detect; intro t
    change reader f x i (wires f x (.inl (walk x t))) = _
    rw [raw_read, d0, ite_eq_right e]; rfl

private lemma target_read (i : Fin 3) :
    windClass (loopClass (rimTarget f x) (reader f x i) (v1 ..) (v1 ..)) =
      if i = 1 then degree f x else 0 := by
  by_cases e : i = 1
  · rw [ite_eq_left e, degree_winding, shifted_winding]; apply detect; intro t
    change reader f x i (wires f x (.inr (.inl (f (walk x t))))) = _
    rw [raw_read, d1, ite_eq_left e]; rfl
  · rw [ite_eq_right e, ← zero_wind]; apply detect; intro t
    change reader f x i (wires f x (.inr (.inl (f (walk x t))))) = _
    rw [raw_read, d1, ite_eq_right e]; rfl

/-- The winding number of `boundary` read by `reader f x i` (`incidence_winding`): the entry of
the incidence row for the bottom ($i=0$), target ($i=1$) or connector ($i=2$) edge. -/
def incidence (i : Fin 3) : ℤ :=
  windClass (loopClass (boundary f x) (reader f x i) (v0 ..) (v0 ..))

lemma incidence_winding (i : Fin 3) :
    incidence f x i =
      AddCircle.windingNumber
        (FundamentalGroup.fromPath
          (.mk ((boundary f x).map (reader f x i).continuous))) := by
  have cast_eq {a : T} (q : Path a a) (h : a = 0) :
    AddCircle.windingNumber (FundamentalGroup.fromPath (.mk (q.cast h.symm h.symm))) =
      AddCircle.windingNumber (FundamentalGroup.fromPath (.mk q)) :=
    by subst a; rfl
  exact cast_eq _ (v0 f x i)

/-- **Signed edge incidences of the square in a circle mapping cylinder.**

For any continuous circle self-map $f$ and marked source point $x$, traverse the square
boundary along the positive bottom, up the connector, backwards along the mapped top and down
the connector. Reading the three oriented edges separately by winding gives $(1,-d,0)$ in
bottom, target, connector order. Here $d$ is the winding of the image under $f$ of one
positive turn starting at $x$.

Source: Derived here for the CW structure posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(not read; unverified), cited without a locator because that edition could not be dated. -/
lemma incidence_row :
    (incidence f x 0, incidence f x 1, incidence f x 2) = (1, -degree f x, 0) := by
  have h (i : Fin 3) :
    incidence f x i = (if i = 0 then 1 else 0) - (if i = 1 then degree f x else 0) := by
    unfold incidence boundary
    rw [travel (hb := v1 f x i), backwards, travel (hb := v1 f x i), backwards,
      travel (hb := v0 f x i), w_mul, w_inv, w_mul, w_inv, w_mul, bottom_read,
      target_read]
    abel
  rw [h, h, h]; norm_num

end CircleCylinder
