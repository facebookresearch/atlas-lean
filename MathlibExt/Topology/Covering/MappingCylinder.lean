/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Prod
public import MathlibExt.Topology.Homotopy.MappingCylinder
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Coverings of mapping cylinders -/

noncomputable section
open Set Function Topology Filter
open scoped unitInterval Topology
namespace MappingCylinder.Cover

variable {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
    (f : C(A, B)) (p : C(E, MappingCylinder f))

public def coreMap : C(Function.Pullback (target f) p, B) :=
  ⟨Function.Pullback.fst, continuous_subtype_val.fst⟩

variable (hp : IsCoveringMap p)

private def baseTrack : C(I × Function.Pullback (source f) p, MappingCylinder f) :=
  (cylinder f).comp ⟨fun w ↦ (w.2.val.1, w.1), by fun_prop⟩
private def startLift : C(Function.Pullback (source f) p, E) := ⟨fun z ↦ z.val.2, by fun_prop⟩
private def track : C(I × Function.Pullback (source f) p, E) :=
  hp.liftHomotopy (baseTrack f p) (startLift f p) (fun a ↦ a.2)
private lemma track_proj (s : I) (z : Function.Pullback (source f) p) : p (track f p hp (s, z)) =
    cylinder f (z.val.1, s) :=
  congrFun (hp.liftHomotopy_lifts (baseTrack f p) (startLift f p) _) (s, z)
private lemma track_zero (z : Function.Pullback (source f) p) : track f p hp (0, z) = z.val.2 :=
  hp.liftHomotopy_zero ..

/-- **Lifting the full vertical segment defines a continuous map between the two end covers.**
For a cover $p:E\to M_f$ of a mapping cylinder, start at a specified lift of $(a, 0)$
and lift the segment $t\mapsto[a, t]$. Its endpoint lies over the target point $f(a)$.
This gives a continuous map from the bottom pullback to the target pullback, even when
several bottom points attach to the same target point.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.B, proof of Theorem 1B.11, p. 94, for the universal cover of a
mapping cylinder of connected CW complexes. The arbitrary-cover statement is derived here. -/
public def endpoint : C(Function.Pullback (source f) p, Function.Pullback (target f) p) where
  toFun z := ⟨(f z.val.1, track f p hp (1, z)),
    (cylinder_one f _).symm.trans (track_proj f p hp 1 z).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; exact (f.continuous.comp continuous_subtype_val.fst).prodMk
      ((track f p hp).continuous.comp (continuous_const.prodMk continuous_id))

@[simp] public theorem endpoint_base (a : Function.Pullback (source f) p) :
    (endpoint f p hp a).val.1 = f a.val.1 := by rfl

private def rawBack : C(I × Function.Pullback (cylinder f) p, MappingCylinder f) :=
  (cylinder f).comp ⟨fun w ↦ (w.2.val.1.1, Icc.convexComb w.2.val.1.2 0 w.1), by
    refine Continuous.prodMk (by fun_prop) ?_
    exact Icc.continuous_convexComb_prod.comp
      ((continuous_subtype_val.fst.snd.comp continuous_snd).prodMk
        (continuous_const.prodMk continuous_fst))⟩
private def headAt : C(Function.Pullback (cylinder f) p, E) := ⟨fun z ↦ z.val.2, by fun_prop⟩
private lemma startBack (a : Function.Pullback (cylinder f) p) :
    rawBack f p (0, a) = p (headAt f p a) := by
  change cylinder f (_, Icc.convexComb _ 0 0) = p a.val.2
  simpa only [Icc.convexComb_zero] using a.2
private def backwards :=
  hp.liftHomotopy (rawBack f p) (headAt f p) (startBack f p)
private def recover : C(Function.Pullback (cylinder f) p, Function.Pullback (source f) p) where
  toFun z := ⟨(z.val.1.1, backwards f p hp (1, z)), by
    have eq := congrFun (hp.liftHomotopy_lifts (rawBack f p) (headAt f p) (startBack f p)) (1, z)
    change p (backwards f p hp (1, z)) = cylinder f (_, Icc.convexComb _ 0 1) at eq
    change cylinder f (_, 0) = _; simpa only [Icc.convexComb_one] using eq.symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; exact continuous_subtype_val.fst.fst.prodMk
      ((backwards f p hp).continuous.comp (continuous_const.prodMk continuous_id))

private def alongOf (z : Function.Pullback (source f) p) (s : I) :
    Function.Pullback (cylinder f) p :=
  ⟨((z.val.1, s), track f p hp (s, z)), (track_proj f p hp s z).symm⟩

private lemma compare (z : Function.Pullback (cylinder f) p)
    (a : Function.Pullback (source f) p) (ha : a.val.1 = z.val.1.1) :
    let g := fun u : I ↦ track f p hp (Icc.convexComb z.val.1.2 0 u, a)
    ∀ t : I, g t = backwards f p hp (t, z) → ∀ u, g u = backwards f p hp (u, z) := by
  intro g t ht
  apply congrFun (hp.eq_of_comp_eq (g₁ := g) (g₂ := fun u ↦ backwards f p hp (u, z))
    ((track f p hp).continuous.comp ((Icc.continuous_convexComb _ _).prodMk continuous_const))
    ((backwards f p hp).continuous.comp (continuous_id.prodMk continuous_const)) ?_ t ht)
  funext u; exact (track_proj f p hp _ a).trans ((congrArg (fun v ↦ cylinder f (v, _)) ha).trans
    (congrFun (hp.liftHomotopy_lifts (rawBack f p) (headAt f p) (startBack f p)) (u, z)).symm)

private lemma recover_along (a : Function.Pullback (source f) p) (s : I) :
    recover f p hp (alongOf f p hp a s) = a := by
  let z := alongOf f p hp a s
  have eq := compare f p hp z a rfl 0 (by
    dsimp only; rw [Icc.convexComb_zero]
    exact (hp.liftHomotopy_zero (rawBack f p) (headAt f p) _ z).symm) 1
  dsimp only at eq; apply Subtype.ext; refine Prod.ext ?_ ?_
  · rfl
  change backwards f p hp (1, z) = a.val.2
  exact eq.symm.trans (by rw [Icc.convexComb_one, track_zero])

private lemma along_recover (z : Function.Pullback (cylinder f) p) :
    track f p hp (z.val.1.2, recover f p hp z) = z.val.2 := by
  have eq := compare f p hp z (recover f p hp z) rfl 1 (by
    dsimp only; rw [Icc.convexComb_one, track_zero]; rfl) 0
  dsimp only at eq; rw [Icc.convexComb_zero] at eq
  exact eq.trans (hp.liftHomotopy_zero (rawBack f p) (headAt f p) _ z)

private def realize : C(MappingCylinder (endpoint f p hp), E) where
  toFun := Quot.lift (Sum.elim (fun z ↦ track f p hp (z.2, z.1)) (fun b ↦ b.val.2))
    (by rintro _ _ ⟨a, rfl, rfl⟩; rfl)
  continuous_toFun :=
    continuous_quot_lift _ (((track f p hp).continuous.comp continuous_swap).sumElim
      continuous_subtype_val.snd)

private lemma base_cases (x : MappingCylinder f) : (∃ y, target f y = x) ∨
    ∃ a t, t ≠ 1 ∧ cylinder f (a, t) = x := by
  obtain ⟨z | b⟩ := x
  · by_cases h : z.2 = 1
    · left; refine ⟨f z.1, ?_⟩; change target f _ = cylinder f (z.1, z.2)
      rw [h, cylinder_one]
    · exact Or.inr ⟨z.1, z.2, h, rfl⟩
  · exact Or.inl ⟨b, rfl⟩

private def normal (x : MappingCylinder f) : (A × I) ⊕ B := by
  classical
  exact Quot.lift (Sum.elim (fun z ↦ if z.2 = 1 then .inr (f z.1) else .inl z) Sum.inr)
    (by rintro _ _ ⟨a, rfl, rfl⟩; simp) x

private lemma normal_cyl (a : A) {t : I} (ht : t ≠ 1) :
    normal f (cylinder f (a, t)) = .inl (a, t) := by classical exact ite_eq_right ht

private lemma realize_bijective : Bijective (realize f p hp) := by
  constructor
  · intro x y h
    let g := endpoint f p hp
    rcases base_cases g x with ⟨b, rfl⟩ | ⟨a, t, ht, rfl⟩ <;>
      rcases base_cases g y with ⟨c, rfl⟩ | ⟨d, s, hs, rfl⟩
    · have ee : b.val.2 = c.val.2 := h
      have bb := (b.2.trans (congrArg p ee)).trans c.2.symm
      exact congrArg (target g) (Subtype.ext (Prod.ext (congrArg (retract f) bb) ee))
    · have bad := congrArg (normal f) ((b.2.trans (congrArg p h)).trans (track_proj f p hp s d))
      rw [normal_cyl f _ hs] at bad
      exact False.elim (Sum.inr_ne_inl (show Sum.inr b.val.1 = Sum.inl (d.val.1, s) from bad))
    · have bad := congrArg (normal f)
        ((c.2.trans (congrArg p h.symm)).trans (track_proj f p hp t a))
      rw [normal_cyl f _ ht] at bad
      exact False.elim (Sum.inr_ne_inl (show Sum.inr c.val.1 = Sum.inl (a.val.1, t) from bad))
    · have coord := congrArg (normal f) (((track_proj f p hp t a).symm.trans (congrArg p h)).trans
        (track_proj f p hp s d))
      rw [normal_cyl f _ ht, normal_cyl f _ hs] at coord
      have pair := Sum.inl.inj coord
      have time := congrArg Prod.snd pair
      have alc : alongOf f p hp a t = alongOf f p hp d s := Subtype.ext (Prod.ext pair h)
      have ad := (recover_along f p hp a t).symm.trans
        ((congrArg (recover f p hp) alc).trans (recover_along f p hp d s))
      exact congrArg (cylinder g) (Prod.ext ad time)
  · intro e; rcases base_cases f (p e) with ⟨b, hb⟩ | ⟨a, t, _, h⟩
    · exact ⟨target _ (⟨(b, e), hb⟩ : Function.Pullback (target f) p), rfl⟩
    · let z : Function.Pullback (cylinder f) p := ⟨((a, t), e), h⟩
      exact ⟨cylinder _ (recover f p hp z, t), along_recover f p hp z⟩

private lemma chart_piece {Z : Type*} [TopologicalSpace Z] (g : E → Z)
    (k : OpenPartialHomeomorph (MappingCylinder f) E) (inv : ∀ y ∈ k.source, p (k y) = y)
    {D : Type*} [TopologicalSpace D] (c : C(D, MappingCylinder f))
      (h : Continuous (fun z : Function.Pullback c p ↦ g z.val.2)) :
      ContinuousOn (g ∘ k ∘ c) (c ⁻¹' k.source) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let s (z : c ⁻¹' k.source) : Function.Pullback c p :=
      ⟨(z.val, k (c z.val)), (inv _ z.2).symm⟩
    exact h.comp (show Continuous s from Continuous.subtype_mk
      (continuous_subtype_val.prodMk (k.continuousOn.comp_continuous
        (c.continuous.comp continuous_subtype_val) fun z ↦ z.2)) _)

-- The topology upstairs is final for the lifted characteristic maps. Pulling a quotient
-- back along an arbitrary map need not preserve quotients: here open local sheets matter.
include hp in
private lemma continuous_from_pieces {Z : Type*} [TopologicalSpace Z] (g : E → Z)
    (hc : Continuous (fun z : Function.Pullback (cylinder f) p ↦ g z.val.2))
    (ht : Continuous (fun z : Function.Pullback (target f) p ↦ g z.val.2)) : Continuous g := by
  apply continuous_iff_continuousAt.mpr; intro e
  let k := hp.isLocalHomeomorph.localInverseAt e
  have inv : ∀ y ∈ k.source, p (k y) = y := fun _ hy ↦
    hp.isLocalHomeomorph.apply_localInverseAt_of_mem hy
  have here : ContinuousOn (g ∘ k) k.source := by
    let q : (A × I) ⊕ B → MappingCylinder f := Quot.mk _
    have hq : IsQuotientMap q := isQuotientMap_quot_mk
    apply (hq.continuousOn_isOpen_iff k.open_source).mpr
    intro d hd; rcases d with d | d
    · apply ContinuousAt.continuousWithinAt; apply IsOpenEmbedding.inl.continuousAt_iff.mp
      exact (chart_piece f p g k inv (cylinder f) hc).continuousAt
        ((k.open_source.preimage (cylinder f).continuous).mem_nhds hd)
    · apply ContinuousAt.continuousWithinAt; apply IsOpenEmbedding.inr.continuousAt_iff.mp
      exact (chart_piece f p g k inv (target f) ht).continuousAt
        ((k.open_source.preimage (target f).continuous).mem_nhds hd)
  have ca := here.continuousAt (k.open_source.mem_nhds
    (hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e)))
  refine (ca.comp p.continuous.continuousAt).congr_of_eventuallyEq ?_
  have near := k.open_target.mem_nhds (hp.isLocalHomeomorph.self_mem_localInverseAt_target (x := e))
  filter_upwards [near] with z hz
  have eq := (k.right_inv hz).symm
  rw [show (k.symm : E → MappingCylinder f) = p from
    hp.isLocalHomeomorph.localInverseAt_symm e] at eq
  exact congrArg g eq

private def equiv := Equiv.ofBijective (realize f p hp) (realize_bijective f p hp)
private lemma inv_continuous : Continuous (equiv f p hp).symm := by
  let g := endpoint f p hp
  apply continuous_from_pieces f p hp (equiv f p hp).symm
  · have e (z : Function.Pullback (cylinder f) p) :
        (equiv f p hp).symm z.val.2 = cylinder g (recover f p hp z, z.val.1.2) := by
      apply (equiv f p hp).symm_apply_eq.mpr; exact (along_recover f p hp z).symm
    exact ((cylinder g).continuous.comp ((recover f p hp).continuous.prodMk
      continuous_subtype_val.fst.snd)).congr (fun z ↦ (e z).symm)
  · have e (z : Function.Pullback (target f) p) : (equiv f p hp).symm z.val.2 = target g z :=
      (equiv f p hp).symm_apply_eq.mpr rfl
    exact (target g).continuous.congr fun z ↦ (e z).symm

/-- **A cover of a mapping cylinder is the mapping cylinder of its lifted attaching map.**
The cylinder of the endpoint map between the bottom and target pullbacks is homeomorphic
to the given total space. A lifted cylinder point is sent to the point at the same height
on the lift of its vertical segment, and the map on the target end forgets the base label.
This is a homeomorphism over the original mapping cylinder, not just a homotopy equivalence.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.B, proof of Theorem 1B.11, p. 94. Hatcher treats the universal
cover for connected CW complexes; the formulation for an arbitrary cover is derived here. -/
public def presentation : MappingCylinder (endpoint f p hp) ≃ₜ E where
  toEquiv := equiv f p hp
  continuous_toFun := (realize f p hp).continuous
  continuous_invFun := inv_continuous f p hp

public theorem over_cylinder (a : Function.Pullback (source f) p) (t : I) :
    p (presentation f p hp (cylinder (endpoint f p hp) (a, t))) = cylinder f (a.val.1, t) :=
  track_proj f p hp t a

@[simp] public theorem on_target (b : Function.Pullback (target f) p) :
    presentation f p hp (target (endpoint f p hp) b) = b.val.2 := by rfl

@[simp] public theorem on_bottom (a : Function.Pullback (source f) p) :
    presentation f p hp (source (endpoint f p hp) a) = a.val.2 := track_zero f p hp a

private def slide := (deformation f).toHomotopy.toContinuousMap.comp
  ((ContinuousMap.id I).prodMap p)
private def up :=
  hp.liftHomotopy (slide f p) (ContinuousMap.id E) (fun z ↦ (deformation f).apply_zero (p z))
private lemma up_proj (t : I) (z : E) : p (up f p hp (t, z)) = (deformation f) (t, p z) :=
  congrFun (hp.liftHomotopy_lifts (slide f p) (ContinuousMap.id E) _) (t, z)
private lemma up_zero (z : E) : up f p hp (0, z) = z :=
  hp.liftHomotopy_zero ..
private lemma up_core (t : I) {z : E} (hz : p z ∈ range (target f)) : up f p hp (t, z) = z := by
  have eq (s : I) : p (up f p hp (s, z)) = p z :=
    (up_proj f p hp s z).trans ((deformation f).eq_fst s hz)
  exact (hp.const_of_comp (g := fun s : I ↦ up f p hp (s, z))
    ((up f p hp).continuous.comp (continuous_id.prodMk continuous_const))
    (fun s t ↦ (eq s).trans (eq t).symm) t 0).trans (up_zero f p hp z)

public def foot : C(E, Function.Pullback (target f) p) where
  toFun z := ⟨(retract f (p z), up f p hp (1, z)), ((up_proj f p hp 1 z).trans
    ((deformation f).apply_one (p z))).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; exact ((retract f).continuous.comp p.continuous).prodMk
      ((up f p hp).continuous.comp (continuous_const.prodMk continuous_id))

/-- **The full inverse image of the target is a strong deformation retract of the cover.**
For any covering of $M_f$, the retraction upstairs lifts the ordinary retraction to
the target end, and its entire homotopy fixes the inverse image of that end pointwise.
There are no connectedness, local compactness, or finiteness assumptions on the spaces.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.B, proof of Theorem 1B.11, p. 94, for the universal covering.
The formulation for arbitrary covers is derived here. -/
public def onto_core : (ContinuousMap.id E).HomotopyRel
    ((⟨Function.Pullback.snd, continuous_subtype_val.snd⟩ :
      C(Function.Pullback (target f) p, E)).comp
      (foot f p hp))
    (p ⁻¹' range (target f)) where
  toContinuousMap := up f p hp
  map_zero_left := up_zero f p hp
  map_one_left _ := rfl
  prop' t _ hz := up_core f p hp t hz

private def endSubspace {D : Type*} [TopologicalSpace D] (i : C(D, MappingCylinder f))
    (hi : IsEmbedding i) : Function.Pullback i p ≃ₜ (p ⁻¹' range i) := by
  let e := hi.toHomeomorph
  let base : C((p ⁻¹' range i), range i) :=
    ⟨fun z ↦ ⟨p z.val, z.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨⟨fun z ↦ ⟨z.val.2, z.val.1, z.2⟩, fun z ↦ ⟨(e.symm (base z), z.val), ?_⟩,
    ?_, fun _ ↦ rfl⟩, continuous_subtype_val.snd.subtype_mk _, ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply (base z))
  · intro z; apply Subtype.ext; refine Prod.ext ?_ rfl
    apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext z.2.symm
  · exact ((e.symm.continuous.comp base.continuous).prodMk continuous_subtype_val).subtype_mk _

public def coreSubspace : Function.Pullback (target f) p ≃ₜ (p ⁻¹' range (target f)) :=
  endSubspace f p (target f) (deformation_retracts_onto_target f).1

include hp in
/-- **The lifted target end is simply connected exactly when the whole cover is.**
For a covering of a mapping cylinder, the full inverse image of its target has the same
homotopy type as the total space. In particular a simply connected total space restricts
to a simply connected covering space of the target end, with no choice of component.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.B, proof of Theorem 1B.11, p. 94, for the universal cover;
the equivalence for arbitrary covers is derived here. -/
public theorem simply_connected_iff : SimplyConnectedSpace E ↔
    SimplyConnectedSpace (p ⁻¹' range (target f)) := by
  exact (((presentation f p hp).symm.toHomotopyEquiv.trans (homotopyEquiv (endpoint f p hp))).trans
    (coreSubspace f p).toHomotopyEquiv).simplyConnectedSpace_iff

private def downPath : C(I × Function.Pullback (retract f) (coreMap f p), MappingCylinder f) :=
  (deformation f).toHomotopy.toContinuousMap.comp
    ⟨fun w ↦ (unitInterval.symm w.1, w.2.val.1), by fun_prop⟩
private def startDown : C(Function.Pullback (retract f) (coreMap f p), E) :=
  ⟨fun w ↦ w.val.2.val.2, by fun_prop⟩
private lemma down_start (w : Function.Pullback (retract f) (coreMap f p)) :
    downPath f p (0, w) = p (startDown f p w) := by
  change (deformation f) (unitInterval.symm 0, w.val.1) = p w.val.2.val.2
  rw [unitInterval.symm_zero, (deformation f).apply_one]
  exact (congrArg (target f) w.2).trans w.val.2.2
private def down :=
  hp.liftHomotopy (downPath f p) (startDown f p) (down_start f p)
private lemma down_proj (s : I) (w : Function.Pullback (retract f) (coreMap f p)) :
    p (down f p hp (s, w)) =
    (deformation f) (unitInterval.symm s, w.val.1) := congrFun (hp.liftHomotopy_lifts ..) (s, w)
private lemma down_zero (w : Function.Pullback (retract f) (coreMap f p)) :
    down f p hp (0, w) = w.val.2.val.2 :=
  hp.liftHomotopy_zero ..
private lemma down_one (w : Function.Pullback (retract f) (coreMap f p)) :
    p (down f p hp (1, w)) = w.val.1 := by
  rw [down_proj, unitInterval.symm_one, (deformation f).apply_zero]; rfl

private lemma matchTrack {z : E} {w : Function.Pullback (retract f) (coreMap f p)}
    (base : p z = w.val.1) (s : I)
    (h : up f p hp (unitInterval.symm s, z) = down f p hp (s, w)) (t : I) :
    up f p hp (unitInterval.symm t, z) = down f p hp (t, w) := by
  apply congrFun (hp.eq_of_comp_eq (g₁ := fun t ↦ up f p hp (unitInterval.symm t, z))
    (g₂ := fun t ↦ down f p hp (t, w)) ((up f p hp).continuous.comp (by fun_prop))
    ((down f p hp).continuous.comp (by fun_prop)) ?_ s h)
  funext u; change p (up f p hp _) = p (down f p hp _)
  rw [up_proj, down_proj, base]

/-- **A cover over a mapping cylinder is the pullback of its target-end cover.**
A point upstairs is specified uniquely and continuously by its projection $m$ and the
endpoint over $r(m)$ of the lifted deformation track from $m$ to the target. Conversely,
lifting the same track backwards recovers the point. This identifies total spaces over the
base, rather than merely giving a bijection between isomorphism classes of coverings.

Source: Derived from the lifted-cylinder construction in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.B, proof of Theorem 1B.11, p. 94. -/
public def pullback : E ≃ₜ Function.Pullback (retract f) (coreMap f p) where
  toFun z := ⟨(p z, foot f p hp z), rfl⟩
  invFun w := down f p hp (1, w)
  left_inv z := by
    let w : Function.Pullback (retract f) (coreMap f p) := ⟨(p z, foot f p hp z), rfl⟩
    have eq := matchTrack f p hp (w := w) (z := z) rfl 0 (by
      rw [unitInterval.symm_zero, down_zero]; rfl) 1
    exact eq.symm.trans (by rw [unitInterval.symm_one, up_zero])
  right_inv w := by
    let z := down f p hp (1, w); have hz : p z = w.val.1 := down_one f p hp w
    have eq := matchTrack f p hp hz 1 (by rw [unitInterval.symm_one, up_zero]) 0
    apply Subtype.ext; apply Prod.ext hz; apply Subtype.ext
    refine Prod.ext ((congrArg (retract f) hz).trans w.2) ?_
    rw [unitInterval.symm_zero] at eq; exact eq.trans (down_zero f p hp w)
  continuous_toFun := by
    apply Continuous.subtype_mk; exact p.continuous.prodMk (foot f p hp).continuous
  continuous_invFun := (down f p hp).continuous.comp (continuous_const.prodMk continuous_id)

@[simp] public theorem pullback_base (z : E) : (pullback f p hp z).val.1 = p z := by rfl
@[simp] public theorem pullback_core (z : E) : (pullback f p hp z).val.2 = foot f p hp z := by rfl

private lemma foot_on_core (c : Function.Pullback (target f) p) : foot f p hp c.val.2 = c := by
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · exact (congrArg (retract f) c.2).symm.trans (retract_target f _)
  · exact up_core f p hp 1 ⟨c.val.1, c.2⟩

include hp in
private lemma end_covering {D : Type*} [TopologicalSpace D] (i : C(D, MappingCylinder f))
    (hi : IsEmbedding i) : IsCoveringMap (fun z : Function.Pullback i p ↦ z.val.1) := by
  let e := hi.toHomeomorph
  let h := endSubspace f p i hi
  have cov := ((hp.restrictPreimage (range i)).comp_homeomorph h).homeomorph_comp e.symm
  have eq : e.symm ∘ (range i).restrictPreimage p ∘ h = fun z ↦ z.val.1 := by
    funext z; apply e.injective; rw [Function.comp_apply, e.apply_symm_apply]
    exact Subtype.ext z.2.symm
  exact eq ▸ cov

include hp in
public theorem core_covering : IsCoveringMap (coreMap f p) :=
  end_covering f p hp (target f) (deformation_retracts_onto_target f).1

-- At height zero the quotient does not identify any two points. Use the same normal
-- form as in injectivity of the presentation to check closed images on both summands.
private lemma source_emb : IsEmbedding (source f) := by
  have tag (a : A) : normal f (source f a) = .inl (a, (0 : I)) := normal_cyl f a zero_ne_one
  apply IsClosedEmbedding.isEmbedding
  apply IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
  refine ⟨(source f).continuous, fun x y h ↦ congrArg Prod.fst (Sum.inl.inj
    ((tag x).symm.trans ((congrArg (normal f) h).trans (tag y)))), ?_⟩
  intro U hU; apply (isQuotientMap_quot_mk.isCoinducing.isClosed_preimage).mp
  apply isClosed_sum_iff.mpr; constructor
  · have eq : Sum.inl ⁻¹' (Quot.mk _ ⁻¹' (source f '' U)) = U ×ˢ {(0 : I)} := by
      ext w; constructor
      · rintro ⟨a, ha, he⟩; have h := (tag a).symm.trans (congrArg (normal f) he)
        change Sum.inl (a, (0 : I)) = normal f (cylinder f (w.1, w.2)) at h
        by_cases t : w.2 = 1
        · rw [t, cylinder_one] at h
          exact False.elim (Sum.inl_ne_inr (show Sum.inl (a, (0 : I)) = .inr (f w.1) from h))
        · rw [normal_cyl f _ t] at h
          exact ⟨congrArg Prod.fst (Sum.inl.inj h) ▸ ha, (congrArg Prod.snd (Sum.inl.inj h)).symm⟩
      · rintro ⟨hw, ht⟩; exact ⟨w.1, hw, congrArg (cylinder f) (Prod.ext rfl ht.symm)⟩
    rw [eq]; exact hU.prod isClosed_singleton
  · have eq : Sum.inr ⁻¹' (Quot.mk _ ⁻¹' (source f '' U)) = (∅ : Set B) := by
      apply eq_empty_iff_forall_notMem.mpr; rintro b ⟨a, _, he⟩
      exact Sum.inl_ne_inr (show Sum.inl (a, (0 : I)) = .inr b from
        (tag a).symm.trans (congrArg (normal f) he))
    rw [eq]; exact isClosed_empty

/-- **The lifted bottom of a mapping cylinder has the full preimage topology.**
The bottom pullback carries the subspace topology from the covering space:
forgetting its label is a homeomorphism onto the full preimage of the bottom. The
corresponding target identification is `coreSubspace`. Neither requires injectivity of
the original attaching map.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.B, proof of Theorem 1B.11, p. 94. The pullback description
for arbitrary covers is derived here; this end identification even holds for any $p$.
-/
public def bottomSubspace : Function.Pullback (source f) p ≃ₜ (p ⁻¹' range (source f)) :=
  endSubspace f p (source f) (source_emb f)

include hp in
public theorem bottom_covering : IsCoveringMap (fun z : Function.Pullback (source f) p ↦ z.val.1) :=
  end_covering f p hp (source f) (source_emb f)

/-- **The lifted attaching map identifies the bottom cover with the pullback along the attachment.**
A bottom lift over $a$ corresponds to its endpoint over $f(a)$, continuously in both the
point and the lift. The inverse follows that same segment backwards. In particular the
endpoint gives a bijection on the sheets of each individual vertical segment, without
requiring $f$ to be injective or the cover to be connected.

Source: Derived from vertical segment lifting in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.B, proof of Theorem 1B.11, p. 94. -/
public def bottomPullback :
    Function.Pullback (source f) p ≃ₜ Function.Pullback f (coreMap f p) := by
  let top (z : Function.Pullback f (coreMap f p)) : Function.Pullback (cylinder f) p :=
    ⟨((z.val.1, 1), z.val.2.val.2), (cylinder_one f z.val.1).trans
      ((congrArg (target f) z.2).trans z.val.2.2)⟩
  have ct : Continuous top := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.fst.prodMk continuous_const).prodMk
      (continuous_subtype_val.snd.comp continuous_subtype_val.snd)
  refine ⟨⟨fun a ↦ ⟨(a.val.1, endpoint f p hp a), rfl⟩, fun z ↦ recover f p hp (top z),
    fun a ↦ recover_along f p hp a 1, ?_⟩,
    (continuous_subtype_val.fst.prodMk (endpoint f p hp).continuous).subtype_mk _,
    (recover f p hp).continuous.comp ct⟩
  intro z; apply Subtype.ext; refine Prod.ext rfl (Subtype.ext (Prod.ext z.2 ?_))
  exact along_recover f p hp (top z)

@[simp] public theorem bottomPullback_apply (a : Function.Pullback (source f) p) :
    (bottomPullback f p hp a).val = (a.val.1, endpoint f p hp a) := by rfl

section Morphisms
variable {D : Type*} [TopologicalSpace D] (q : C(D, MappingCylinder f)) (hq : IsCoveringMap q)

/- A morphism must commute with projection; no connectedness assumption is needed. -/
public abbrev Over {S T Y : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (a : S → Y) (b : T → Y) := {h : C(S, T) // ∀ s, b (h s) = a s}

private def restrict (h : Over p q) : Over (coreMap f p) (coreMap f q) :=
  ⟨⟨fun c ↦ ⟨(c.val.1, h.val c.val.2), c.2.trans (h.2 _).symm⟩,
    (continuous_subtype_val.fst.prodMk
      (h.val.continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩,
    fun _ ↦ rfl⟩

private def extendCore (h : Over (coreMap f p) (coreMap f q)) : Over p q := by
  let coordinates (z : E) : Function.Pullback (retract f) (coreMap f q) :=
    ⟨(p z, h.val (foot f p hp z)), (h.2 (foot f p hp z)).symm⟩
  refine ⟨⟨fun z ↦ (pullback f q hq).symm (coordinates z),
    (pullback f q hq).symm.continuous.comp
    ((p.continuous.prodMk (h.val.continuous.comp (foot f p hp).continuous)).subtype_mk _)⟩,
    fun z ↦ ?_⟩
  exact congrArg (fun w : Function.Pullback (retract f) (coreMap f q) ↦ w.val.1)
    ((pullback f q hq).apply_symm_apply (coordinates z))

private lemma natural_up (h : Over p q) (z : E) (t : I) :
    up f q hq (t, h.val z) = h.val (up f p hp (t, z)) := by
  apply congrFun (hq.eq_of_comp_eq (g₁ := fun u ↦ up f q hq (u, h.val z))
    (g₂ := fun u ↦ h.val (up f p hp (u, z))) ((up f q hq).continuous.comp (by fun_prop))
    (h.val.continuous.comp ((up f p hp).continuous.comp (by fun_prop))) ?_ 0 ?_)
  · funext u; change q (up f q hq _) = q (h.val _); rw [up_proj, h.2, h.2, up_proj]
  · simp only [up_zero]

/-- **Cover morphisms over a mapping cylinder extend uniquely from its target end.**
Given two coverings of $M_f$, restriction to the target end is a bijection on continuous
maps over the base. In particular any end-cover morphism extends to the whole cylinder,
with exact prescribed values, not just up to homotopy. No chosen sheet, connected base,
connected total space, or universal cover is needed.

Source: Derived from the lifted-cylinder description in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.B, proof of Theorem 1B.11, p. 94. -/
public def morphisms : Over p q ≃ Over (coreMap f p) (coreMap f q) where
  toFun := restrict f p q
  invFun := extendCore (hp := hp) (hq := hq) f p q
  left_inv h := by
    apply Subtype.ext; apply ContinuousMap.ext; intro z; apply (pullback f q hq).injective
    change pullback f q hq ((pullback f q hq).symm _) = _
    rw [Homeomorph.apply_symm_apply]; apply Subtype.ext; apply Prod.ext (h.2 z).symm
    apply Subtype.ext; refine Prod.ext (congrArg (retract f) (h.2 z)).symm ?_
    exact (natural_up f p hp q hq h z 1).symm
  right_inv h := by
    apply Subtype.ext; apply ContinuousMap.ext; intro c; apply Subtype.ext
    refine Prod.ext (h.2 c).symm ?_
    change (pullback f q hq).symm _ = (h.val c).val.2
    apply (pullback f q hq).symm_apply_eq.mpr; apply Subtype.ext
    refine Prod.ext ((c.2.symm.trans (congrArg (target f) (h.2 c).symm)).trans (h.val c).2) ?_
    exact (congrArg h.val (foot_on_core f p hp c)).trans (foot_on_core f q hq (h.val c)).symm

@[simp] public theorem morphisms_apply (h : Over p q) (c : Function.Pullback (target f) p) :
    ((morphisms (hp := hp) (hq := hq) f p q h).val c).val.2 = h.val c.val.2 := by rfl

end Morphisms

end MappingCylinder.Cover
end
