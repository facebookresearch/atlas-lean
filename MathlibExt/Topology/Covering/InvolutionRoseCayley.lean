/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.InvolutionRoseWords
public import MathlibExt.Topology.Covering.CyclicWedge
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Subpath
public import MathlibExt.Topology.Covering.Lemmas
public import Mathlib.Tactic

/-!
# The doubled-involution Cayley graph and its cover of the rose

A rose is the union of the two circle axes. The upstairs interval topology distinguishes
the two positively oriented sides of each bigon. The basis theorem uses loops in this space.
-/
public noncomputable section
open Function Set Topology
namespace InvolutionRose
local notation "I" => unitInterval
local notation "T" => UnitAddCircle
abbrev Rose :=
  (CyclicWedgeCover.base (0 : T) : Set (T × T))

def hub : Rose :=
  ⟨(0, 0), .inl rfl⟩

def axis : Bool → C(T, Rose)
  | false =>
    ⟨CyclicWedgeCover.baseCircle 0, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  | true =>
    ⟨CyclicWedgeCover.baseAttachment 0,
      (continuous_const.prodMk continuous_id).subtype_mk _⟩

private lemma axis0 (i : Bool) : axis i 0 = hub := by cases i <;> rfl

private def turn : Path (0 : T) 0 :=
  (AddCircle.zsmulLoop 1 0 1).cast (by simp) (by simp)

private lemma turn_at (t : I) : turn t = (t.val : T) := by
  change (((1 : ℤ) • (t.val * 1 : ℝ) + 0 : ℝ) : T) = _; simp

def petal (i : Bool) : Path hub hub :=
  (turn.map (axis i).continuous).cast (axis0 i).symm (axis0 i).symm

lemma petal_at (i : Bool) (t : I) : petal i t = axis i (t.val : T) :=
  congrArg (axis i) (turn_at t)

private def perimeter (p : Bool × I) :=
  petal p.1 p.2

private lemma perimeterQ : IsQuotientMap perimeter := by
  have c : Continuous perimeter :=
    continuous_prod_of_discrete_left.mpr fun i ↦ (petal i).continuous
  apply c.isClosedMap.isQuotientMap c
  have rep (v : T) : ∃ t : I, (t.val : T) = v := by
    let z := AddCircle.equivIco 1 0 v
    exact ⟨⟨z.val, z.property.1, by simpa using z.property.2.le⟩, AddCircle.coe_equivIco⟩
  rintro ⟨⟨v, w⟩, h | h⟩
  · change v = 0 at h; subst v; obtain ⟨t, et⟩ := rep w
    exact ⟨(true, t), (petal_at ..).trans (Subtype.ext (Prod.ext rfl et))⟩
  · change w = 0 at h; subst w; obtain ⟨t, et⟩ := rep v
    exact ⟨(false, t), (petal_at ..).trans (Subtype.ext (Prod.ext et rfl))⟩

abbrev Inside :=
  Ioo (0 : I) 1

private lemma phase_inj {s t : Inside} (eq : (s.val.val : T) = (t.val.val : T)) :
    s = t := by
  apply Subtype.ext; apply Subtype.ext
  apply
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) (x := s.val.val) (y :=
          t.val.val) ⟨s.val.2.1, by simpa using s.2.2⟩
          ⟨t.val.2.1, by simpa using t.2.2⟩).mp
      eq

private lemma phase_ne (t : Inside) : (t.val.val : T) ≠ 0 := by
  intro eq
  have h : t.val.val = 0 :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) (x := t.val.val) (y := 0)
          ⟨t.val.2.1, by simpa using t.2.2⟩ (by constructor <;> norm_num)).mp
      eq
  exact t.2.1.ne' (Subtype.ext h)

private lemma inner_ne (i : Bool) (s : Inside) : petal i s.val ≠ hub := by
  rw [petal_at]; cases i
  · exact fun h ↦ phase_ne s (congrArg (fun u : Rose ↦ u.val.1) h)
  · exact fun h ↦ phase_ne s (congrArg (fun u : Rose ↦ u.val.2) h)

private lemma interior_mark {i j : Bool} {s t : Inside}
    (eq : petal i s.val = petal j t.val) : i = j ∧ s = t := by
  rw [petal_at, petal_at] at eq; cases i <;> cases j
  · exact ⟨rfl, phase_inj (congrArg (fun u : Rose ↦ u.val.1) eq)⟩
  · exact (phase_ne s (congrArg (fun u : Rose ↦ u.val.1) eq)).elim
  · exact (phase_ne s (congrArg (fun u : Rose ↦ u.val.2) eq)).elim
  · exact ⟨rfl, phase_inj (congrArg (fun u : Rose ↦ u.val.2) eq)⟩

namespace Drawing
variable {D : Type} [Group D] (c : Bool → D)

-- The endpoint rule indexes the topology, even though all the drawings have the same point set.
@[expose]
def Space (_c : Bool → D) := D ⊕ ((D × Bool) × Inside)

def node (g : D) : Space c :=
  .inl g

def inside (g : D) (i : Bool) (u : Inside) : Space c :=
  .inr ((g, i), u)

def arc (g : D) (i : Bool) (t : I) : Space c :=
  if h : t = 0 then node c g
  else
    if h' : t = 1 then node c (g * c i)
    else
      inside c g i
        ⟨t, unitInterval.pos_iff_ne_zero.mpr h, unitInterval.lt_one_iff_ne_one.mpr h'⟩

lemma arc0 (g : D) (i : Bool) : arc c g i 0 = node c g :=
  dite_eq_left rfl

lemma arc1 (g : D) (i : Bool) : arc c g i 1 = node c (g * c i) := by
  rw [arc, dite_eq_right zero_ne_one.symm, dite_eq_left rfl]

lemma arcInterior (g : D) (i : Bool) (u : Inside) : arc c g i u.val = inside c g i u :=
  by rw [arc, dite_eq_right u.property.1.ne', dite_eq_right u.property.2.ne]

abbrev Raw (D : Type) :=
  Σ _e : D × Bool, I

def raw (p : Raw D) :=
  arc c p.1.1 p.1.2 p.2

instance spaceTopology : TopologicalSpace (Space c) :=
  TopologicalSpace.coinduced (raw c) inferInstance

lemma gluing : IsQuotientMap (raw c) := by
  refine ⟨⟨rfl⟩, ?_⟩; rintro (g | ⟨⟨g, i⟩, t⟩)
  · exact ⟨⟨(g, false), 0⟩, arc0 ..⟩
  · exact ⟨⟨(g, i), t.val⟩, arcInterior ..⟩

lemma arc_cont (g : D) (i : Bool) : Continuous (arc c g i) :=
  (gluing c).continuous.comp (continuous_sigmaMk (i := (g, i)))

def edge (g : D) (i : Bool) : Path (node c g) (node c (g * c i)) :=
  ⟨⟨arc c g i, arc_cont ..⟩, arc0 .., arc1 ..⟩

def project : Space c → Rose :=
  Sum.elim (fun _ ↦ hub) (fun p ↦ petal p.1.2 p.2.val)

lemma arc_proj (g : D) (i : Bool) (t : I) : project c (arc c g i t) = petal i t := by
  by_cases h : t = 0
  · subst t; rw [arc0]; exact (petal i).source.symm
  by_cases h' : t = 1
  · subst t; rw [arc1]; exact (petal i).target.symm
  · unfold arc; rw [dite_eq_right h, dite_eq_right h']; rfl

private lemma projectQ : IsQuotientMap (project c) := by
  have pc : Continuous (project c) :=
    (gluing c).continuous_iff.mpr
      (continuous_sigma_iff.mpr
        (fun e ↦ (petal e.2).continuous.congr (fun t ↦ (arc_proj c e.1 e.2 t).symm)))
  let k (p : Bool × I) := arc c 1 p.1 p.2
  have kc : Continuous k := continuous_prod_of_discrete_left.mpr (fun i ↦ arc_cont ..)
  apply IsQuotientMap.of_comp kc pc
  rw [show project c ∘ k = perimeter from funext (fun p ↦ arc_proj c 1 p.1 p.2)]
  exact perimeterQ

instance action : MulAction D (Space c) where
  smul h := Sum.elim (fun g ↦ node c (h * g)) (fun p ↦ inside c (h * p.1.1) p.1.2 p.2)
  one_smul := by
    rintro (g | ⟨⟨g, i⟩, t⟩)
    · exact congrArg (node c) (one_mul g)
    · exact congrArg (fun v ↦ inside c v i t) (one_mul g)
  mul_smul := by
    rintro h k (g | ⟨⟨g, i⟩, t⟩)
    · exact congrArg (node c) (mul_assoc h k g)
    · exact congrArg (fun v ↦ inside c v i t) (mul_assoc h k g)

lemma left_arc (h g : D) (i : Bool) (t : I) : h • arc c g i t = arc c (h * g) i t := by
  unfold arc
  split_ifs <;>
    first
    | rfl
    | exact congrArg (node c) (mul_assoc ..).symm

private lemma left_cont (h : D) : Continuous (fun z : Space c ↦ h • z) := by
  apply (gluing c).continuous_iff.mpr; apply continuous_sigma_iff.mpr; intro e
  exact (arc_cont c (h * e.1) e.2).congr (fun t ↦ (left_arc ..).symm)

private lemma fibre (p q : Space c) : project c p = project c q ↔ ∃ h : D, h • q = p := by
  constructor
  · cases p with
    | inl g =>
      cases q with
      | inl f => exact fun _ ↦ ⟨g * f⁻¹, congrArg (node c) (inv_mul_cancel_right ..)⟩
      | inr z => exact fun h ↦ (inner_ne z.1.2 z.2 h.symm).elim
    | inr z =>
      cases q with
      | inl f => exact fun h ↦ (inner_ne z.1.2 z.2 h).elim
      | inr y =>
        intro h; obtain ⟨⟨g, i⟩, t⟩ := z; obtain ⟨⟨f, j⟩, u⟩ := y
        change petal i t.val = petal j u.val at h
        obtain ⟨rfl, rfl⟩ := interior_mark (s := t) (t := u) h
        exact ⟨g * f⁻¹, congrArg (fun v ↦ inside c v i t) (inv_mul_cancel_right ..)⟩
  · rintro ⟨h, rfl⟩; cases q <;> rfl

-- Each end has an open third-edge collar. Translates of the collar at one vertex
-- are disjoint from it. The remaining points use the open interior of their own edge.
private def who : Space c → Option D :=
  Sum.elim some
    (fun z ↦
      if z.2.val.val < 1 / 3 then some z.1.1
      else if 2 / 3 < z.2.val.val then some (z.1.1 * c z.1.2) else none)

private lemma who_arc (g : D) (i : Bool) (t : I) :
    who c (arc c g i t) =
      (if t.val < 1 / 3 then some g
      else if 2 / 3 < t.val then some (g * c i) else none) := by
  by_cases h : t = 0
  · subst t; rw [arc0]; norm_num [who, node]
  by_cases k : t = 1
  · subst t; rw [arc1]; norm_num [who, node]
  · rw [arc, dite_eq_right h, dite_eq_right k]; rfl

private lemma star_open (v : D) : IsOpen {z : Space c | who c z = some v} := by
  classical
  apply (gluing c).isOpen_preimage.mp; apply isOpen_sigma_iff.mpr; rintro ⟨g, i⟩
  let A : Set I := if g = v then {t | t.val < 1 / 3} else ∅
  let B : Set I := if g * c i = v then {t | 2 / 3 < t.val} else ∅
  have ha : IsOpen A := by
    unfold A; split_ifs
    · exact isOpen_lt continuous_subtype_val continuous_const
    · exact isOpen_empty
  have hb : IsOpen B := by
    unfold B; split_ifs
    · exact isOpen_lt continuous_const continuous_subtype_val
    · exact isOpen_empty
  convert ha.union hb using 1; ext t; change (who c (arc c g i t) = some v) ↔ _
  rw [who_arc]; by_cases lo : t.val < 1 / 3
  · have hi : ¬2 / 3 < t.val := by linarith
    simp_all [A, B]
  · by_cases hi : 2 / 3 < t.val <;> simp_all [A, B] <;>
      simp [not_lt.mpr lo, and_comm]

private def face (e : D × Bool) : Set (Space c) :=
  {z | ∃ t : Inside, z = inside c e.1 e.2 t}

private lemma face_open (e : D × Bool) : IsOpen (face c e) := by
  apply (gluing c).isOpen_preimage.mp; apply isOpen_sigma_iff.mpr; intro f
  by_cases h : f = e
  · subst f; convert isOpen_Ioo (a := (0 : I)) (b := 1) using 1; ext t
    change (∃ u, arc c e.1 e.2 t = inside c e.1 e.2 u) ↔ _; by_cases ht : t = 0
    · subst t; rw [arc0]; simp [node, inside]
    by_cases ht' : t = 1
    · subst t; rw [arc1]; simp [node, inside]
    · have hI : t ∈ Ioo (0 : I) 1 :=
        ⟨unitInterval.pos_iff_ne_zero.mpr ht, unitInterval.lt_one_iff_ne_one.mpr ht'⟩
      exact ⟨fun _ ↦ hI, fun _ ↦ ⟨⟨t, hI⟩, arcInterior c e.1 e.2 ⟨t, hI⟩⟩⟩
  · convert isOpen_empty (X := I) using 1; ext t
    change (∃ u, arc c f.1 f.2 t = inside c e.1 e.2 u) ↔ False; constructor
    · rintro ⟨u, eq⟩; unfold arc at eq
      split_ifs at eq <;>
        first
        | contradiction
        | exact h (congrArg Prod.fst (Sum.inr.inj eq))
    · exact False.elim

lemma regular : IsQuotientCoveringMap (project c) D where
  __ := projectQ c
  continuous_const_smul := left_cont c
  apply_eq_iff_mem_orbit := fibre c ..
  disjoint := by
    rintro (v | ⟨⟨v, i⟩, t⟩)
    · refine ⟨_, (star_open c v).mem_nhds rfl, ?_⟩; rintro h ⟨_, ⟨p, hp, rfl⟩, he⟩
      change who c p = some v at hp; change who c (h • p) = some v at he
      have mov : who c (h • p) = (who c p).map (h * ·) := by
        cases p with
        | inl w => rfl
        | inr z =>
          change who c (inside c (h * z.1.1) z.1.2 z.2) = _
          simp only [who, inside, Sum.elim_inr]; split_ifs <;> simp [mul_assoc]
      rw [mov, hp] at he
      exact mul_right_cancel ((Option.some.inj he).trans (one_mul _).symm)
    · refine ⟨_, (face_open c (v, i)).mem_nhds ⟨t, rfl⟩, ?_⟩
      rintro h ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, ⟨q, eq⟩⟩
      change Sum.inr (α := D) ((h * v, i), u) = .inr ((v, i), q) at eq
      exact
        mul_right_cancel
          ((congrArg (fun z : (D × Bool) × Inside ↦ z.1.1) (Sum.inr.inj eq)).trans
            (one_mul _).symm)

end Drawing

-- The group homomorphism records words in multiplication order. A positive letter
-- therefore uses the reverse petal; reading its inverse traverses the positive edge.
def positive (i : Bool) : FundamentalGroup Rose hub :=
  FundamentalGroup.fromPath (.mk (petal i))

def marking : Word →* FundamentalGroup Rose hub :=
  FreeGroup.lift fun i : Bool ↦ (positive i)⁻¹

private lemma mark_of (i : Bool) : marking (FreeGroup.of i) = (positive i)⁻¹ :=
  FreeGroup.lift_apply_of

private lemma pos_mem (i : Bool) : positive i ∈ marking.range :=
  ⟨(FreeGroup.of i)⁻¹, by rw [map_inv, mark_of, inv_inv]⟩

namespace Drawing
variable {D : Type} [Group D] (c : Bool → D)

def fibreLabels : D ≃ (project c ⁻¹' { hub }) := by
  apply Equiv.ofBijective (fun g : D ↦ (⟨node c g, rfl⟩ : project c ⁻¹' { hub }))
  constructor
  · intro g h e; exact Sum.inl.inj (congrArg Subtype.val e)
  · rintro ⟨v, h⟩
    cases v with
    | inl g => exact ⟨g, rfl⟩
    | inr e => exact (inner_ne _ e.2 h).elim

private lemma transport (g : D) (i : Bool) :
    (regular c).isCoveringMap.monodromy (.mk (petal i)) (fibreLabels c g) =
      fibreLabels c (g * c i) := by
  apply Subtype.ext
  exact
    ((regular c).isCoveringMap.monodromy_eq_apply_one (γ := petal i) (e :=
          fibreLabels c g) (Γ := (edge c g i).toContinuousMap) (funext (arc_proj c g i))
          (edge c g i).source).trans
      (edge c g i).target

private def track :=
  (fibreLabels c).symm.permCongrHom.toMonoidHom.comp
    ((regular c).isCoveringMap.monodromyPerm hub)

private def rightMul : D →* Equiv.Perm D where
  toFun g := Equiv.mulRight g⁻¹
  map_one' := by ext h; change h * (1 : D)⁻¹ = h; simp
  map_mul' g
    h := by ext k; change k * (g * h)⁻¹ = (k * h⁻¹) * g⁻¹; rw [mul_inv_rev, mul_assoc]

private lemma track_pos (i : Bool) (g : D) : track c (positive i) g = g * c i := by
  change
    (fibreLabels c).symm
        ((regular c).isCoveringMap.monodromy (.mk (petal i)) (fibreLabels c g)) =
      _
  rw [transport, Equiv.symm_apply_apply]

private lemma record_word : (track c).comp marking = rightMul.comp (FreeGroup.lift c) := by
  apply FreeGroup.ext_hom; intro i
  rw [MonoidHom.comp_apply, mark_of, map_inv, MonoidHom.comp_apply,
    FreeGroup.lift_apply_of]
  apply Equiv.ext; intro g; apply (track c (positive i)).symm_apply_eq.mpr
  rw [track_pos]; exact (inv_mul_cancel_right ..).symm

lemma endpoint (w : Word) (g : D) :
    (regular c).isCoveringMap.monodromy (marking w).asHom (fibreLabels c g) =
      fibreLabels c (g * (FreeGroup.lift c w)⁻¹) := by
  apply (fibreLabels c).symm.injective; rw [Equiv.symm_apply_apply]
  exact congrArg (fun f : Word →* Equiv.Perm D ↦ f w g) (record_word c)

end Drawing
-- Distinct rose words act differently on the covering labelled by the free group itself.
private lemma marking_inj : Injective marking := by
  intro u v e; let c := FreeGroup.of (α := Bool); have a := Drawing.endpoint c u 1
  rw [e, Drawing.endpoint] at a; have h := (Drawing.fibreLabels c).injective a
  have l : FreeGroup.lift c = MonoidHom.id Word := by
    apply FreeGroup.ext_hom; intro j
    exact FreeGroup.lift_apply_of
  rw [l, one_mul, one_mul] at h; exact inv_injective h.symm

-- Cut one petal away from the hub in each patch. Its signed argument contracts it,
-- leaving powers of the uncut petal.
private def coordinate : Bool → C(Rose, T)
  | false => ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
  | true => ⟨fun z ↦ z.val.2, continuous_snd.comp continuous_subtype_val⟩

private def curve (i : Bool) (z w : T) (h : z = 0 ∨ w = 0) : Rose :=
  if i then ⟨(w, z), h.symm⟩ else ⟨(z, w), h⟩

private lemma zcoord (i : Bool) : coordinate i hub = 0 := by cases i <;> rfl

private lemma either_axis (i : Bool) (v : Rose) :
    coordinate i v = 0 ∨ coordinate (!i) v = 0 := by
  cases i
  · exact v.property
  · exact v.property.symm

private lemma restore (i : Bool) (v : Rose) : curve i _ _ (either_axis i v) = v := by
  cases i <;> rfl

private lemma line (i : Bool) (z : T) : curve i z 0 (.inr rfl) = axis i z := by
  cases i <;> rfl

private lemma curveC {X : Type*} [TopologicalSpace X] (i : Bool) {z w : X → T}
    (hz : Continuous z) (hw : Continuous w) (h : ∀ v, z v = 0 ∨ w v = 0) :
    Continuous (fun v ↦ curve i (z v) (w v) (h v)) := by
  cases i
  · exact (hz.prodMk hw).subtype_mk _
  · exact (hw.prodMk hz).subtype_mk _

private def cut : T :=
  ((-1 / 2 : ℝ) : T)

private def arg (z : T) :=
  (AddCircle.equivIco 1 (-1 / 2) z).val

private lemma arg0 : arg 0 = 0 :=
  AddCircle.equivIco_coe_of_mem (by constructor <;> norm_num)

private lemma arg_coe (z : T) : (arg z : T) = z :=
  AddCircle.coe_equivIco

private lemma cut_ne : (0 : T) ≠ cut := by
  intro h; have e := congrArg arg h
  rw [arg0,
    show arg cut = (-1 / 2 : ℝ) from
      AddCircle.equivIco_coe_of_mem (by constructor <;> norm_num)] at e
  norm_num at e

private lemma argC {z : T} (hz : z ≠ cut) : ContinuousAt arg z :=
  continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco 1 (-1 / 2) hz)

private def scale (r : ℝ) (z : T) : T :=
  ((r * arg z : ℝ) : T)

private lemma scale0 (r : ℝ) : scale r 0 = 0 := by simp [scale, arg0]

private lemma scale1 (z : T) : scale 1 z = z := by simp [scale, arg_coe]

private lemma scale_cut (r : I) {z : T} (h : z ≠ cut) : scale r.val z ≠ cut := by
  have h0 : (-1 / 2 : ℝ) < arg z :=
    lt_of_le_of_ne (by simpa [arg] using (AddCircle.equivIco 1 (-1 / 2) z).property.1)
      (fun eq ↦ h ((arg_coe z).symm.trans (congrArg (fun w : ℝ ↦ (w : T)) eq.symm)))
  have h1 : arg z < 1 / 2 := by
    have e := (AddCircle.equivIco 1 (-1 / 2) z).property.2
    change arg z < -1 / 2 + 1 at e; linarith
  by_cases ht : r.val = 0
  · simp [scale, ht, cut_ne]
  have pos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm ht)
  have l : -(1 / 2 : ℝ) < r.val * arg z := by
    nlinarith [mul_pos pos (sub_pos.mpr h0), r.property.2]
  have u : r.val * arg z < 1 / 2 := by
    nlinarith [mul_pos pos (sub_pos.mpr h1), r.property.2]
  intro e
  have q : r.val * arg z = -1 / 2 :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := -1 / 2)
          ⟨by linarith, by linarith⟩ (by constructor <;> norm_num)).mp
      e
  linarith

private def patch (i : Bool) : TopologicalSpace.Opens Rose :=
  ⟨{v | coordinate (!i) v ≠ cut},
    isClosed_singleton.isOpen_compl.preimage (coordinate _).continuous⟩

private lemma hub_in (i : Bool) : hub ∈ patch i := by
  change coordinate (!i) hub ≠ cut
  rw [zcoord]; exact cut_ne

private lemma cover : TopologicalSpace.IsOpenCover patch := by
  apply TopologicalSpace.IsOpenCover.mk; apply top_unique; intro z _
  apply TopologicalSpace.Opens.mem_iSup.mpr; rcases z.property with h | h
  · exact ⟨true, by change z.val.1 ≠ cut; rw [h]; exact cut_ne⟩
  · exact ⟨false, by change z.val.2 ≠ cut; rw [h]; exact cut_ne⟩

private def fromHub (z : Rose) : Path hub z := by
  let U (r : I) :=
    curve false (scale r.val z.val.1) (scale r.val z.val.2)
      (by
        rcases z.property with h | h
        · left; rw [h, scale0]
        · right; rw [h, scale0])
  have c (w : T) : Continuous (fun r : I ↦ scale r.val w) :=
    (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.mul continuous_const)
  exact
    ⟨⟨U, curveC _ (c _) (c _) _⟩,
      Subtype.ext
        (Prod.ext (by simp [U, curve, scale, hub]) (by simp [U, curve, scale, hub])),
      Subtype.ext (Prod.ext (scale1 _) (scale1 _))⟩

private lemma intersect (i j : Bool) :
    IsPathConnected ((patch i : Set Rose) ∩ patch j) := by
  refine ⟨hub, ⟨hub_in _, hub_in _⟩, ?_⟩; intro z h; refine ⟨fromHub z, ?_⟩; intro t
  have keep (k : Bool) (m : z ∈ patch k) : fromHub z t ∈ patch k := by
    cases k <;> exact scale_cut t m
  exact ⟨keep i h.1, keep j h.2⟩

private lemma patch_words (i : Bool)
    (p : Path (⟨hub, hub_in i⟩ : patch i) ⟨hub, hub_in i⟩) :
    FundamentalGroup.map (ContinuousMap.subtypeVal (patch i : Set Rose)) ⟨hub, hub_in i⟩
        (FundamentalGroup.fromPath (.mk p)) ∈
      marking.range := by
  let P : Path hub hub := p.map continuous_subtype_val
  let loop : Path (0 : T) 0 :=
    (P.map (coordinate i).continuous).cast (zcoord i).symm (zcoord i).symm
  let along := (loop.map (axis i).continuous).cast (axis0 i).symm (axis0 i).symm
  let keep (z : I × I) := coordinate i (P z.2)
  let off (z : I × I) := scale (1 - z.1.val) (coordinate (!i) (P z.2))
  have ok (z : I × I) : keep z = 0 ∨ off z = 0 := by
    rcases either_axis i (P z.2) with h | h
    · exact .inl h
    · right; change scale _ _ = _; rw [h, scale0]
  have cc : Continuous (fun t : I ↦ arg (coordinate (!i) (P t))) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := arg) (f := fun t : I ↦ coordinate (!i) (P t)) (x := t)
        (argC (p t).property)
        (((coordinate (!i)).continuous.comp P.continuous).continuousAt)
  let H (z : I × I) := curve i _ _ (ok z)
  have hh : Continuous H :=
    curveC i (((coordinate i).continuous.comp P.continuous).comp continuous_snd)
      ((AddCircle.continuous_mk' 1).comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (cc.comp continuous_snd)))
      _
  have z0 (t : I) : H (0, t) = P t := by
    change curve i _ _ _ = _
    simp only [off, keep, Set.Icc.coe_zero, sub_zero, scale1]; exact restore ..
  have z1 (t : I) : H (1, t) = along t := by
    change curve i _ _ _ = _
    simp only [off, keep, Set.Icc.coe_one, sub_self, scale, zero_mul,
      AddCircle.coe_zero]
    exact line ..
  have ze (s : I) (t : I) (e : t = 0 ∨ t = 1) : H (s, t) = P t := by
    have pt : P t = hub := e.elim (fun h ↦ h ▸ P.source) (fun h ↦ h ▸ P.target)
    change curve i _ _ _ = _; simp only [keep, off, pt, zcoord, scale0]
    exact (line i 0).trans (axis0 i)
  have hom : P.Homotopic along :=
    ⟨{ toFun := H, continuous_toFun := hh, map_zero_left := z0, map_one_left := z1,
        prop' := fun s t e ↦ ze s t e }⟩
  let α := FundamentalGroup.fromPath (.mk loop)
  let β := FundamentalGroup.fromPath (.mk turn)
  have pow : α = β ^ AddCircle.windingNumber α := by
    apply (AddCircle.windingNumberIso (0 : T)).injective; rw [map_zpow]
    apply Multiplicative.toAdd.injective
    change
      AddCircle.windingNumber α = AddCircle.windingNumber α • AddCircle.windingNumber β
    rw [show AddCircle.windingNumber β = 1 from AddCircle.windingNumber_zsmulLoop 0 1]
    simp
  let f := FundamentalGroup.mapOfEq (axis i) (axis0 i)
  have eq : f β = positive i := by
    unfold f β positive petal
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_map]
  have actual : FundamentalGroup.fromPath (.mk along) = f α := by
    unfold along f α
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_map]
  change FundamentalGroup.fromPath (.mk P) ∈ _
  rw [show FundamentalGroup.fromPath (.mk P) = FundamentalGroup.fromPath (.mk along) from
      congrArg FundamentalGroup.fromPath (Quotient.sound hom),
    actual, pow, map_zpow, eq]
  exact marking.range.zpow_mem (pos_mem i) _

private lemma marking_surj : Surjective marking := by
  intro g; obtain ⟨p, h⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain ⟨pieces, eq⟩ :=
    FundamentalGroup.exists_prod_loops_of_openCover patch hub_in cover intersect p
  have good (l : Σ i, Path (⟨hub, hub_in i⟩ : patch i) ⟨hub, hub_in i⟩) :=
    patch_words l.1 l.2
  have m :=
    marking.range.list_prod_mem (l := pieces.map _)
      (fun x hx ↦ by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx; exact good l)
  rw [eq, h] at m; exact m

def roseWords : Word ≃* FundamentalGroup Rose hub :=
  MulEquiv.ofBijective marking ⟨marking_inj, marking_surj⟩

abbrev Total :=
  Drawing.Space letters

abbrev vertex :=
  Drawing.node letters

abbrev segment :=
  Drawing.arc letters

abbrev projection :=
  Drawing.project letters

abbrev edge :=
  Drawing.edge letters

lemma quotient_cover : IsQuotientCoveringMap projection GroupWord :=
  Drawing.regular letters

lemma interval_model :
    IsQuotientMap (Drawing.raw letters) ∧
      ∀ g : GroupWord,
        ∀ i : Bool, segment g i 0 = vertex g ∧ segment g i 1 = vertex (g * letters i) :=
  ⟨Drawing.gluing _, fun g i ↦ ⟨Drawing.arc0 letters g i, Drawing.arc1 letters g i⟩⟩

lemma interval_interiors {g h : GroupWord} {i j : Bool} {t u : Inside} :
    segment g i t.val = segment h j u.val ↔ g = h ∧ i = j ∧ t = u := by
  unfold segment
  rw [Drawing.arcInterior letters g i t, Drawing.arcInterior letters h j u]
  change Sum.inr (α := GroupWord) ((g, i), t) = .inr ((h, j), u) ↔ _
  simp only [Sum.inr.injEq, Prod.mk.injEq, and_assoc]

lemma edge_above (g : GroupWord) (i : Bool) (t : I) :
    projection (segment g i t) = petal i t :=
  Drawing.arc_proj ..

private lemma joined_vertices (g h : GroupWord) (adj : skeleton.Adj g h) :
    Joined (vertex g) (vertex h) := by
  obtain ⟨_, _, ⟨i, rfl⟩, go⟩ := (SimpleGraph.mulCayley_adj' ..).mp adj
  rcases go with e | e
  · rw [← e]; exact ⟨edge g i⟩
  · rw [e]; exact ⟨(edge h i).symm⟩

private lemma reach_vertex (g h : GroupWord) : Joined (vertex g) (vertex h) := by
  obtain ⟨p⟩ := skeleton_tree.connected.preconnected g h
  induction p with
  | nil => exact Joined.refl _
  | cons step p ih => exact (joined_vertices _ _ step).trans ih

instance pathConnected : PathConnectedSpace Total := by
  have go (y : Total) : Joined (vertex 1) y := by
    obtain ⟨⟨⟨g, i⟩, t⟩, rfl⟩ := (Drawing.gluing letters).surjective y
    exact
      (reach_vertex 1 _).trans ⟨((edge g i).subpath 0 t).cast (edge g i).source.symm rfl⟩
  exact ⟨⟨vertex 1⟩, fun u v ↦ (go u).symm.trans (go v)⟩

private def shift : GroupWord →* deck projection := by
  letI := quotient_cover.toContinuousConstSMul
  refine
    {
      toFun := fun g ↦
        ⟨Homeomorph.smul g, funext fun z ↦ quotient_cover.map_smul g (e := z)⟩,
      map_one' := ?_, map_mul' := ?_ }
  · apply Subtype.ext; apply Homeomorph.ext; intro z; change (1 : GroupWord) • z = z
    exact one_smul _ z
  · intro g h; apply Subtype.ext; apply Homeomorph.ext; intro z
    change (g * h) • z = g • h • z; exact mul_smul ..

private lemma shift_vertex (g h : GroupWord) : shift g • vertex h = vertex (g * h) := rfl

def deckEquiv : GroupWord ≃* deck projection := by
  apply MulEquiv.ofBijective shift; constructor
  · intro h g eq; have e := congrArg (fun d : deck projection ↦ d • vertex 1) eq
    rw [shift_vertex, shift_vertex, mul_one, mul_one] at e; exact Sum.inl.inj e
  · intro f
    let y : projection ⁻¹' { hub } := ⟨f • vertex 1, (deck.proj_smul f _).trans rfl⟩
    obtain ⟨g, eq⟩ := (Drawing.fibreLabels letters).surjective y
    refine ⟨g, quotient_cover.isCoveringMap.deck_eq_of_smul_eq (e := vertex 1) ?_⟩
    rw [shift_vertex, mul_one]; exact congrArg Subtype.val eq

/-- **Deck transformations of the doubled-involution rose cover act by left translation.**

Index the full deck group of the Cayley covering for $G=\mathbb Z*C_2$ by the elements of $G$.
The transformation indexed by $h$ sends the point at parameter $t$ on the positive edge $(g,i)$
to parameter $t$ on $(hg,i)$, for both petal labels and also at the endpoints.

Source: Derived here for the Cayley graph posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 30, printed p. 82; the generator-edge convention is on p. 77. -/
lemma deck_on_edges (h g : GroupWord) (i : Bool) (t : I) :
    deckEquiv h • segment g i t = segment (h * g) i t :=
  Drawing.left_arc ..

private lemma lift_eval : FreeGroup.lift letters = eval := by
  apply FreeGroup.ext_hom
  intro i; rw [FreeGroup.lift_apply_of, eval_of]; rfl

lemma closed_words (g : GroupWord) (w : Word) :
    quotient_cover.isCoveringMap.monodromy (roseWords w).asHom
          (Drawing.fibreLabels letters g) =
        Drawing.fibreLabels letters g ↔
      w ∈ squareKernel := by
  change (Drawing.regular letters).isCoveringMap.monodromy (marking w).asHom _ = _ ↔ _
  rw [Drawing.endpoint, lift_eval, (Drawing.fibreLabels letters).injective.eq_iff]
  have e : g * (eval w)⁻¹ = g ↔ eval w = 1 := by simp
  rw [e]; exact PresentedGroup.mk_eq_one_iff

def projected (g : GroupWord) :=
  FundamentalGroup.mapOfEq (x := vertex g) (y := hub)
    (⟨projection, quotient_cover.continuous⟩ : C(Total, Rose))
    (show projection (vertex g) = hub from rfl)

private lemma image (g : GroupWord) :
    (projected g).range = squareKernel.map roseWords.toMonoidHom := by
  ext z
  obtain ⟨w, rfl⟩ := roseWords.surjective z; rw [Subgroup.mem_map_equiv]
  change roseWords w ∈ (projected g).range ↔ roseWords.symm (roseWords w) ∈ _
  rw [roseWords.symm_apply_apply, ← closed_words g]
  exact
    quotient_cover.isCoveringMap.mem_range_mapOfEq_iff_monodromy_eq
      (Drawing.fibreLabels letters g) _

private lemma pow_inv_normal {J : Type*} [Group J] (v : J) :
    Subgroup.normalClosure ({(v⁻¹) ^ 2} : Set J) = Subgroup.normalClosure {v ^ 2} := by
  have sub (h : J) :
    Subgroup.normalClosure ({(h⁻¹) ^ 2} : Set J) ≤ Subgroup.normalClosure {h ^ 2} := by
    apply Subgroup.normalClosure_le_normal; rw [Set.singleton_subset_iff, inv_pow]
    exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _))
  exact le_antisymm (sub _) (by simpa only [inv_inv] using sub v⁻¹)

/-- **The doubled-tree rose covering realizes the normal closure of a petal square.**

Project the based fundamental group of the $\mathbb Z*C_2$ Cayley graph to the fundamental
group of its two-circle rose. Its image, for every marked vertex, is the normal closure of the
square of the positive second petal.

Source: Derived here for the Cayley graph posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 30, printed p. 82; the generator-edge convention is on p. 77. -/
theorem marked_subgroup (g : GroupWord) :
    (projected g).range = Subgroup.normalClosure {positive true ^ 2} := by
  rw [image]
  change squareKernel.map marking = _
  rw [Subgroup.map_normalClosure rels marking marking_surj]
  change Subgroup.normalClosure (marking '' {FreeGroup.of true ^ 2}) = _
  rw [Set.image_singleton, map_pow, mark_of, pow_inv_normal]

private lemma projected_inj (g : GroupWord) : Injective (projected g) := by
  let f : C(Total, Rose) := ⟨projection, quotient_cover.continuous⟩
  have go {z : Rose} (e : f (vertex g) = z) : Injective (FundamentalGroup.mapOfEq f e) := by
    subst z; intro u v eq
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply] at eq
    apply CategoryTheory.End.ext
    apply quotient_cover.isCoveringMap.injective_path_homotopic_map (vertex g) (vertex g)
    simpa only [Path.Homotopic.Quotient.cast_rfl_rfl] using
      congrArg CategoryTheory.End.asHom eq
  exact go rfl

def upstairsBasis (g : GroupWord) :
    FreeGroup Word ≃* FundamentalGroup Total (vertex g) :=
  squareBasis.trans
    ((roseWords.subgroupMap squareKernel).trans
      ((MulEquiv.subgroupCongr (image g).symm).trans
        (MonoidHom.ofInjective (projected_inj g)).symm))

lemma projected_letter (g : GroupWord) (v : Word) :
    projected g (upstairsBasis g (FreeGroup.of v)) =
      roseWords (liftRail v * FreeGroup.of true ^ 2 * (liftRail v)⁻¹) := by
  rw [← square_letter]; let f := MonoidHom.ofInjective (projected_inj g)
  change (f (f.symm _)).val = _; rw [f.apply_symm_apply]; rfl

private lemma return_b (g : GroupWord) : g * b * b = g := by
  rw [mul_assoc, ← pow_two, b_sq, mul_one]

private lemma other {g : GroupWord} : g ≠ g * b := fun h ↦
  b_ne_one (mul_left_cancel (h.symm.trans (mul_one _).symm))

def bigon (g : GroupWord) : Path (vertex g) (vertex g) :=
  ((edge g true).trans (edge (g * b) true)).cast rfl (congrArg vertex (return_b g).symm)

/-- **The two positive involution steps have disjoint interiors in the rose covering.**

In the Cayley rose cover for $\mathbb Z*C_2=\langle a,b\mid b^2=1\rangle$, every interior point
on the forward $b$-edge from $g$ is different from every interior point on the forward $b$-edge
from $gb$. Only their endpoints are shared.

Source: Derived here for the Cayley graph posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 30, printed p. 82; the generator-edge convention is on p. 77. -/
lemma distinct_sides (g : GroupWord) (u v : Inside) :
    segment g true u.val ≠ segment (g * b) true v.val := fun h ↦
  other ((interval_interiors.mp h).1)

/-- **Going forward along both involution edges projects to the positive square.**

In the Cayley rose covering for $G=\langle a,b\mid b^2=1\rangle$, first traverse the positive
$b$-edge from $g$ to $gb$, then the separate positive $b$-edge from $gb$ to $g$. The projected
loop class is the square of the positive $b$-petal in the base rose.

Source: Derived here for the Cayley graph posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 30, printed p. 82; the generator-edge convention is on p. 77. -/
lemma bigon_class (g : GroupWord) :
    projected g (FundamentalGroup.fromPath (.mk (bigon g))) = positive true ^ 2 := by
  let f : C(Total, Rose) := ⟨projection, quotient_cover.continuous⟩
  have eq : ((bigon g).map f.continuous) = (petal true).trans (petal true) := by
    apply Path.ext; funext t
    change
      projection (((edge g true).trans (edge (g * letters true) true)) t) =
        ((petal true).trans (petal true)) t
    rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> exact edge_above ..
  rw [projected, FundamentalGroup.mapOfEq_apply, pow_two, FundamentalGroup.mul_def]
  apply CategoryTheory.End.ext
  change
    ((Path.Homotopic.Quotient.mk (bigon g)).map f).cast
        (show hub = f (vertex g) from rfl) (show hub = f (vertex g) from rfl) =
      (Path.Homotopic.Quotient.mk (petal true)).trans
        (Path.Homotopic.Quotient.mk (petal true))
  rw [← Path.Homotopic.Quotient.mk_map, eq]
  exact
    (Path.Homotopic.Quotient.cast_rfl_rfl (.mk ((petal true).trans (petal true)))).trans
      (Path.Homotopic.Quotient.mk_trans ..)

private def incident (g : GroupWord) :=
  { e : GroupWord × Bool // e.1 = g ∨ e.1 * letters e.2 = g }

private def incidentFrom (g : GroupWord) (p : Bool × Bool) : incident g :=
  if p.1 then ⟨(g * (letters p.2)⁻¹, p.2), .inr (inv_mul_cancel_right ..)⟩
  else ⟨(g, p.2), .inl rfl⟩

private lemma step_ne (g : GroupWord) (i : Bool) : g * letters i ≠ g := by
  apply Ne.symm
  apply SimpleGraph.Adj.ne; apply (neighbors g (g * letters i)).mpr; cases i
  · exact .inl rfl
  · exact .inr (.inr rfl)

lemma valence (g : GroupWord) :
    Nat.card { e : GroupWord × Bool // e.1 = g ∨ e.1 * letters e.2 = g } = 4 := by
  classical
  have no (j : Bool) : g * (letters j)⁻¹ ≠ g := fun e ↦
    step_ne g j ((congrArg (· * letters j) e.symm).trans (inv_mul_cancel_right ..))
  let f (e : incident g) := (decide (e.val.1 ≠ g), e.val.2)
  let E : incident g ≃ Bool × Bool :=
    { toFun := f, invFun := incidentFrom g,
      left_inv := by
        rintro ⟨⟨v, j⟩, h⟩; by_cases z : v = g
        · subst v; apply Subtype.ext; simp [f, incidentFrom]
        · apply Subtype.ext
          have eq : g * (letters j)⁻¹ = v := (eq_mul_inv_iff_mul_eq.mpr (h.resolve_left z)).symm
          simp [f, incidentFrom, z, eq],
      right_inv := by rintro ⟨k, j⟩; cases k <;> simp [f, incidentFrom, no] }
  exact (Nat.card_congr E).trans (by rw [Nat.card_eq_fintype_card]; decide)

private def invertLetters (J : Type) : FreeGroup J ≃* FreeGroup J := by
  let f := FreeGroup.lift (fun j : J ↦ (FreeGroup.of j)⁻¹)
  have eq : f.comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro j
    change f (f (FreeGroup.of j)) = FreeGroup.of j; simp [f]
  exact
    { f with
      invFun := f
      left_inv := DFunLike.congr_fun eq
      right_inv := DFunLike.congr_fun eq }

def bigonBasis (g : GroupWord) : FreeGroup Pairs ≃* FundamentalGroup Total (vertex g) :=
  (invertLetters _).trans ((FreeGroup.freeGroupCongr pairs).trans (upstairsBasis g))

lemma based_bigon_word (g : GroupWord) (r : Pairs) :
    projected g (bigonBasis g (FreeGroup.of r)) =
      roseWords (liftRail (pairs r)) * positive true ^ 2 *
        (roseWords (liftRail (pairs r)))⁻¹ := by
  let v := pairs r
  have invL : invertLetters Pairs (FreeGroup.of r) = (FreeGroup.of r)⁻¹ :=
    FreeGroup.lift_apply_of
  change
    projected g
        (upstairsBasis g
          (FreeGroup.freeGroupCongr pairs (invertLetters Pairs (FreeGroup.of r)))) =
      _
  rw [invL, map_inv, FreeGroup.freeGroupCongr_apply,
    show FreeGroup.map pairs (FreeGroup.of r) = FreeGroup.of (pairs r) from rfl, map_inv,
    map_inv, projected_letter, map_mul, map_mul, map_pow, map_inv]
  change _ = (roseWords (liftRail v)) * positive true ^ 2 * (roseWords (liftRail v))⁻¹
  rw [show roseWords (FreeGroup.of true) = (positive true)⁻¹ from mark_of _]
  dsimp only [v]; group

private def projC : C(Total, Rose) :=
  ⟨projection, quotient_cover.continuous⟩

private def liftAt (w : Word) : Path.Homotopic.Quotient (vertex 1) (vertex (eval w)) := by
  let e := Drawing.fibreLabels letters 1; let p := (roseWords w⁻¹).asHom
  have h :
    quotient_cover.isCoveringMap.monodromy p e = Drawing.fibreLabels letters (eval w) := by
    change
      (Drawing.regular letters).isCoveringMap.monodromy (marking w⁻¹).asHom
          (Drawing.fibreLabels letters 1) =
        _
    rw [Drawing.endpoint, lift_eval, map_inv, inv_inv, one_mul]
  exact
    (quotient_cover.isCoveringMap.liftPathQuotient p e).cast rfl
      (congrArg Subtype.val h).symm

private lemma liftAt_map (w : Word) : (liftAt w).map projC = (roseWords w⁻¹).asHom := by
  let p := (roseWords w⁻¹).asHom; let e := Drawing.fibreLabels letters 1
  let q := quotient_cover.isCoveringMap.liftPathQuotient p e
  have H {a b a1 b1 : Total} (v : Path.Homotopic.Quotient a b) (h : a1 = a)
    (k : b1 = b) : (v.cast h k).map projC ≍ v.map projC := by
    rw [Path.Homotopic.Quotient.map_cast]; exact Path.Homotopic.Quotient.cast_heq ..
  apply eq_of_heq; refine (H q (a1 := vertex 1) (b1 := vertex (eval w)) rfl ?_).trans ?_
  have k := quotient_cover.isCoveringMap.map_liftPathQuotient p e
  change q.map projC = _ at k; rw [k]; exact Path.Homotopic.Quotient.cast_heq ..

private lemma mapT {a b c : Total} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) :
    (p.trans q).map projC = (p.map projC).trans (q.map projC) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.mk_map]

private lemma mapS {a b : Total} (p : Path.Homotopic.Quotient a b) :
    p.symm.map projC = (p.map projC).symm := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map, ←
    Path.map_symm, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_map]

/-- **The bigons give a marked free basis of the fundamental group of the doubled tree.**

In the $\mathbb Z*C_2$ rose cover, index a free basis of the fundamental group at the identity
vertex by the left cosets of $\langle b\rangle$. For each coset, its basis element follows a
path to a representative, traverses the two positive involution edges there, and returns along
the reverse path. Thus the basis loops are the actual bigons with paths to the basepoint.

Source: Derived here for the Cayley graph posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 30, printed p. 82; the generator-edge convention is on p. 77. -/
lemma based_bigon (r : Pairs) :
    ∃ (v : GroupWord) (p : Path.Homotopic.Quotient (vertex 1) (vertex v)),
      QuotientGroup.mk v = r ∧
        (bigonBasis 1 (FreeGroup.of r)).asHom = (p.trans (.mk (bigon v))).trans p.symm := by
  let w := liftRail (pairs r); let v := eval w; let p := liftAt w
  refine ⟨v, p, pairs.injective (pair_at _), ?_⟩
  have inj :=
    quotient_cover.isCoveringMap.injective_path_homotopic_map (vertex 1) (vertex 1)
  apply inj
  have side (u : GroupWord) (q : FundamentalGroup Total (vertex u)) :
    q.asHom.map projC = (projected u q).asHom := by
    rw [projected, FundamentalGroup.mapOfEq_apply]
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
  change
    (bigonBasis 1 (FreeGroup.of r)).asHom.map projC =
      (_ : Path.Homotopic.Quotient _ _).map projC
  rw [side, based_bigon_word, mapT, mapT, mapS]
  change
    _ =
      ((p.map projC).trans
            ((FundamentalGroup.fromPath (.mk (bigon v))).asHom.map projC)).trans
        _
  rw [side, bigon_class, show p.map projC = (roseWords w⁻¹).asHom from liftAt_map _,
    map_inv]
  change _ = (((roseWords w)⁻¹).asHom.trans (positive true ^ 2).asHom).trans _
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
  change
    ((roseWords w)⁻¹).asHom.trans ((positive true ^ 2).asHom.trans (roseWords w).asHom) =
      ((((roseWords w)⁻¹).asHom).trans (positive true ^ 2).asHom).trans
        (((roseWords w)⁻¹)⁻¹).asHom
  rw [inv_inv, Path.Homotopic.Quotient.trans_assoc]

/-- **The Cayley graph of the free product of ℤ and C₂ is a tree with doubled involution edges.**

For $G=\langle a,b\mid b^2=1\rangle$, glue a positive $a$-interval and a positive $b$-interval
at every group element. The projection to the two-circle rose is a quotient covering with group
$G$. The underlying simple graph is a trivalent tree; counting the distinct interval edges
gives valence four. The only edge between $g$ and $ga$ is $(g,a)$, whereas both $(g,b)$ and
$(gb,b)$ join $g$ to $gb$, with no other edge between that pair.

Source: The Cayley graph is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 30, printed p. 82; the generator-edge convention is on p. 77. -/
theorem drawing :
    IsQuotientCoveringMap projection GroupWord ∧ IsQuotientMap (Drawing.raw letters) ∧
    (∀ g i, segment g i 0 = vertex g ∧ segment g i 1 = vertex (g * letters i) ∧
      ∀ t, projection (segment g i t) = petal i t) ∧
    skeleton.IsTree ∧ (∀ g, Nat.card (skeleton.neighborSet g) = 3) ∧
    (∀ g, Nat.card {e : GroupWord × Bool // e.1 = g ∨ e.1 * letters e.2 = g} = 4) ∧
    ∀ g e, (Link e g (g * a) ↔ e = (g, false)) ∧
      (Link e g (g * b) ↔ e = (g, true) ∨ e = (g * b, true)) :=
  ⟨quotient_cover, interval_model.1, fun g i ↦
    ⟨(interval_model.2 g i).1, (interval_model.2 g i).2, edge_above g i⟩,
    skeleton_tree, trivalent, valence, fun g e ↦ ⟨single e g, doubled e g⟩⟩

lemma infinite_sheets (v : Rose) : Infinite (projection ⁻¹' { v }) := by
  obtain ⟨z, h⟩ := quotient_cover.surjective v
  exact (quotient_cover.fiberEquivGroup ⟨z, h⟩).infinite_iff.mpr inferInstance

end InvolutionRose
