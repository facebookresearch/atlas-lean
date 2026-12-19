/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.Projectivization
public import MathlibExt.Topology.Homotopy.SphereSimplyConnected
public import MathlibExt.Topology.Sphere.StandardCover
public import MathlibExt.Topology.Convenient.QuotientProduct
public import MathlibExt.Topology.Covering.Lemmas
public import MathlibExt.Topology.Covering.UniversalCover
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Tactic

/-! # Gluing the covering spheres of two projective planes -/

public section

noncomputable section
open Set Topology Function Metric AlgebraicTopology
open scoped LinearAlgebra.Projectivization
namespace ProjectiveWedge
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Set.Elem (Metric.sphere (0 : E₃) 1)
local notation "P" => Projectivization ℝ E₃
local notation "I" => unitInterval

def line : C(S, P) :=
  ⟨fun z ↦ Projectivization.mk ℝ z.val (ne_zero_of_mem_unit_sphere z),
    Projectivization.continuous_mk continuous_subtype_val _⟩

private lemma line_eq (z y : S) : line z = line y ↔ z = y ∨ z = -y := by
  constructor
  · intro e; obtain ⟨c, h⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp e
    have n : |c| = 1 := by
      simpa [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.property,
        mem_sphere_zero_iff_norm.mp y.property] using congrArg norm h
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp n with rfl | rfl
    · left; apply Subtype.ext; simpa using h.symm
    · right; apply Subtype.ext; simpa using h.symm
  · rintro (rfl | rfl)
    · rfl
    · exact (Projectivization.mk_eq_mk_iff' ..).mpr ⟨-1, neg_one_smul ..⟩

private lemma line_onto : Surjective line :=
  Projectivization.exists_mk_sphere_eq

local notation "N" => northPt 2
abbrev Base :=
  { b : P × P // b.1 = line N ∨ b.2 = line N }

def origin : Base :=
  ⟨(line N, line N), Or.inl rfl⟩

def side : Bool → C(P, Base)
  | false =>
    ⟨fun x ↦ ⟨(x, line N), Or.inr rfl⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  | true =>
    ⟨fun x ↦ ⟨(line N, x), Or.inl rfl⟩,
      (continuous_const.prodMk continuous_id).subtype_mk _⟩

private lemma side_inj (k : Bool) : Injective (side k) := by
  cases k
  · exact fun _ _ h ↦ congrArg (fun b : Base ↦ b.val.1) h
  · exact fun _ _ h ↦ congrArg (fun b : Base ↦ b.val.2) h

local notation "R" => Bool × S
private def place (r : R) :=
  side r.1 (line r.2)

private lemma mark (k : Bool) : place (k, N) = origin := by cases k <;> rfl

private lemma ant (k : Bool) (z : S) : place (k, -z) = place (k, z) :=
  congrArg (side k) ((line_eq ..).mpr (Or.inr rfl))

private lemma placeQ : IsQuotientMap place := by
  have c : Continuous place :=
    continuous_prod_of_discrete_left.mpr fun k ↦ (side k).continuous.comp line.continuous
  apply c.isClosedMap.isQuotientMap c; rintro ⟨⟨x, y⟩, h⟩; rcases h with hx | hy
  · change x = line N at hx; obtain ⟨z, rfl⟩ := line_onto y
    exact ⟨(true, z), Subtype.ext (Prod.ext hx.symm rfl)⟩
  · change y = line N at hy; obtain ⟨z, rfl⟩ := line_onto x
    exact ⟨(false, z), Subtype.ext (Prod.ext rfl hy.symm)⟩

private instance sphereLPC : LocallyPathConnectedSpace S :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _

instance baseLPC : LocallyPathConnectedSpace Base :=
  placeQ.locallyPathConnectedSpace

private lemma same_place {k l : Bool} {z w : S} (h : place (k, z) = place (l, w)) :
    (k = l ∧ line z = line w) ∨ (line z = line N ∧ line w = line N) := by
  cases k <;> cases l
  · exact .inl ⟨rfl, congrArg (fun x : Base ↦ x.val.1) h⟩
  · exact
      .inr
        ⟨congrArg (fun x : Base ↦ x.val.1) h, (congrArg (fun x : Base ↦ x.val.2) h).symm⟩
  · exact
      .inr
        ⟨congrArg (fun x : Base ↦ x.val.2) h, (congrArg (fun x : Base ↦ x.val.1) h).symm⟩
  · exact
      .inl
        ⟨rfl, congrArg (fun x : Base ↦ x.val.2) h⟩

-- Choose a unit representative separately for each line, with the common mark prescribed.
private def pick (p : P) : S := by
  classical exact if p = line N then N else (line_onto p).choose

private lemma pick_at : pick (line N) = N := by simp [pick]

private lemma pick_over (p : P) : line (pick p) = p := by
  unfold pick; split_ifs with h
  · exact h.symm
  · exact (line_onto p).choose_spec

private lemma pick_cases (z : S) : z = pick (line z) ∨ z = -pick (line z) :=
  (line_eq ..).mp (pick_over _).symm

variable {F : Type*} (a : Bool → Equiv.Perm F) (ha : ∀ k i, a k (a k i) = i)

private def orient (k : Bool) (z : S) : Equiv.Perm F :=
  if z = pick (line z) then 1 else a k

def key (p : R × F) :=
  (place p.1, orient a p.1.1 p.1.2 p.2)

include ha in
private lemma orient_flip (k : Bool) (z : S) (i : F) :
    orient a k (-z) i = orient a k z (a k i) := by
  have ln := (line_eq (-z) z).mpr (.inr rfl); unfold orient; rw [ln]
  rcases pick_cases z with eq | eq
  · rw [← eq]
    simp [Ne.symm (ne_neg_of_mem_unit_sphere ℝ z)]
  · have n : z ≠ pick (line z) := fun h ↦
      ne_neg_of_mem_unit_sphere ℝ z (eq.trans (congrArg Neg.neg h.symm))
    rw [ite_eq_right n, ite_eq_left (by exact (congrArg Neg.neg eq).trans (neg_neg _)),
      ha]
    rfl

def Model :=
  Quotient (Setoid.ker (key a))

instance modelTopology [TopologicalSpace F] : TopologicalSpace (Model a) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (key a))))

def globe (k : Bool) (i : F) (z : S) : Model a :=
  Quotient.mk _ ((k, z), i)

private def raw (p : R × F) : Model a :=
  Quotient.mk _ p

private lemma rawQ [TopologicalSpace F] : IsQuotientMap (raw a) :=
  isQuotientMap_quotient_mk'

private lemma key_onto : Surjective (key a) := by
  rintro ⟨x, i⟩
  obtain ⟨p, rfl⟩ := placeQ.surjective x
  exact ⟨(p, (orient a p.1 p.2).symm i), Prod.ext rfl ((orient ..).apply_symm_apply i)⟩

private def readKey : Model a ≃ Base × F :=
  Setoid.quotientKerEquivOfSurjective _ (key_onto a)

def projection (x : Model a) : Base :=
  (readKey a x).1

private lemma proj_cont [TopologicalSpace F] : Continuous (projection a) :=
  (rawQ a).continuous_iff.mpr (placeQ.continuous.comp continuous_fst)

lemma project_globe (k : Bool) (i : F) (z : S) :
    projection a (globe a k i z) = side k (line z) := by rfl

lemma globe_cont [TopologicalSpace F] (k : Bool) (i : F) : Continuous (globe a k i) :=
  (rawQ a).continuous.comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)

include ha in
lemma globe_flip (k : Bool) (i : F) (z : S) : globe a k i (-z) = globe a k (a k i) z :=
  Quotient.sound (Prod.ext (ant k z) (orient_flip a ha k z i))

def vertex (i : F) :=
  globe a false i N

lemma globe_mark (k : Bool) (i : F) : globe a k i N = vertex a i := by
  apply Quotient.sound
  exact Prod.ext ((mark k).trans (mark false).symm) (by simp [key, orient, pick_at])

lemma vertex_proj (i : F) : projection a (vertex a i) = origin := by rfl

def label (x : Base) : F ≃ projection a ⁻¹' {x} :=
  { toFun i := ⟨(readKey a).symm (x, i), congrArg Prod.fst ((readKey a).apply_symm_apply _)⟩
    invFun z := (readKey a z.val).2
    left_inv _ := congrArg Prod.snd ((readKey a).apply_symm_apply _)
    right_inv z :=
      Subtype.ext
        ((readKey a).injective
          (((readKey a).apply_symm_apply _).trans (Prod.ext z.property.symm rfl))) }

lemma label_vertex (i : F) : (label a origin i).val = vertex a i := by
  apply (readKey a).injective
  rw [show readKey a (label a origin i).val = (origin, i) from
      (readKey a).apply_symm_apply _]
  exact Prod.ext rfl (by change i = orient a false N i; simp [orient, pick_at])

private abbrev Form :=
  E₃ →L[ℝ] ℝ

private def patch (L : Form) : Set Base :=
  {x | x.val.1 ∈ Projectivization.affineOpen L ∧ x.val.2 ∈ Projectivization.affineOpen L}

private lemma patch_open (L : Form) : IsOpen (patch L) :=
  ((Projectivization.isOpen_affineOpen L).preimage
        (continuous_fst.comp continuous_subtype_val)).inter
    ((Projectivization.isOpen_affineOpen L).preimage
      (continuous_snd.comp continuous_subtype_val))

private lemma in_patch (L : Form) (hn : 0 < L (northPt 2).val) (k : Bool) (z : S) :
    place (k, z) ∈ patch L ↔ L z.val ≠ 0 := by
  have read (v : S) : line v ∈ Projectivization.affineOpen L ↔ L v.val ≠ 0 :=
    Projectivization.mk_mem_affineOpen ..
  cases k
  · change _ ∧ _ ↔ _; exact (and_iff_left ((read N).mpr hn.ne')).trans (read z)
  · change _ ∧ _ ↔ _; exact (and_iff_right ((read N).mpr hn.ne')).trans (read z)

private lemma charts (x : Base) : ∃ L : Form, 0 < L (northPt 2).val ∧ x ∈ patch L := by
  obtain ⟨⟨k, z⟩, rfl⟩ := placeQ.surjective x; let c : Form := EuclideanSpace.proj 2
  have cn : c (northPt 2).val = 1 := by simp [c, northPt]
  by_cases h : c z.val = 0
  · have nz : ∃ i : Fin 3, z.val i ≠ 0 := by
      by_contra! he
      exact ne_zero_of_mem_unit_sphere z (by ext i; exact he i)
    obtain ⟨i, hi⟩ := nz; have ne : i ≠ 2 := by rintro rfl; exact hi h
    let L := c + EuclideanSpace.proj i
    have pos : 0 < L (northPt 2).val := by
      change 0 < c (northPt 2).val + (northPt 2).val i; rw [cn]
      simp [northPt, ne]
    exact
      ⟨L, pos,
        (in_patch _ pos _ _).mpr
          (by change c z.val + z.val i ≠ 0; rw [h, zero_add]; exact hi)⟩
  · have pos : 0 < c (northPt 2).val := by rw [cn]; norm_num
    exact ⟨c, pos, (in_patch _ pos _ _).mpr h⟩

private def flag (L : Form) (p : R) : Equiv.Perm F :=
  if 0 < L p.2.val then 1 else a p.1

include ha in
private lemma normalize (L : Form) (k : Bool) (z : S) (i : F) (nz : L z.val ≠ 0) :
    flag a L (k, z) i = flag a L (k, pick (line z)) (orient a k z i) := by
  have h := pick_cases z; rcases h with h | h
  · simp [flag, orient, ← h]
  · have ne : z ≠ pick (line z) := fun e ↦
      ne_neg_of_mem_unit_sphere ℝ z (h.trans (congrArg Neg.neg e.symm))
    have e : L (pick (line z)).val = -L z.val := by
      rw [show (pick (line z)).val = -z.val from
          congrArg Subtype.val ((congrArg Neg.neg h).trans (neg_neg _)).symm,
        map_neg]
    unfold orient flag; rw [ite_eq_right ne]; dsimp only [Prod.fst, Prod.snd]; rw [e]
    rcases lt_or_gt_of_ne nz with l | l <;> simp [l, l.not_gt, ha]

variable [TopologicalSpace F] [DiscreteTopology F]

private abbrev RawPatch (L : Form) :=
  place ⁻¹' patch L

private def changeLabel (L : Form) (p : RawPatch L × F) :=
  (p.1, flag a L p.1.val p.2)

private lemma continuous_change (L : Form) (pos : 0 < L (northPt 2).val) :
    Continuous (changeLabel a L) := by
  apply Continuous.prodMk continuous_fst; apply continuous_iff_continuousAt.mpr; intro p
  let c (p : RawPatch L × F) := L p.1.val.2.val
  have C : Continuous c :=
    L.continuous.comp
      (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
  have nz : c p ≠ 0 := (in_patch L pos _ _).mp p.1.property
  have perm : Continuous (fun p : RawPatch L × F ↦ a p.1.val.1 p.2) :=
    (continuous_of_discreteTopology (f := fun z : Bool × F ↦ a z.1 z.2)).comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)
  rcases lt_or_gt_of_ne nz with h | h
  · apply perm.continuousAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt C continuous_const).mem_nhds h] with v hv
    change (if 0 < c v then (1 : Equiv.Perm F) else a v.1.val.1) v.2 = _
    rw [ite_eq_right hv.not_gt]
  · apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const C).mem_nhds h] with v hv
    change (if 0 < c v then (1 : Equiv.Perm F) else a v.1.val.1) v.2 = v.2
    rw [ite_eq_left hv]; rfl

include ha in
private lemma evenly (L : Form) (pos : 0 < L (northPt 2).val) (x : Base)
    (hx : x ∈ patch L) : IsEvenlyCovered (projection a) x F := by
  let V := patch L; let QR := V.restrictPreimage place
  let F₁ : C(RawPatch L × F, (projection a) ⁻¹' V) :=
    ⟨fun p ↦ ⟨raw a (p.1.val, p.2), p.1.property⟩,
      ((rawQ a).continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              continuous_snd)).subtype_mk
        _⟩
  let cv : RawPatch L × F ≃ₜ raw a ⁻¹' ((projection a) ⁻¹' V) :=
    { toFun p := ⟨(p.1.val, p.2), p.1.property⟩
      invFun p := (⟨p.val.1, p.property⟩, p.val.2)
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val) }
  have q1 : IsQuotientMap F₁ :=
    ((rawQ a).restrictPreimage_isOpen ((patch_open L).preimage (proj_cont a))).comp
      cv.isQuotientMap
  have invol (p : RawPatch L × F) : changeLabel a L (changeLabel a L p) = p := by
    rcases p with ⟨v, i⟩; apply congrArg (Prod.mk v)
    change flag a L v.val (flag a L v.val i) = i; unfold flag; split_ifs
    · rfl
    · exact ha _ _
  let hc : RawPatch L × F ≃ₜ RawPatch L × F :=
    ⟨⟨_, _, invol, invol⟩, continuous_change a L pos, continuous_change a L pos⟩
  have q2 : IsQuotientMap (Prod.map QR (id : F → F) ∘ hc) :=
    ((placeQ.restrictPreimage_isOpen (patch_open L)).prodMap_left (K := F)).comp
      hc.isQuotientMap
  let F₂ : C(RawPatch L × F, V × F) := ⟨_, q2.continuous⟩
  have same (x y : RawPatch L × F) : F₁ x = F₁ y ↔ F₂ x = F₂ y :=
    by
    rcases x with ⟨⟨⟨k, z⟩, hx⟩, i⟩; rcases y with ⟨⟨⟨l, w⟩, hy⟩, j⟩
    rw [Subtype.ext_iff, Prod.ext_iff]
    change
      raw a ((k, z), i) = raw a ((l, w), j) ↔
        (⟨place (k, z), hx⟩ : V) = ⟨place (l, w), hy⟩ ∧
          flag a L (k, z) i = flag a L (l, w) j
    rw [Subtype.ext_iff]
    change
      (@Quotient.mk _ (Setoid.ker (key a)) ((k, z), i) = Quotient.mk _ ((l, w), j)) ↔ _
    rw [Quotient.eq]; change (_, _) = (_, _) ↔ _; rw [Prod.mk.injEq]
    apply and_congr_right; intro e
    rw [normalize a ha L k z i ((in_patch L pos k z).mp hx),
      normalize a ha L l w j ((in_patch L pos l w).mp hy)]
    rcases same_place e with ⟨rfl, lw⟩ | ⟨az, bz⟩
    · rw [lw]; exact (flag a L _).injective.eq_iff.symm
    · rw [az, bz, pick_at]; simp [flag, pos]
  have q2' : IsQuotientMap F₂ := q2
  let H : (projection a) ⁻¹' V ≃ₜ V × F :=
    (q1.homeomorph.symm.trans (Homeomorph.Quotient.congrRight same)).trans q2'.homeomorph
  refine
    ⟨inferInstance, V, hx, patch_open _, (patch_open _).preimage (proj_cont a), H, ?_⟩
  intro y; obtain ⟨p, rfl⟩ := q1.surjective y
  have eq : H (F₁ p) = F₂ p :=
    by
    change
      q2'.homeomorph
          ((Homeomorph.Quotient.congrRight (r := Setoid.ker F₁) (r' := Setoid.ker F₂)
              same)
            (q1.homeomorph.symm (F₁ p))) =
        _
    rw [show q1.homeomorph.symm (F₁ p) = Quotient.mk _ p from
        q1.homeomorph.symm_apply_eq.mpr rfl]
    rfl
  exact congrArg (fun v : V × F ↦ v.1.val) eq

include ha in
/-- **Two sheet involutions define a covering of the wedge of two projective planes.**

Let each ordered summand act by an involution on a discrete set of sheets. Glue the north
poles on equally labelled sheets at the wedge point, identifying the antipode of a point on a
sphere with that point on the sheet selected by the corresponding involution. The map sending
each unit vector to its line on the corresponding summand evenly covers every base point, with
that set of sheets.

Source: Derived here for the classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 14, printed p. 80. -/
theorem covering (x : Base) : IsEvenlyCovered (projection a) x F := by
  obtain ⟨L, j, h⟩ := charts x; exact evenly a ha L j x h

/-! ## Reconstruct a cover from its two antipodal transitions -/

include ha in
lemma modelCover : IsCoveringMap (projection a) := fun x ↦
  (covering a ha x).to_isEvenlyCovered_preimage

private instance sphereSC : SimplyConnectedSpace S :=
  simplyConnectedSpace_sphere_of_three_le_finrank (by simp)

variable {E : Type*} [TopologicalSpace E] {p : E → Base} (hp : IsCoveringMap p)

local notation "Sheet" p:arg => Set.Elem (p ⁻¹' singleton origin)
private def face (k : Bool) :=
  (side k).comp line

def lifted (k : Bool) (i : Sheet p) : C(S, E) :=
  (hp.existsUnique_continuousMap_lifts (face k) N i.val
      (i.property.trans (mark k).symm)).exists.choose

private lemma lift_north (k : Bool) (i : Sheet p) : lifted hp k i N = i.val :=
  (hp.existsUnique_continuousMap_lifts (face k) N i.val
        (i.property.trans (mark k).symm)).exists.choose_spec.1

private lemma lift_over (k : Bool) (i : Sheet p) (z : S) :
    p (lifted hp k i z) = place (k, z) :=
  congrFun
    (hp.existsUnique_continuousMap_lifts (face k) N i.val
          (i.property.trans (mark k).symm)).exists.choose_spec.2
    z

private def mate (k : Bool) (i : Sheet p) : Sheet p :=
  ⟨lifted hp k i (-N), (lift_over ..).trans ((ant k N).trans (mark k))⟩

private lemma lift_mate (k : Bool) (i : Sheet p) (z : S) :
    lifted hp k (mate hp k i) z = lifted hp k i (-z) := by
  have e :=
    hp.eq_of_comp_eq (lifted hp k (mate hp k i)).continuous
      ((lifted hp k i).continuous.comp continuous_neg)
      (funext fun z ↦
        (lift_over ..).trans ((ant k z).symm.trans (lift_over hp k i (-z)).symm))
      N (lift_north hp k _)
  exact congrFun e z

private lemma mate_twice (k : Bool) (i : Sheet p) : mate hp k (mate hp k i) = i := by
  apply Subtype.ext; change lifted hp k (mate hp k i) (-N) = _
  rw [lift_mate, neg_neg, lift_north]

def step (k : Bool) : Equiv.Perm (Sheet p) :=
  ⟨mate hp k, mate hp k, mate_twice hp k, mate_twice hp k⟩

lemma step_twice (k : Bool) (i : Sheet p) : step hp k (step hp k i) = i :=
  mate_twice ..

private lemma lift_inj (k : Bool) (z : S) :
    Injective (fun i : Sheet p ↦ lifted hp k i z) := by
  intro i j eq
  have h :=
    hp.eq_of_comp_eq (lifted hp k i).continuous (lifted hp k j).continuous
      (funext fun u ↦ (lift_over hp k i u).trans (lift_over hp k j u).symm) z eq
  exact
    Subtype.ext
      ((lift_north hp k i).symm.trans ((congrFun h N).trans (lift_north hp k j)))

private lemma lift_onto (k : Bool) (z : S) (y : E) (hy : p y = place (k, z)) :
    ∃ i : Sheet p, lifted hp k i z = y := by
  obtain ⟨L, h, eq⟩ := (hp.existsUnique_continuousMap_lifts (face k) z y hy).exists
  let i : Sheet p := ⟨L N, (congrFun eq N).trans (mark k)⟩
  refine
    ⟨i,
      (congrFun
            (hp.eq_of_comp_eq (lifted hp k i).continuous L.continuous
              (funext fun u ↦ (lift_over hp k i u).trans (congrFun eq u).symm) N
              (lift_north hp k i))
            z).trans
        h⟩

private lemma lift_orient (k : Bool) (i : Sheet p) (z : S) :
    lifted hp k i z = lifted hp k (orient (step hp) k z i) (pick (line z)) := by
  rcases pick_cases z with e | e
  · unfold orient; rw [ite_eq_left e]; exact congrArg (lifted hp k i) e
  · have ne : z ≠ pick (line z) := fun h ↦
      ne_neg_of_mem_unit_sphere ℝ z (e.trans (congrArg Neg.neg h.symm))
    unfold orient; rw [ite_eq_right ne]
    exact (congrArg (lifted hp k i) e).trans (lift_mate hp k i _).symm

private def evaluate (x : R × Sheet p) : E :=
  lifted hp x.1.1 x.2 x.1.2

private lemma lift_kernel (x y : R × Sheet p) :
    evaluate hp x = evaluate hp y ↔ key (step hp) x = key (step hp) y := by
  obtain ⟨⟨k, z⟩, i⟩ := x; obtain ⟨⟨l, w⟩, j⟩ := y
  change lifted hp k i z = lifted hp l j w ↔ (_, _) = (_, _); rw [Prod.mk.injEq]
  have same (e : place (k, z) = place (l, w)) :
    lifted hp k i z = lifted hp l j w ↔
      orient (step hp) k z i = orient (step hp) l w j :=
    by
    rw [lift_orient hp k i z, lift_orient hp l j w]
    rcases same_place e with ⟨rfl, lw⟩ | ⟨az, bz⟩
    · rw [lw]; exact (lift_inj hp k _).eq_iff
    · rw [az, bz, pick_at, lift_north, lift_north]; exact Subtype.val_injective.eq_iff
  constructor
  · intro h
    have e :=
      (lift_over hp k i z).symm.trans ((congrArg p h).trans (lift_over hp l j w))
    exact ⟨e, (same e).mp h⟩
  · rintro ⟨e, h⟩; exact (same e).mpr h

/-- **A cover of the projective-plane wedge is determined by its two antipodal transitions.**

For any covering of the ordered wedge, take its fibre at the wedge point. Each summand gives
an involution by lifting its sphere of unit vectors from a marked sheet at the north pole and
reading the sheet at the south pole. The model for these two involutions is homeomorphic to
the given total space.

Source: Derived here for the classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 14, printed p. 80. -/
def reconstruction : Model (step hp) ≃ₜ E := by
  let _ : DiscreteTopology (Sheet p) := (hp origin).1
  let q : Model (step hp) → E :=
    Quotient.lift (evaluate hp) (fun x y h ↦ (lift_kernel hp x y).mpr h)
  have c : Continuous q :=
    (rawQ (step hp)).continuous_iff.mpr
      (by
        apply continuous_iff_continuousAt.mpr; intro x
        have H : Continuous (fun p : R × Sheet p ↦ lifted hp x.1.1 x.2 p.1.2) :=
          (lifted hp _ _).continuous.comp (continuous_snd.comp continuous_fst)
        apply H.continuousAt.congr_of_eventuallyEq
        filter_upwards [((isOpen_discrete { x.1.1 }).preimage
                (continuous_fst.comp continuous_fst)).mem_nhds
            (show x ∈ (fun p : R × Sheet p ↦ p.1.1) ⁻¹' { x.1.1 } from rfl),
          ((isOpen_discrete { x.2 }).preimage continuous_snd).mem_nhds
            (show x ∈ Prod.snd ⁻¹' { x.2 } from rfl)] with
          y h1 h2
        change lifted hp y.1.1 y.2 y.1.2 = _
        rw [show y.1.1 = x.1.1 from h1, show y.2 = x.2 from h2])
  have overEq : p ∘ q = projection (step hp) :=
    funext fun x ↦ Quotient.inductionOn x fun ⟨⟨k, z⟩, i⟩ ↦ lift_over hp k i z
  have Q : IsLocalHomeomorph (p ∘ q) :=
    overEq ▸ (modelCover (step hp) (step_twice hp)).isLocalHomeomorph
  apply
    (Equiv.ofBijective q ?_).toHomeomorphOfContinuousOpen c
      (Q.of_comp hp.isLocalHomeomorph c).isOpenMap
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h; exact Quotient.sound ((lift_kernel hp ..).mp h)
  · intro y; obtain ⟨⟨k, z⟩, h⟩ := placeQ.surjective (p y)
    obtain ⟨i, e⟩ := lift_onto hp k z y h.symm; exact ⟨globe _ k i z, e⟩

lemma reconstruct_sphere (k : Bool) (i : Sheet p) (z : S) :
    reconstruction hp (globe _ k i z) = lifted hp k i z := by rfl

lemma reconstruct_vertex (i : Sheet p) : reconstruction hp (vertex _ i) = i.val :=
  lift_north hp false i

lemma reconstruct_over (x : Model (step hp)) :
    p (reconstruction hp x) = projection _ x := by
  rcases x with ⟨⟨⟨k, z⟩, i⟩⟩
  exact lift_over hp k i z

variable {F' : Type*} (b : Bool → Equiv.Perm F') (u : F → F')
  (h : ∀ k i, u (a k i) = b k (u i))

include h in
omit [TopologicalSpace F] [DiscreteTopology F] in
private lemma nat_orient (k : Bool) (i : F) (z : S) :
    u (orient a k z i) = orient b k z (u i) := by
  unfold orient; split_ifs
  · rfl
  · exact h _ _

include h in
def rename : Model a → Model b :=
  Quotient.map (fun p ↦ (p.1, u p.2))
    (by
      rintro ⟨⟨k, z⟩, i⟩ ⟨⟨l, w⟩, j⟩ e
      change key a ((k, z), i) = key a ((l, w), j) at e
      change (place (k, z), orient b k z (u i)) = (place (l, w), orient b l w (u j))
      exact
        Prod.ext (congrArg (fun x : Base × F ↦ x.1) e)
          (((nat_orient a b u h k i z).symm.trans (congrArg (u ∘ Prod.snd) e)).trans
            (nat_orient a b u h l j w)))

omit [TopologicalSpace F] [DiscreteTopology F] in
lemma rename_globe (k : Bool) (i : F) (z : S) :
    rename a b u h (globe a k i z) = globe b k (u i) z := by rfl

omit [TopologicalSpace F] [DiscreteTopology F] in
lemma rename_over (x : Model a) : projection b (rename a b u h x) = projection a x := by
  rcases x with ⟨p⟩; rfl

lemma continuous_rename [TopologicalSpace F'] :
    Continuous (rename a b u h) :=
  (rawQ a).continuous_iff.mpr
    ((rawQ b).continuous.comp (continuous_id.prodMap continuous_of_discreteTopology))

variable [TopologicalSpace F'] [DiscreteTopology F']

def relabel (v : F ≃ F') (hv : ∀ k i, v (a k i) = b k (v i)) : Model a ≃ₜ Model b := by
  have hi (k : Bool) (j : F') : v.symm (b k j) = a k (v.symm j) :=
    v.injective (by rw [v.apply_symm_apply, hv, v.apply_symm_apply])
  refine
    ⟨⟨rename a b v hv, rename b a v.symm hi, ?_, ?_⟩, continuous_rename a b v hv,
      continuous_rename b a v.symm hi⟩
  · rintro ⟨⟨⟨k, z⟩, i⟩⟩; exact congrArg (fun i ↦ globe a k i z) (v.symm_apply_apply _)
  · rintro ⟨⟨⟨k, z⟩, i⟩⟩; exact congrArg (fun i ↦ globe b k i z) (v.apply_symm_apply _)

lemma relabel_over (v : F ≃ F') (hv : ∀ k i, v (a k i) = b k (v i)) (x : Model a) :
    projection b (relabel a b v hv x) = projection a x :=
  rename_over a b v hv x

lemma relabel_vertex (v : F ≃ F') (hv : ∀ k i, v (a k i) = b k (v i)) (i : F) :
    relabel a b v hv (vertex a i) = vertex b (v i) := by rfl

/-! ## The local topology of the base -/

-- The normalized vector z/L(z) does not depend on the choice of a unit representative for
-- the line. Interpolating it with N/L(N) keeps L identically one and fixes the common mark.
private def normalized (L : Form) (x : P) :=
  (L (pick x).val)⁻¹ • (pick x).val

private lemma norm_at (L : Form) (z : S) : normalized L (line z) = (L z.val)⁻¹ • z.val := by
  unfold normalized; rcases pick_cases z with h | h
  · exact congrArg (fun w : S ↦ (L w.val)⁻¹ • w.val) h.symm
  · have e : pick (line z) = -z := ((congrArg Neg.neg h).trans (neg_neg _)).symm; rw [e]
    simp

private lemma norm_cont (L : Form) :
    ContinuousOn (normalized L) (Projectivization.affineOpen L) := by
  let q := line.continuous.isClosedMap.isQuotientMap line.continuous line_onto
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply
    (q.restrictPreimage_isOpen (Projectivization.isOpen_affineOpen L)).continuous_iff.mpr
  have c : Continuous (fun z : line ⁻¹' Projectivization.affineOpen L ↦ z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact
    (((L.continuous.comp c).inv₀
              (fun z ↦ (Projectivization.mk_mem_affineOpen ..).mp z.property)).smul
          c).congr
      fun x ↦ (norm_at L _).symm

private lemma patch_contract (L : Form) (hn : 0 < L (northPt 2).val) :
    ContractibleSpace (patch L) := by
  let V := Projectivization.affineOpen L
  let o : V := ⟨line N, (Projectivization.mk_mem_affineOpen ..).mpr hn.ne'⟩
  have read (x : V) : L (normalized L x) = 1 :=
    by
    obtain ⟨z, h⟩ := line_onto x.val
    have ne : L z.val ≠ 0 := (Projectivization.mk_mem_affineOpen ..).mp (h ▸ x.property)
    rw [← h, norm_at, map_smul]; exact inv_mul_cancel₀ ne
  let A (z : I × V) :=
    (1 - z.1.val) • normalized L z.2.val + z.1.val • normalized L o.val
  have LA (z : I × V) : L (A z) = 1 := by simp [A, map_add, map_smul, read, smul_eq_mul]
  let f (z : I × V) : V :=
    ⟨Projectivization.mk ℝ (A z)
        (fun h ↦ by have e := LA z; rw [h, map_zero] at e; norm_num at e),
      (Projectivization.mk_mem_affineOpen ..).mpr ((LA z).trans_ne one_ne_zero)⟩
  have cf : Continuous f :=
    (Projectivization.continuous_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                ((norm_cont L).domRestrict.comp continuous_snd)).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
          _).subtype_mk
      _
  have home (x : V) :
    ∀ h : normalized L x.val ≠ 0, Projectivization.mk ℝ (normalized L x.val) h = x.val :=
    by
    intro h; apply Eq.trans _ (pick_over x.val)
    apply (Projectivization.mk_eq_mk_iff' ..).mpr; exact ⟨_, rfl⟩
  have nn (x : V) : normalized L x.val ≠ 0 := fun he ↦ by
    have heq := read x
    rw [he, map_zero] at heq; norm_num at heq
  have at0 (x : V) : f (0, x) = x := by
    apply Subtype.ext
    change Projectivization.mk ℝ _ _ = x.val; convert home x (nn x) using 2; simp [A]
  have at1 (x : V) : f (1, x) = o := by
    apply Subtype.ext
    change Projectivization.mk ℝ _ _ = o.val; convert home o (nn o) using 2; simp [A]
  have fix (t : I) : f (t, o) = o := by
    apply Subtype.ext
    change Projectivization.mk ℝ _ _ = o.val; convert home o (nn o) using 2; unfold A
    rw [← add_smul, sub_add_cancel, one_smul]
  let x₀ : patch L := ⟨origin, ⟨o.property, o.property⟩⟩
  let X (z : patch L) : V := ⟨z.val.val.1, z.property.1⟩
  let Y (z : patch L) : V := ⟨z.val.val.2, z.property.2⟩
  have cX : Continuous X :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      _
  have cY : Continuous Y :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      _
  let H (z : I × patch L) : patch L :=
    ⟨⟨((f (z.1, X z.2)).val, (f (z.1, Y z.2)).val),
        by
        rcases z.2.val.property with h | h
        · left; rw [show X z.2 = o from Subtype.ext h, fix]
        · right; rw [show Y z.2 = o from Subtype.ext h, fix]⟩,
      ⟨(f _).property, (f _).property⟩⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine
    ⟨x₀,
      ⟨{ toFun := H, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · exact
      (((continuous_subtype_val.comp
                    (cf.comp (continuous_fst.prodMk (cX.comp continuous_snd)))).prodMk
                (continuous_subtype_val.comp
                  (cf.comp (continuous_fst.prodMk (cY.comp continuous_snd))))).subtype_mk
            _).subtype_mk
        _
  · intro x; apply Subtype.ext; apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (at0 _)) (congrArg Subtype.val (at0 _))
  · intro x; apply Subtype.ext; apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (at1 _)) (congrArg Subtype.val (at1 _))

instance baseSemilocal : SemilocallySimplyConnectedSpace Base where
  exists_mem_nhds
    x := by
    obtain ⟨L, h, m⟩ := charts x; let _ := patch_contract L h
    refine ⟨patch L, (patch_open _).mem_nhds m, ?_⟩; intro p hp
    let q : Path (⟨x, m⟩ : patch L) ⟨x, m⟩ :=
      ⟨⟨fun t ↦ ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩, Subtype.ext p.source,
        Subtype.ext p.target⟩
    exact
      (SimplyConnectedSpace.paths_homotopic q (Path.refl _)).map
        (ContinuousMap.subtypeVal _)

instance baseConnected : PathConnectedSpace Base := by
  have reach (x : Base) : Joined origin x := by
    obtain ⟨⟨k, z⟩, rfl⟩ := placeQ.surjective x
    exact
      ⟨((PathConnectedSpace.somePath (X := S) N z).map (face k).continuous).cast
          (mark k).symm rfl⟩
  exact ⟨⟨origin⟩, fun x y ↦ (reach x).symm.trans (reach y)⟩

/-! ## Reading and changing sheet numbers -/

include ha in
lemma model_step (k : Bool) (i : F) :
    step (modelCover a ha) k (label a origin i) = label a origin (a k i) := by
  let hp := modelCover a ha
  have H : (lifted hp k (label a origin i) : S → Model a) = globe a k i :=
    hp.eq_of_comp_eq (lifted hp k (label a origin i)).continuous (globe_cont ..)
      (funext fun z ↦ lift_over ..) N
      ((lift_north ..).trans ((label_vertex ..).trans (globe_mark ..).symm))
  apply Subtype.ext; rw [label_vertex]
  exact (congrFun H (-N)).trans ((globe_flip a ha k i N).trans (globe_mark ..))

private def onSheet {E T : Type*} [TopologicalSpace E] [TopologicalSpace T]
    {p : E → Base} {q : T → Base} (H : E ≃ₜ T) (h : ∀ x, q (H x) = p x) :
    Sheet p ≃ Sheet q :=
  H.toEquiv.subtypeEquiv fun x ↦ (show p x = origin ↔ q (H x) = origin by rw [h])

include ha in
omit [DiscreteTopology F] in
lemma read_iso (hb : ∀ k i, b k (b k i) = i) (H : Model a ≃ₜ Model b)
    (h : ∀ x, projection b (H x) = projection a x) :
    ∃ u : F ≃ F',
      (∀ k i, u (a k i) = b k (u i)) ∧ ∀ i, H (vertex a i) = vertex b (u i) := by
  let u := ((label a origin).trans (onSheet H h)).trans (label b origin).symm
  have atV (i : F) : H (vertex a i) = vertex b (u i) := by
    rw [← label_vertex, ← label_vertex]
    exact
      congrArg Subtype.val
        (show onSheet H h (label a origin i) = label b origin (u i) from
          ((label b origin).apply_symm_apply _).symm)
  have along (k : Bool) (i : F) : (H ∘ globe a k i) = globe b k (u i) :=
    (modelCover b hb).eq_of_comp_eq (H.continuous.comp (globe_cont ..)) (globe_cont ..)
      (funext fun z ↦ (h _).trans (project_globe ..)) N
      ((congrArg H (globe_mark ..)).trans ((atV _).trans (globe_mark ..).symm))
  have vin : Injective (vertex b) := by
    intro i j eq; apply (label b origin).injective
    apply Subtype.ext; rw [label_vertex, label_vertex, eq]
  refine ⟨u, fun k i ↦ vin ?_, atV⟩
  calc
    vertex b (u (a k i)) = H (vertex a (a k i)) := (atV _).symm
    _ = H (globe a k i (-N)) :=
      (congrArg H ((globe_flip a ha k i N).trans (globe_mark ..)).symm)
    _ = globe b k (u i) (-N) := (congrFun (along k i) (-N))
    _ = vertex b (b k (u i)) := (globe_flip b hb k _ N).trans (globe_mark ..)

include ha in
lemma iso_iff (hb : ∀ k i, b k (b k i) = i) :
    (∃ H : Model a ≃ₜ Model b, ∀ x, projection b (H x) = projection a x) ↔
      ∃ u : F ≃ F', ∀ k i, u (a k i) = b k (u i) := by
  constructor
  · rintro ⟨H, h⟩; obtain ⟨u, hu, _⟩ := read_iso a ha b hb H h; exact ⟨u, hu⟩
  · rintro ⟨v, hv⟩; exact ⟨_, relabel_over a b v hv⟩

include ha in
omit [TopologicalSpace F] [DiscreteTopology F] in
lemma globe_eq (k : Bool) (i j : F) (x y : S) :
    globe a k i x = globe a k j y ↔ (x = y ∧ i = j) ∨ (x = -y ∧ a k i = j) := by
  constructor
  · intro e
    have z :=
      side_inj k
        ((project_globe ..).symm.trans
          ((congrArg (projection a) e).trans (project_globe ..)))
    have inj (v : S) : Injective (fun i : F ↦ globe a k i v) := fun _ _ eq ↦
      (orient a k v).injective (congrArg (fun u : Model a ↦ (readKey a u).2) eq)
    rcases (line_eq ..).mp z with rfl | rfl
    · exact .inl ⟨rfl, inj _ e⟩
    · exact .inr ⟨rfl, inj _ ((globe_flip a ha k i y).symm.trans e)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact globe_flip a ha k i y

omit [TopologicalSpace F] [DiscreteTopology F] in
lemma spheres_cover (x : Model a) : ∃ k i z, globe a k i z = x := by
  rcases x with ⟨⟨⟨k, z⟩, i⟩⟩; exact ⟨k, i, z, rfl⟩

include ha in
omit [DiscreteTopology F] in
lemma edge_join (k : Bool) (i : F) : Joined (vertex a i) (vertex a (a k i)) := by
  let q := (PathConnectedSpace.somePath (X := S) N (-N)).map (globe_cont a k i)
  exact
    ⟨q.cast (globe_mark a k i).symm ((globe_flip a ha k i N).trans (globe_mark ..)).symm⟩

omit [DiscreteTopology F] in
lemma near_vertex (x : Model a) : ∃ i, Joined (vertex a i) x := by
  obtain ⟨k, i, z, rfl⟩ := spheres_cover a x
  exact
    ⟨i,
      ⟨((PathConnectedSpace.somePath (X := S) N z).map (globe_cont a k i)).cast
          (globe_mark ..).symm rfl⟩⟩

lemma invariant_color (f : F → Bool) (h : ∀ k i, f (a k i) = f i) :
    ∃ c : C(Model a, Bool), ∀ i, c (vertex a i) = f i := by
  have orn (k : Bool) (z : S) (i : F) : f (orient a k z i) = f i := by
    unfold orient
    split_ifs
    · rfl
    · exact h _ _
  let c (x : Model a) := f (readKey a x).2
  refine
    ⟨⟨c,
        (rawQ a).continuous_iff.mpr
          ((continuous_of_discreteTopology (f := f)).comp continuous_snd |>.congr
            fun x : R × F ↦ (orn ..).symm)⟩,
      fun i ↦ orn ..⟩

omit [TopologicalSpace F] [DiscreteTopology F] in
lemma vertex_inj : Injective (vertex a) := by
  intro i j eq
  apply (label a origin).injective; apply Subtype.ext
  rw [label_vertex, label_vertex, eq]

include ha in
lemma moving_sphere (k : Bool) (i : F) (moves : a k i ≠ i) :
    IsClosedEmbedding (globe a k i) := by
  let : T2Space (Model a) := (modelCover a ha).t2Space
  exact
    (globe_cont a k i).isClosedEmbedding
      (fun x y h ↦
        ((globe_eq a ha k i i x y).mp h).elim And.left (fun e ↦ (moves e.2).elim))

include ha in
lemma fixed_plane (k : Bool) (i : F) (fix : a k i = i) :
    ∃ j : C(P, Model a), IsClosedEmbedding j ∧ ∀ z, j (line z) = globe a k i z := by
  let L : C(S, Model a) := ⟨globe a k i, globe_cont a k i⟩
  have q : IsQuotientMap line :=
    line.continuous.isClosedMap.isQuotientMap line.continuous line_onto
  have factr : FactorsThrough L line := by
    intro z w h
    rcases (line_eq ..).mp h with rfl | rfl
    · rfl
    · exact (globe_flip a ha k i w).trans (congrArg (fun j ↦ globe a k j w) fix)
  let j := q.lift L factr
  have eq (z : S) : j (line z) = globe a k i z :=
    DFunLike.congr_fun (q.lift_comp L factr) z
  let : T2Space (Model a) := (modelCover a ha).t2Space
  refine ⟨j, j.continuous.isClosedEmbedding ?_, eq⟩; intro x y
  obtain ⟨z, rfl⟩ := line_onto x; obtain ⟨w, rfl⟩ := line_onto y
  rw [eq, eq, globe_eq a ha, line_eq]; exact Or.imp And.left And.left

omit [TopologicalSpace F] [DiscreteTopology F] in
lemma opposite_meet {i j : F} {z w : S} (h : globe a false i z = globe a true j w) :
    (z = N ∨ z = -N) ∧ (w = N ∨ w = -N) := by
  have e : place (false, z) = place (true, w) := congrArg (projection a) h
  exact
    ⟨(line_eq ..).mp (congrArg (fun x : Base ↦ x.val.1) e),
      (line_eq ..).mp (congrArg (fun x : Base ↦ x.val.2) e).symm⟩

lemma wedge_quotient : IsQuotientMap (fun v : Bool × P ↦ side v.1 v.2) := by
  have c : Continuous (fun v : Bool × P ↦ side v.1 v.2) :=
    continuous_prod_of_discrete_left.mpr fun k ↦ (side k).continuous
  apply c.isClosedMap.isQuotientMap c
  intro x
  obtain ⟨⟨k, z⟩, rfl⟩ := placeQ.surjective x
  exact ⟨(k, line z), rfl⟩

lemma wedge_glue (k l : Bool) (x y : P) :
    side k x = side l y ↔ (k = l ∧ x = y) ∨ (x = line N ∧ y = line N) := by
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := line_onto x
    obtain ⟨w, rfl⟩ := line_onto y
    exact same_place h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (mark k).trans (mark l).symm

end ProjectiveWedge
