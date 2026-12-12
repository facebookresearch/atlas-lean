/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.CyclicWedge
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Contractible
import MathlibExt.Topology.Convenient.ProperQuotientProduct
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! # The space of retractions of the figure eight onto its first circle

We use the two axes in the product of two additive circles. A retraction is determined
by its based restriction to the second axis. Lifting this restriction on the interval
separates the integer at the endpoint from a real path that vanishes at both ends.
-/

public noncomputable section
open Set Function Topology ContinuousMap unitInterval
namespace FigureEightRetraction

abbrev Wedge := CyclicWedgeCover.base (0 : UnitAddCircle)
abbrev first (c : UnitAddCircle) : Wedge := CyclicWedgeCover.baseCircle 0 c
abbrev second (c : UnitAddCircle) : Wedge := CyclicWedgeCover.baseAttachment 0 c
abbrev Ret := {r : C(Wedge, UnitAddCircle) // ∀ c, r (first c) = c}
abbrev Bridge := {b : C(I, ℝ) // b 0 = 0 ∧ b 1 = 0}

private lemma contSecond : Continuous second := (continuous_const.prodMk continuous_id).subtype_mk _
private def side (r : Ret) : C(UnitAddCircle, UnitAddCircle) := r.val.comp ⟨second, contSecond⟩
private lemma side_zero (r : Ret) : side r 0 = 0 := r.property 0
private lemma contSide : Continuous side :=
  (ContinuousMap.continuous_precomp
    (⟨second, contSecond⟩ : C(UnitAddCircle, Wedge))).comp
    continuous_subtype_val
private lemma side_eval : Continuous fun q : Ret × UnitAddCircle ↦ side q.1 q.2 :=
  continuous_eval.comp (contSide.prodMap continuous_id)

private lemma reconstruct (r : Ret) (z : Wedge) : r.val z = z.val.1 + side r z.val.2 := by
  obtain ⟨⟨c, d⟩, h⟩ := z
  rcases h with h | h
  · change c = 0 at h; subst c; simp [side, second]
  · change d = 0 at h; subst d; exact (r.property c).trans (by simp [side_zero])

private def turn : C(I, UnitAddCircle) := ⟨fun t ↦ (t.val : UnitAddCircle),
  (AddCircle.continuous_mk' _).comp continuous_subtype_val⟩
private lemma turn_zero : turn 0 = 0 := by rfl
private lemma turn_one : turn 1 = 0 := by
  change ((1 : ℝ) : UnitAddCircle) = 0; exact AddCircle.coe_period _
private lemma turn_onto : Surjective turn := by
  intro y
  obtain ⟨v, hv, hy⟩ := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).symm ▸ mem_univ y
  exact ⟨⟨v, by simpa using hv⟩, hy⟩

private def track : C(I × Ret, UnitAddCircle) := ⟨fun p ↦ side p.2 (turn p.1),
  side_eval.comp (continuous_snd.prodMk (turn.continuous.comp continuous_fst))⟩
private lemma start (r : Ret) : track (0, r) = ((0 : ℝ) : UnitAddCircle) := by
  change side r (turn 0) = 0; rw [turn_zero, side_zero]
private abbrev cov := AddCircle.isCoveringMap_coe (1 : ℝ)
private def raised : C(I × Ret, ℝ) := cov.liftHomotopy track (.const _ 0) start
private lemma raises (t : I) (r : Ret) : ((raised (t, r) : ℝ) : UnitAddCircle) = side r (turn t) :=
  congrFun (cov.liftHomotopy_lifts track (.const _ 0) start) (t, r)
private lemma raised_zero (r : Ret) : raised (0, r) = 0 :=
  cov.liftHomotopy_zero track (.const _ 0) start r
private lemma end_int (r : Ret) : ∃ k : ℤ, (k : ℝ) = raised (1, r) := by
  have h := raises 1 r; rw [turn_one, side_zero] at h
  simpa [zsmul_eq_mul] using ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h)

/-- **The integer coordinate of a figure-eight retraction.** Lift the image of the
second circle, traversed once positively, to a real path starting at zero. Its endpoint
is an integer, the winding coordinate of the retraction.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 17, p. 39. -/
def index (r : Ret) : ℤ := (end_int r).choose
private lemma cast_index (r : Ret) : (index r : ℝ) = raised (1, r) := (end_int r).choose_spec
private lemma contIndex : Continuous index := by
  apply Real.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
  change Continuous (fun r ↦ (index r : ℝ)); simp_rw [cast_index]
  exact raised.continuous.comp (continuous_const.prodMk continuous_id)

/-- **The real bridge of a figure-eight retraction.** For a retraction onto the first circle,
traverse the second circle once positively and lift its image to a path $u:[0,1]\to\mathbb R$
with $u(0)=0$. Its real bridge is $b(t)=u(t)-t u(1)$, which vanishes at both endpoints.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 17, p. 39. -/
def residual (r : Ret) : Bridge :=
  ⟨⟨fun t ↦ raised (t, r) - (index r : ℝ) * t.val,
    (raised.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (continuous_const.mul continuous_subtype_val)⟩, by simp [raised_zero, cast_index]⟩
private lemma contResidual : Continuous residual := by
  apply Continuous.subtype_mk; apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : Ret × I ↦ raised (p.2, p.1) - (index p.1 : ℝ) * p.2.val
  exact (raised.continuous.comp continuous_swap).sub
    (((Real.isClosedEmbedding_intCast.continuous.comp contIndex).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))

private def clamp (x : ℝ) : I := projIcc 0 1 zero_le_one x
private lemma clamped (t : I) : clamp t.val = t := by simp [clamp]
private def wave (p : ℤ × Bridge) (x : ℝ) : UnitAddCircle :=
  (((p.1 : ℝ) * x + p.2.val (clamp x) : ℝ) : UnitAddCircle)
private lemma wave_end (p : ℤ × Bridge) : wave p 0 = wave p 1 := by
  have h0 : clamp 0 = 0 := clamped (0 : I)
  have h1 : clamp 1 = 1 := clamped (1 : I)
  simp only [wave, h0, h1, p.2.property.1, p.2.property.2, mul_zero, mul_one, add_zero,
    AddCircle.coe_zero]
  exact ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨p.1, by simp [zsmul_eq_mul]⟩).symm
private lemma wave_cont (p : ℤ × Bridge) : Continuous (wave p) := by
  apply (AddCircle.continuous_mk' _).comp
  exact (continuous_const.mul continuous_id).add
    (p.2.val.continuous.comp (continuous_projIcc (h := zero_le_one)))
private def loose (p : ℤ × Bridge) : C(UnitAddCircle, UnitAddCircle) :=
  ⟨AddCircle.liftIco 1 0 (wave p), AddCircle.liftIco_zero_continuous (wave_end p)
    (wave_cont p).continuousOn⟩
private lemma loose_turn (p : ℤ × Bridge) (t : I) :
    loose p (turn t) = (((p.1 : ℝ) * t.val + p.2.val t : ℝ) : UnitAddCircle) := by
  suffices loose p (turn t) = wave p t.val by simpa [wave, clamped] using this
  have inside {u : I} (hu : u.val < 1) : loose p (turn u) = wave p u.val := by
    apply AddCircle.liftIco_zero_coe_apply (f := wave p); exact ⟨u.property.1, hu⟩
  rcases t.property.2.lt_or_eq with h | h
  · exact inside h
  · have ht : t = 1 := Subtype.ext h; subst t
    rw [turn_one, ← turn_zero, inside (u := 0) (by norm_num)]
    exact wave_end p
private lemma loose_zero (p : ℤ × Bridge) : loose p 0 = 0 := by
  simpa only [turn_zero, show ((0 : I) : ℝ) = 0 from rfl, mul_zero, p.2.property.1, add_zero,
    AddCircle.coe_zero] using loose_turn p 0
private lemma loose_joint : Continuous fun q : (ℤ × Bridge) × UnitAddCircle ↦ loose q.1 q.2 := by
  apply (IsQuotientMap.prodMap_right_of_compact_to_t2 (K := ℤ × Bridge)
    turn.continuous turn_onto).continuous_iff.mpr
  change Continuous fun q : (ℤ × Bridge) × I ↦ loose q.1 (turn q.2)
  simp_rw [loose_turn]; apply (AddCircle.continuous_mk' _).comp
  exact ((Real.isClosedEmbedding_intCast.continuous.comp (continuous_fst.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)).add (continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))

/-- **Building a figure-eight retraction from a winding and a real bridge.** Keep the
first circle fixed. At time $t$ on the second circle take the class of $kt+b(t)$ modulo
one, where the continuous real path $b$ vanishes at both ends.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 17, p. 39. -/
def assemble (p : ℤ × Bridge) : Ret := ⟨⟨fun z ↦ z.val.1 + loose p z.val.2,
  (continuous_fst.comp continuous_subtype_val).add
    ((loose p).continuous.comp (continuous_snd.comp continuous_subtype_val))⟩,
  fun c ↦ by change c + loose p 0 = c; rw [loose_zero, add_zero]⟩
private lemma contAssemble : Continuous assemble := by
  apply Continuous.subtype_mk; apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun q : (ℤ × Bridge) × Wedge ↦ q.2.val.1 + loose q.1 q.2.val.2
  have c := continuous_subtype_val.comp (continuous_snd (X := ℤ × Bridge) (Y := Wedge))
  exact (continuous_fst.comp c).add
    (loose_joint.comp (continuous_fst.prodMk (continuous_snd.comp c)))

theorem assemble_first (p : ℤ × Bridge) (c : UnitAddCircle) : (assemble p).val (first c) = c :=
  (assemble p).property c

theorem assemble_second (p : ℤ × Bridge) (t : I) :
    (assemble p).val (second (t.val : UnitAddCircle)) =
      (((p.1 : ℝ) * t.val + p.2.val t : ℝ) : UnitAddCircle) := by
  change 0 + loose p (turn t) = _
  rw [zero_add, loose_turn]

private lemma raised_assemble (p : ℤ × Bridge) (t : I) :
    raised (t, assemble p) = (p.1 : ℝ) * t.val + p.2.val t := by
  let g : C(I, ℝ) := ⟨fun u ↦ (p.1 : ℝ) * u.val + p.2.val u,
    (continuous_const.mul continuous_subtype_val).add p.2.val.continuous⟩
  have eq : (fun u : I ↦ raised (u, assemble p)) = g := by
    exact cov.eq_of_comp_eq (raised.continuous.comp (continuous_id.prodMk continuous_const))
      g.continuous (funext fun u ↦ (raises u (assemble p)).trans (assemble_second p u)) 0
      (by simp [raised_zero, g, p.2.property.1])
  exact congrFun eq t

private lemma decode_encode (r : Ret) : assemble (index r, residual r) = r := by
  apply Subtype.ext; apply ContinuousMap.ext; intro z
  rw [reconstruct r z]; change z.val.1 + loose (index r, residual r) z.val.2 = _
  congr 1; obtain ⟨u, hu⟩ := turn_onto z.val.2; rw [← hu, loose_turn]
  change (((index r : ℝ) * u.val + (raised (u, r) - (index r : ℝ) * u.val) : ℝ) : UnitAddCircle) = _
  simpa only [add_sub_cancel] using raises u r

theorem index_assemble (p : ℤ × Bridge) : index (assemble p) = p.1 := by
  apply Int.cast_injective (α := ℝ)
  rw [cast_index, raised_assemble]; simp [p.2.property.2]

theorem residual_assemble (p : ℤ × Bridge) : residual (assemble p) = p.2 := by
  apply Subtype.ext; apply ContinuousMap.ext; intro u
  change raised (u, assemble p) - (index (assemble p) : ℝ) * u.val = _
  rw [raised_assemble, index_assemble]; abel

/-- **The retraction space of the figure eight in integer and real path coordinates.**
With the compact-open topology, the retractions of two wedged circles onto the first
are homeomorphic to the product of discrete $\mathbb Z$ and the space of continuous
real paths on $[0,1]$ vanishing at both ends. Lift the image of one positive traversal of the
second circle to a real path $u$ starting at zero. The coordinates are its endpoint $u(1)$
and the path $t\mapsto u(t)-t u(1)$.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 17, p. 39, which asks for infinitely many nonhomotopic retractions;
Theorem 1.7, pp. 29–31, computes circle winding using based lifts. -/
def coordinates : Ret ≃ₜ ℤ × Bridge where
  toFun r := (index r, residual r)
  invFun := assemble
  left_inv := decode_encode
  right_inv p := Prod.ext (index_assemble p) (residual_assemble p)
  continuous_toFun := contIndex.prodMk contResidual
  continuous_invFun := contAssemble

@[simp] theorem coordinates_apply (r : Ret) : coordinates r = (index r, residual r) := by rfl
@[simp] theorem coordinates_symm (p : ℤ × Bridge) : coordinates.symm p = assemble p := by rfl

private def origin : Bridge := ⟨.const I 0, rfl, rfl⟩
def model (k : ℤ) : Ret := assemble (k, origin)

theorem model_formula (k : ℤ) (z : Wedge) : (model k).val z = z.val.1 + k • z.val.2 := by
  change z.val.1 + loose (k, origin) z.val.2 = _
  obtain ⟨t, ht⟩ := turn_onto z.val.2; rw [← ht, loose_turn]
  change _ + (((k : ℝ) * t.val + 0 : ℝ) : UnitAddCircle) = _ + k • ((t.val : ℝ) : UnitAddCircle)
  rw [add_zero, ← AddCircle.coe_zsmul, zsmul_eq_mul]

@[simp] theorem index_model (k : ℤ) : index (model k) = k := index_assemble _

private def shrink (u : I) (b : Bridge) : Bridge :=
  ⟨⟨fun t ↦ (1 - u.val) * b.val t, continuous_const.mul b.val.continuous⟩,
    by simp [b.property.1, b.property.2]⟩

private lemma contShrink : Continuous fun p : I × Bridge ↦ shrink p.1 p.2 := by
  apply Continuous.subtype_mk; apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : (I × Bridge) × I ↦ (1 - p.1.1.val) * p.1.2.val p.2
  have ct := continuous_subtype_val.comp (continuous_fst.comp
    (continuous_fst (X := I × Bridge) (Y := I)))
  exact (continuous_const.sub ct).mul
    (continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd))

def normalMap : C(Ret, Ret) := ⟨fun r ↦ model (index r),
  (continuous_of_discreteTopology : Continuous model).comp contIndex⟩

/-- **Strong deformation onto the integer family of figure-eight retractions.** The whole
space of retractions deforms onto the standard retractions $(x,y)\mapsto x+ky$ for
$k\in\mathbb Z$. Throughout the deformation the first circle stays fixed, the winding
integer on the second circle is unchanged, and each standard retraction stays fixed.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 17, p. 39, which asks for nonhomotopic retractions, not a
deformation of their mapping space. -/
def straighten : (.id Ret : C(Ret, Ret)).HomotopyRel normalMap (range model) where
  toFun q := assemble (index q.2, shrink q.1 (residual q.2))
  continuous_toFun := contAssemble.comp ((contIndex.comp continuous_snd).prodMk
    (contShrink.comp (continuous_fst.prodMk (contResidual.comp continuous_snd))))
  map_zero_left r := by
    change assemble (_, shrink 0 _) = r
    rw [show shrink 0 (residual r) = residual r by
      apply Subtype.ext; apply ContinuousMap.ext; intro t; simp [shrink]]
    exact decode_encode r
  map_one_left r := by
    change assemble (_, shrink 1 _) = model (index r)
    rw [show shrink 1 (residual r) = origin by
      apply Subtype.ext; apply ContinuousMap.ext; intro t; simp [shrink, origin]]; rfl
  prop' := by
    rintro t _ ⟨k, rfl⟩
    change assemble (index (model k), shrink t (residual (assemble (k, origin)))) = model k
    rw [index_model, residual_assemble]; unfold model; congr 2
    apply Subtype.ext; apply ContinuousMap.ext; intro u; simp [shrink, origin]

@[simp] theorem straighten_index (t : I) (r : Ret) : index (straighten (t, r)) = index r :=
  index_assemble _

@[simp] theorem normalMap_apply (r : Ret) : normalMap r = model (index r) := by rfl

/-- **Winding on the second circle is the integer coordinate of a retraction.** Traverse
the second circle once positively and apply the retraction. The resulting based loop
has winding number equal to the integer in the compact-open coordinates.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Theorem 1.7, pp. 29–31, for circle winding. Its application to the
retractions posed as an exercise in §1.1, Exercise 17, p. 39, is derived here. -/
theorem index_eq_winding (r : Ret) : index r = AddCircle.windingNumber (p := 1)
    (.of (.mk ((AddCircle.zsmulLoop 1 0 1).map (f := fun c ↦ r.val (second c))
      (r.val.continuous.comp (continuous_const.prodMk continuous_id |>.subtype_mk _))))) := by
  let γ := (AddCircle.zsmulLoop 1 0 1).map (f := fun c ↦ r.val (second c))
    (r.val.continuous.comp contSecond)
  let g : C(I, ℝ) := ⟨fun t ↦ raised (t, r),
    raised.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have proj : ((↑) : ℝ → UnitAddCircle) ∘ g = γ := by
    funext t
    change ((raised (t, r) : ℝ) : UnitAddCircle) = r.val (second (AddCircle.zsmulLoop 1 0 1 t))
    rw [AddCircle.zsmulLoop_apply, one_zsmul, mul_one, AddCircle.coe_zero, add_zero]
    exact raises t r
  symm; apply Int.cast_injective (α := ℝ)
  exact (AddCircle.windingNumber_eq_div γ g proj).trans (by simp [g, raised_zero, cast_index])

private lemma path_rel {r s : Ret} (p : Path r s) : r.val.HomotopicRel s.val (range first) := by
  have e : Continuous fun q : Ret × Wedge ↦ q.1.val q.2 := by
    simp_rw [reconstruct]
    have c := continuous_subtype_val.comp (continuous_snd (X := Ret) (Y := Wedge))
    exact (continuous_fst.comp c).add
      (side_eval.comp (continuous_fst.prodMk (continuous_snd.comp c)))
  refine ⟨{ toFun := fun q ↦ (p q.1).val q.2
            continuous_toFun := e.comp (p.continuous.prodMap continuous_id)
            map_zero_left := fun x ↦ congrArg (fun a : Ret ↦ a.val x) p.source
            map_one_left := fun x ↦ congrArg (fun a : Ret ↦ a.val x) p.target
            prop' := ?_ }⟩
  rintro t _ ⟨c, rfl⟩
  exact ((p t).property c).trans (r.property c).symm

private lemma free_index {r s : Ret} (H : r.val.Homotopy s.val) : index r = index s := by
  let e (q : I × Wedge) := q.2.val.1 + (H (q.1, second q.2.val.2) - H (q.1, second 0))
  have ce : Continuous e := by
    have c := continuous_subtype_val.comp (continuous_snd (X := I) (Y := Wedge))
    exact (continuous_fst.comp c).add ((H.continuous.comp (continuous_fst.prodMk
      (contSecond.comp (continuous_snd.comp c)))).sub
      (H.continuous.comp (continuous_fst.prodMk continuous_const)))
  let g (u : I) : Ret := ⟨⟨fun z ↦ e (u, z), ce.comp (continuous_const.prodMk continuous_id)⟩,
    fun c ↦ by simp [e, first, CyclicWedgeCover.baseCircle]⟩
  have cg : Continuous g := (ContinuousMap.continuous_of_continuous_uncurry _ ce).subtype_mk _
  have h₀ : g 0 = r := by
    apply Subtype.ext; apply ContinuousMap.ext; intro z
    change z.val.1 + (H (0, second z.val.2) - H (0, second 0)) = _
    rw [H.apply_zero, H.apply_zero, show r.val (second 0) = 0 from side_zero r, sub_zero]
    exact (reconstruct r z).symm
  have h₁ : g 1 = s := by
    apply Subtype.ext; apply ContinuousMap.ext; intro z
    change z.val.1 + (H (1, second z.val.2) - H (1, second 0)) = _
    rw [H.apply_one, H.apply_one, show s.val (second 0) = 0 from side_zero s, sub_zero]
    exact (reconstruct s z).symm
  have lc := (IsLocallyConstant.iff_continuous _).mpr (contIndex.comp cg)
  simpa only [Function.comp_apply, h₀, h₁] using lc.apply_eq_of_preconnectedSpace 0 1

/-- **Homotopies fixed on the first circle are detected by winding on the second.**
Two retractions of the figure eight to its first circle are homotopic relative to
that whole circle if and only if their winding integers agree.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 17, p. 39. -/
theorem relative_iff (r s : Ret) : r.val.HomotopicRel s.val (range first) ↔ index r = index s := by
  refine ⟨fun h ↦ h.homotopic.elim free_index, fun h ↦ ?_⟩
  have j (v : Ret) : Joined v (model (index v)) := ⟨straighten.toHomotopy.evalAt v⟩
  exact path_rel ((j r).trans (h ▸ (j s).symm)).somePath

/-- **Free homotopy of figure-eight retractions is classified by one integer.** Two
retractions to the first circle are homotopic as maps if and only if their winding
integers on the second circle agree. When they agree the homotopy can keep the first
circle fixed pointwise; free homotopy does not identify any additional retractions.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 17, p. 39. Nonhomotopic retractions are posed as an
exercise in that section; the classification and relative assertion are derived here. -/
theorem homotopic_iff (r s : Ret) : r.val.Homotopic s.val ↔ index r = index s :=
  ⟨fun h ↦ h.elim free_index, fun h ↦ ((relative_iff r s).mpr h).homotopic⟩

/-- **Integer-indexed pairwise nonhomotopic retractions of the figure eight.** Keep the
first circle fixed and multiply the coordinate on the second by an integer $k$. The
retractions obtained for $k$ and $l$ are freely homotopic exactly when $k=l$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 17, p. 39. The winding formula supplies the family. -/
theorem models_homotopic_iff (k l : ℤ) : (model k).val.Homotopic (model l).val ↔ k = l := by
  rw [homotopic_iff, index_model, index_model]

/-- **Contractible winding components of the figure-eight retraction space.** For every
integer $k$, the retractions of winding $k$ form a nonempty contractible subspace that
is both open and closed in the compact-open topology.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 17, p. 39; the exercise does not describe their mapping space. -/
theorem winding_component (k : ℤ) : IsClopen {r : Ret | index r = k} ∧
    ContractibleSpace {r : Ret // index r = k} := by
  refine ⟨(isClopen_discrete ({k} : Set ℤ)).preimage contIndex, ?_⟩
  let F := {r : Ret // index r = k}
  let b : F := ⟨model k, index_model k⟩
  apply (contractible_iff_id_nullhomotopic F).mpr; refine ⟨b, ⟨?_⟩⟩
  exact {
    toFun := fun u ↦ ⟨straighten (u.1, u.2.val), (straighten_index ..).trans u.2.property⟩
    continuous_toFun :=
      (straighten.continuous.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _
    map_zero_left := fun r ↦ Subtype.ext (straighten.apply_zero r.val)
    map_one_left := fun r ↦
      Subtype.ext ((straighten.apply_one r.val).trans (congrArg model r.property)) }

/-- **Reading the real lift of a retraction at a marked time.** At time $t$ on the
second circle, the retraction is the class modulo one of $kt+b(t)$, where $k$ is its
integer coordinate and $b$ its real bridge. This real expression starts at zero.

Source: Derived here from the lifted circle winding in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Theorem 1.7, pp. 29–31, for the retractions posed as an exercise in
§1.1, Exercise 17, p. 39. -/
theorem read_second (r : Ret) (t : I) :
    r.val (second (t.val : UnitAddCircle)) =
      (((index r : ℝ) * t.val + (residual r).val t : ℝ) : UnitAddCircle) := by
  change side r (turn t) = _
  rw [← raises t r]; congr 1
  change _ = _ + (raised (t, r) - _); abel

end FigureEightRetraction
