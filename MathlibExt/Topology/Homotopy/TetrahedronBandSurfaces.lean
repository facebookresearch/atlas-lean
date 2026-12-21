/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.TetrahedronSurfaceSlide
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Tactic

/-! # The torus and Klein bottle among tetrahedral edge quotients -/
public noncomputable section

open Function Set Topology ContinuousMap
namespace TetrahedronPairs
local notation "I" => unitInterval
local notation "Square" => unitInterval × unitInterval
local notation "T" => AddCircle (1:ℝ)
private def ang : C(I, T) :=
  ⟨fun s ↦ (s.val : T), (AddCircle.continuous_mk' _).comp continuous_subtype_val⟩

private lemma ang01 : ang 0 = ang 1 := by
  change ((0 : ℝ) : T) = ((1 : ℝ) : T)
  rw [AddCircle.coe_zero]; symm; exact AddCircle.coe_period 1

private lemma ang_onto : Surjective ang := by
  intro y
  obtain ⟨b, hb, eq⟩ := AddCircle.eq_coe_Ico y; exact ⟨⟨b, hb.1, hb.2.le⟩, eq⟩

private def wrap (x : I) : I :=
  if x = 1 then 0 else x

private lemma wrap_ang (x : I) : ang (wrap x) = ang x := by
  unfold wrap
  split_ifs with h
  · subst x; exact ang01
  · rfl

private lemma wrapped (x : I) : (wrap x).val ∈ Ico (0 : ℝ) (0 + 1) := by
  unfold wrap
  split_ifs with e
  · norm_num
  · exact
      ⟨x.2.1, by rw [zero_add]; exact lt_of_le_of_ne x.2.2 (fun h ↦ e (Subtype.ext h))⟩

private lemma ang_inj (x y : I) (h : ang x = ang y) : wrap x = wrap y := by
  apply Subtype.ext
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (wrapped x) (wrapped y)).mp
  exact (wrap_ang x).trans (h.trans (wrap_ang y).symm)

namespace Pattern
private def torusMap : C(Square, T × T) :=
  ⟨fun q ↦ (ang q.1, ang q.2),
    (ang.continuous.comp continuous_fst).prodMk (ang.continuous.comp continuous_snd)⟩

private lemma torus_seams (b : Bool) (t : I) :
    torusMap (fromSide b t) = torusMap (torus.toSide b t) := by
  cases b
  · exact Prod.ext rfl ang01
  · exact Prod.ext ang01 rfl

private lemma per_x (t : I) : torus.surfacePt (0, t) = torus.surfacePt (1, t) :=
  torus.glue true t

private lemma per_y (t : I) : torus.surfacePt (t, 0) = torus.surfacePt (t, 1) :=
  torus.glue false t

private lemma torus_wrap (q : Square) :
    torus.surfacePt (wrap q.1, wrap q.2) = torus.surfacePt q := by
  rcases q with ⟨x, y⟩; change torus.surfacePt (wrap x, wrap y) = _; unfold wrap
  by_cases hx : x = 1 <;> by_cases hy : y = 1
  · subst x; subst y; simpa using (per_x 0).trans (per_y 1)
  · subst x; simpa [hy] using per_x y
  · subst y; simpa [hx] using per_y x
  · simp [hx, hy]

/-- **The torus pairing as a product of two circles.** The homeomorphism sends the class of
$(s, t)$ to $(s, t)$ modulo `1` in each coordinate (`torus_point`). -/
def torusModel : torus.Surface ≃ₜ T × T :=
  torus.identify torusMap torus_seams
    (fun ⟨x, y⟩ ↦ by
      obtain ⟨i, rfl⟩ := ang_onto x; obtain ⟨j, rfl⟩ := ang_onto y
      exact ⟨(i, j), rfl⟩)
    (by
      intro q r e; have a := ang_inj _ _ (congrArg Prod.fst e)
      have b := ang_inj _ _ (congrArg Prod.snd e)
      rw [← torus_wrap q, ← torus_wrap r, a, b])

/-- **Untwisted opposite edges give two independent circle coordinates.**

For the torus pairing, the surface square maps homeomorphically to the product of two
additive circles of period one. The image of $(x,y)$ has first coordinate $x$ modulo one
and second coordinate $y$ modulo one.

Source: Derived here for the surface exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press
(2002), online edition, §2.1, square models on printed p. 102 and Exercise 2 on printed p. 131 (not
read; unverified); the online edition's date could not be verified. -/
lemma torus_point (q : Square) :
    torusModel (torus.surfacePt q) = ((q.1.val : T), (q.2.val : T)) := by
  unfold torusModel; exact identify_point ..

end Pattern
/-- **The side identifications of the square model of the Klein bottle:** $(s, 0)$ is related
to $(s, 1)$, and $(1, s)$ to $(0, 1 - s)$. -/
inductive KleinSeam : Square → Square → Prop
  | fiber (s : I) : KleinSeam (s, 0) (s, 1)
  | twist (s : I) : KleinSeam (1, s) (0, unitInterval.symm s)

/-- **The Klein bottle**, as the quotient of the square by `KleinSeam`. -/
abbrev Klein :=
  Quot KleinSeam

/-- **The quotient map from the square to `Klein`.** -/
def kleinPt : C(Square, Klein) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

lemma klein_fiber (t : I) : kleinPt (t, 0) = kleinPt (t, 1) :=
  Quot.sound (KleinSeam.fiber t)

lemma klein_twist (t : I) : kleinPt (1, t) = kleinPt (0, unitInterval.symm t) :=
  Quot.sound (KleinSeam.twist t)

namespace Pattern
private abbrev clip :=
  projIcc (0 : ℝ) 1 zero_le_one

private lemma cv (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) : (clip x).val = x := by
  simpa using
    congrArg Subtype.val
      (projIcc_of_mem zero_le_one (show x ∈ Icc (0 : ℝ) 1 from ⟨lo, hi⟩))

private lemma ct (x : I) : clip x.val = x :=
  Subtype.ext (cv _ x.2.1 x.2.2)

private lemma c0 : clip 0 = 0 :=
  ct 0

private lemma c1 : clip 1 = 1 :=
  ct 1

private def sumxy (q : Square) : ℝ :=
  q.1.val + q.2.val

-- Cut the input square on x + y = 1. Reassemble the two triangles
-- along the ascending diagonal of the standard twisted square.
private def first (q : Square) : Square :=
  (clip (sumxy q), q.1)

private def second (q : Square) : Square :=
  (clip (sumxy q - 1), q.2)

private def invA (q : Square) : Square :=
  (q.2, clip (q.1.val - q.2.val))

private def invB (q : Square) : Square :=
  (clip (1 + q.1.val - q.2.val), q.2)

private lemma matchF (q : Square) (eq : sumxy q = 1) :
    kleinPt (first q) = kleinPt (second q) := by
  have e : unitInterval.symm q.1 = q.2 := by
    apply Subtype.ext
    change 1 - q.1.val = q.2.val; unfold sumxy at eq; linarith
  simp only [first, second, eq, sub_self, c0, c1]; rw [klein_twist, e]

private lemma matchB (q : Square) (eq : q.2.val = q.1.val) :
    klein.surfacePt (invA q) = klein.surfacePt (invB q) := by
  have e : q.2 = q.1 := Subtype.ext eq; have a : q.1.val - q.2.val = 0 := by linarith
  have b : 1 + q.1.val - q.2.val = 1 := by linarith
  simp only [invA, invB, a, b, c0, c1]; rw [e]; exact klein.glue false q.1

private def forward : C(Square, Klein) :=
  ⟨fun q ↦ if sumxy q ≤ 1 then kleinPt (first q) else kleinPt (second q), by
    apply continuous_if_le (by unfold sumxy; fun_prop) continuous_const
    · apply kleinPt.continuous.comp_continuousOn; unfold first clip sumxy; fun_prop
    · apply kleinPt.continuous.comp_continuousOn; unfold second clip sumxy; fun_prop
    · exact matchF⟩

private def backward : C(Square, klein.Surface) :=
  ⟨fun q ↦
    if q.2.val ≤ q.1.val then klein.surfacePt (invA q) else klein.surfacePt (invB q),
    by
    apply
      continuous_if_le (continuous_subtype_val.comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst)
    · apply klein.surfacePt.continuous.comp_continuousOn; unfold invA clip; fun_prop
    · apply klein.surfacePt.continuous.comp_continuousOn; unfold invB clip; fun_prop
    · exact matchB⟩

private lemma fA (q : Square) (h : sumxy q ≤ 1) : forward q = kleinPt (first q) :=
  ite_eq_left h

private lemma fB (q : Square) (h : 1 ≤ sumxy q) : forward q = kleinPt (second q) := by
  change (if _ then _ else _) = _; split_ifs with e
  · exact matchF q (le_antisymm e h)
  · rfl

private lemma bA (q : Square) (h : q.2 ≤ q.1) :
    backward q = klein.surfacePt (invA q) :=
  ite_eq_left h

private lemma bB (q : Square) (h : q.1 ≤ q.2) :
    backward q = klein.surfacePt (invB q) := by
  change (if _ then _ else _) = _
  split_ifs with e
  · exact matchB q (le_antisymm e h)
  · rfl

private lemma fw_glue (b : Bool) (t : I) :
    forward (fromSide b t) = forward (klein.toSide b t) := by
  cases b
  · change forward (t, 0) = forward (1, t)
    rw [fA _ (by change t.val + 0 ≤ 1; simpa using t.2.2),
      fB _ (by change (1 : ℝ) ≤ 1 + t.val; linarith [t.2.1])]
    simp [first, second, sumxy]
  · change forward (0, t) = forward (t, 1)
    rw [fA _ (by change 0 + t.val ≤ 1; simpa using t.2.2),
      fB _ (by change (1 : ℝ) ≤ t.val + 1; linarith [t.2.1])]
    simpa [first, second, sumxy, ct] using klein_fiber t

private lemma bw_fiber (t : I) : backward (t, 0) = backward (t, 1) := by
  rw [bA _ t.2.1, bB _ t.2.2]
  simpa [invA, invB, ct, fromSide, toSide] using klein.glue true t

private lemma bw_twist (t : I) :
    backward (1, t) = backward (0, unitInterval.symm t) := by
  rw [bA _ t.2.2, bB _ (unitInterval.symm t).2.1]; apply congrArg klein.surfacePt
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [invA, invB, unitInterval.symm, cv, t.property.1, t.property.2]

private def foldK : C(klein.Surface, Klein) :=
  klein.readSquare forward fw_glue

private def unfoldK : C(Klein, klein.Surface) :=
  ⟨Quot.lift backward
      (fun a b e ↦ by
        cases e with
        | fiber t => exact bw_fiber t
        | twist t => exact bw_twist t),
    continuous_quot_lift _ backward.continuous⟩

private lemma readF (q : Square) : foldK (klein.surfacePt q) = forward q :=
  klein.read_square forward fw_glue q

private lemma readB (q : Square) : unfoldK (kleinPt q) = backward q := rfl

private lemma first_coord (q : Square) (h : sumxy q ≤ 1) :
    (first q).1.val = sumxy q :=
  cv _ (add_nonneg q.1.2.1 q.2.2.1) h

private lemma second_coord (q : Square) (h : 1 ≤ sumxy q) :
    (second q).1.val = sumxy q - 1 :=
  cv _ (sub_nonneg.mpr h) (by unfold sumxy; linarith [q.1.2.2, q.2.2.2])

private lemma invA_coord (q : Square) (h : q.2 ≤ q.1) :
    (invA q).2.val = q.1.val - q.2.val :=
  cv _ (sub_nonneg.mpr h) (by linarith [q.2.2.1, q.1.2.2])

private lemma invB_coord (q : Square) (h : q.1 ≤ q.2) :
    (invB q).1.val = 1 + q.1.val - q.2.val :=
  cv _ (by linarith [q.1.2.1, q.2.2.2])
    (by have e : q.1.val ≤ q.2.val := h; linarith)

private lemma left_back (q : Square) :
    unfoldK (foldK (klein.surfacePt q)) = klein.surfacePt q := by
  rw [readF]; rcases le_total (sumxy q) 1 with h | h
  · have e := first_coord q h
    have le : (first q).2 ≤ (first q).1 := by
      change q.1.val ≤ (first q).1.val
      rw [e]; exact le_add_of_nonneg_right q.2.2.1
    rw [fA q h, readB, bA _ le]; apply congrArg klein.surfacePt
    refine Prod.ext (show (invA (first q)).1 = q.1 from rfl) ?_; apply Subtype.ext
    rw [invA_coord _ le, e]; change q.1.val + q.2.val - q.1.val = q.2.val; ring
  · have e := second_coord q h
    have le : (second q).1 ≤ (second q).2 := by
      change (second q).1.val ≤ q.2.val
      rw [e]; unfold sumxy; linarith [q.1.2.2]
    rw [fB q h, readB, bB _ le]; apply congrArg klein.surfacePt
    refine Prod.ext ?_ rfl; apply Subtype.ext; rw [invB_coord _ le, e]
    change 1 + (q.1.val + q.2.val - 1) - q.2.val = q.1.val; ring

private lemma right_back (q : Square) : foldK (unfoldK (kleinPt q)) = kleinPt q := by
  rw [readB]; rcases le_total q.2 q.1 with h | h
  · have t : sumxy (invA q) = q.1.val := by
      unfold sumxy; rw [invA_coord _ h]
      change q.2.val + (q.1.val - q.2.val) = _; ring
    have hi : sumxy (invA q) ≤ 1 := by rw [t]; exact q.1.2.2
    rw [bA q h, readF, fA _ hi]; apply congrArg kleinPt; refine Prod.ext ?_ rfl
    exact Subtype.ext ((first_coord _ hi).trans t)
  · have t : sumxy (invB q) = 1 + q.1.val := by
      unfold sumxy; rw [invB_coord _ h]
      change 1 + q.1.val - q.2.val + q.2.val = _; ring
    have hi : 1 ≤ sumxy (invB q) := by rw [t]; linarith [q.1.2.1]
    rw [bB q h, readF, fB _ hi]; apply congrArg kleinPt; refine Prod.ext ?_ rfl
    apply Subtype.ext; rw [second_coord _ hi, t]; ring

/-- **The adjacent edge pairing gives the standard twisted-square Klein bottle.**

Identify the bottom edge of a square with its right edge and the left edge with its top
edge, using the increasing coordinate on each edge. The quotient is homeomorphic to the
Klein bottle given by a rectangle with one pair of opposite sides glued periodically and
the other pair glued after reflecting the fiber coordinate.

Source: Derived here for the surface exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press
(2002), online edition, §2.1, square models on printed p. 102 and Exercise 2 on printed p. 131 (not
read; unverified); the online edition's date could not be verified. -/
def kleinModel : klein.Surface ≃ₜ Klein where
  toFun := foldK
  invFun := unfoldK
  left_inv x := by obtain ⟨q, rfl⟩ := klein.surface_onto x; exact left_back q
  right_inv x := by obtain ⟨q, rfl⟩ := Quot.exists_rep x; exact right_back q
  continuous_toFun := foldK.continuous
  continuous_invFun := unfoldK.continuous

lemma klein_lower (q : Square) (h : q.1.val + q.2.val ≤ 1) :
    kleinModel (klein.surfacePt q) =
      kleinPt (⟨q.1.val + q.2.val, add_nonneg q.1.2.1 q.2.2.1, h⟩, q.1) := by
  change foldK _ = _; rw [readF, fA _ h]; apply congrArg kleinPt
  exact Prod.ext (Subtype.ext (first_coord q h)) rfl

lemma klein_upper (q : Square) (h : 1 ≤ q.1.val + q.2.val) :
    kleinModel (klein.surfacePt q) =
      kleinPt
        (⟨q.1.val + q.2.val - 1, sub_nonneg.mpr h, by linarith [q.1.2.2, q.2.2.2]⟩,
          q.2) := by
  change foldK _ = _; rw [readF, fB _ h]; apply congrArg kleinPt
  exact Prod.ext (Subtype.ext (second_coord q h)) rfl

end Pattern

end TetrahedronPairs
