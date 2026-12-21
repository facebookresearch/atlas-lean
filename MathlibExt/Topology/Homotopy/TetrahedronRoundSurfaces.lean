/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.TetrahedronSurfaceSlide
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import MathlibExt.Topology.Algebra.Projectivization
public import Mathlib.Tactic

/-! # The sphere and projective plane among tetrahedral edge quotients -/
public noncomputable section

open Set Metric Function Topology ContinuousMap NormedSpace
namespace TetrahedronPairs
local notation "I" => unitInterval
local notation "Square" => unitInterval × unitInterval
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "RP2" => Projectivization ℝ (EuclideanSpace ℝ (Fin 3))
private def vec (x y z : ℝ) : V :=
  WithLp.toLp 2 ![x, y, z]

private lemma vec_cont {X : Type} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x ↦ vec (a x) (b x) (c x)) := by
  apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi; intro i
  fin_cases i <;> assumption

private lemma vec_ext {v w : V} (a : v 0 = w 0) (b : v 1 = w 1) (c : v 2 = w 2) :
    v = w := by ext i; fin_cases i <;> assumption

private def reversal (q : Square) : Square :=
  (unitInterval.symm q.2, unitInterval.symm q.1)

private lemma rev_rev (q : Square) : reversal (reversal q) = q := by simp [reversal]

private def xy (q : Square) : ℝ :=
  q.1.val + q.2.val

private lemma xy_rev (q : Square) : xy (reversal q) = 2 - xy q := by
  change (1 - q.2.val) + (1 - q.1.val) = 2 - (q.1.val + q.2.val); ring

-- A horizontal triangular section is given by tri x y ≤ 1. The upper and
-- lower graphs of 1 − tri bound a bipyramid that meets each ray once.
private def tri (x y : ℝ) : ℝ :=
  max (-x) (max (-y) (x + y))

private lemma tri_nonneg (x y : ℝ) : 0 ≤ tri x y := by unfold tri; grind

private lemma tri_le (x y r : ℝ) : tri x y ≤ r ↔ -x ≤ r ∧ -y ≤ r ∧ x + y ≤ r := by
  simp [tri, max_le_iff]

private lemma tri_hom (c x y : ℝ) (h : 0 ≤ c) : tri (c * x) (c * y) = c * tri x y := by
  unfold tri; rw [mul_max_of_nonneg _ _ h, mul_max_of_nonneg _ _ h]
  simp [mul_add]

private def gauge (v : V) : ℝ :=
  tri (v 0) (v 1) + |v 2|

private lemma gauge_pos {v : V} (h : v ≠ 0) : 0 < gauge v := by
  by_contra! e; change tri (v 0) (v 1) + |v 2| ≤ 0 at e
  have ht := tri_nonneg (v 0) (v 1); have hz := abs_nonneg (v 2)
  have a : tri (v 0) (v 1) ≤ 0 := by linarith
  obtain ⟨u, w, r⟩ := (tri_le ..).mp a; apply h; apply vec_ext <;> change _ = 0
  · linarith
  · linarith
  · exact abs_eq_zero.mp (by linarith)

private lemma gauge_smul (a : ℝ) (ha : 0 ≤ a) (v : V) :
    gauge (a • v) = a * gauge v := by
  change tri (a * v 0) (a * v 1) + |a * v 2| = a * (tri (v 0) (v 1) + |v 2|)
  rw [tri_hom _ _ _ ha, abs_mul, abs_of_nonneg ha, mul_add]

private def roof (q : Square) : ℝ :=
  1 - tri (3 * q.1.val - 1) (3 * q.2.val - 1)

private lemma roof_pos (q : Square) (h : xy q ≤ 1) : 0 ≤ roof q := by
  unfold roof
  apply sub_nonneg.mpr; apply (tri_le ..).mpr; unfold xy at h; constructor
  · linarith [q.1.2.1]
  · constructor <;> linarith [q.2.2.1]

private lemma roof_zero (q : Square) : roof q = 0 ↔ q.1 = 0 ∨ q.2 = 0 ∨ xy q = 1 := by
  constructor
  · intro h; unfold roof tri at h
    rcases
        max_cases (-(3 * q.1.val - 1))
          (max (-(3 * q.2.val - 1)) ((3 * q.1.val - 1) + (3 * q.2.val - 1))) with
        ⟨e, _⟩ | ⟨e, _⟩ <;>
      rw [e] at h
    · left; apply Subtype.ext; change q.1.val = 0; linarith
    · rcases
          max_cases (-(3 * q.2.val - 1)) ((3 * q.1.val - 1) + (3 * q.2.val - 1)) with
          ⟨e, _⟩ | ⟨e, _⟩ <;>
        rw [e] at h
      · right; left; apply Subtype.ext; change q.2.val = 0; linarith
      · right; right; unfold xy; linarith
  · rintro (a | b | c)
    · unfold roof tri; rw [a]; norm_num; grind [q.2.property.1, q.2.property.2]
    · unfold roof tri; rw [b]; norm_num; grind [q.1.property.1, q.1.property.2]
    · unfold roof tri; unfold xy at c; grind [q.1.property.1, q.2.property.1]

private def upper (q : Square) : V :=
  vec (3 * q.1.val - 1) (3 * q.2.val - 1) (roof q)

private def lower (q : Square) : V :=
  vec (3 * q.1.val - 1) (3 * q.2.val - 1) (-roof q)

private lemma rev_fix {q : Square} (h : xy q = 1) : reversal q = q := by
  unfold xy at h
  apply Prod.ext <;> apply Subtype.ext <;> change 1 - _ = _ <;> linarith

def sphereVec : C(Square, V) :=
  ⟨fun q ↦ if xy q ≤ 1 then upper q else lower (reversal q),
    by
    apply continuous_if_le (by unfold xy; fun_prop) continuous_const
    · apply Continuous.continuousOn
      apply vec_cont <;> fun_prop (disch := aesop) [roof, tri]
    · apply Continuous.continuousOn
      apply vec_cont <;> fun_prop (disch := aesop) [roof, tri, reversal]
    · intro q e; change xy q = 1 at e; rw [rev_fix e]
      refine vec_ext (v := upper q) (w := lower q) rfl rfl ?_
      change roof q = -roof q; rw [(roof_zero q).mpr (.inr (.inr e)), neg_zero]⟩

private lemma north (q : Square) (h : xy q ≤ 1) : sphereVec q = upper q :=
  ite_eq_left h

private lemma south (q : Square) (h : xy q ≤ 1) : sphereVec (reversal q) = lower q := by
  change (if xy (reversal q) ≤ 1 then _ else _) = _; split_ifs with a
  · rw [xy_rev] at a; have e : xy q = 1 := by linarith
    rw [rev_fix e]; refine vec_ext (v := upper q) (w := lower q) rfl rfl ?_
    change roof q = -roof q; rw [(roof_zero q).mpr (.inr (.inr e)), neg_zero]
  · rw [rev_rev]

private def base (q : Square) : Square :=
  if xy q ≤ 1 then q else reversal q

private lemma base_mem (q : Square) : xy (base q) ≤ 1 := by
  unfold base
  split_ifs with h
  · exact h
  · rw [xy_rev]; linarith

private lemma coordinates (q : Square) :
    sphereVec q 0 = 3 * (base q).1.val - 1 ∧
      sphereVec q 1 = 3 * (base q).2.val - 1 ∧ |sphereVec q 2| = roof (base q) := by
  have hi := roof_pos _ (base_mem q); unfold base at hi ⊢; split_ifs at hi ⊢ with h
  · rw [north q h]; exact ⟨rfl, rfl, abs_of_nonneg hi⟩
  · have eq : sphereVec q = lower (reversal q) := ite_eq_right h; rw [eq]
    exact ⟨rfl, rfl, (abs_neg _).trans (abs_of_nonneg hi)⟩

private lemma gauge_one (q : Square) : gauge (sphereVec q) = 1 := by
  obtain ⟨u, v, w⟩ := coordinates q; unfold gauge; rw [u, v, w]; unfold roof; ring

private lemma sphere_ne (q : Square) : sphereVec q ≠ 0 := by
  intro eq
  have e := gauge_one q; rw [eq] at e; simp [gauge, tri] at e

private def toSphere : C(Square, S2) :=
  ⟨fun q ↦
    ⟨NormedSpace.normalize (sphereVec q),
      mem_sphere_zero_iff_norm.mpr (norm_normalize (sphere_ne q))⟩,
    by
    apply Continuous.subtype_mk
    exact
      (sphereVec.continuous.norm.inv₀
            (fun q ↦ norm_ne_zero_iff.mpr (sphere_ne q))).smul
        sphereVec.continuous⟩

private lemma sphere_factors (b : Bool) (t : I) :
    toSphere (Pattern.fromSide b t) = toSphere (Pattern.sphere.toSide b t) := by
  let q := Pattern.fromSide b t
  have h : xy q ≤ 1 := by
    cases b <;> simpa [q, Pattern.fromSide, xy] using t.property.2
  have r : Pattern.sphere.toSide b t = reversal q := by
    cases b <;> simp [q, Pattern.toSide, Pattern.fromSide, reversal]
  have z : roof q = 0 :=
    (roof_zero q).mpr (by
      cases b
      · exact .inr (.inl rfl)
      · exact .inl rfl)
  apply Subtype.ext
  change NormedSpace.normalize (sphereVec q) = NormedSpace.normalize (sphereVec _)
  rw [r, north _ h, south _ h]; congr 1
  refine vec_ext (v := upper q) (w := lower q) rfl rfl ?_; change roof q = -roof q
  rw [z, neg_zero]

private lemma on_seam (q : Square) (z : roof q = 0) :
    Pattern.sphere.surfacePt q = Pattern.sphere.surfacePt (reversal q) := by
  rcases (roof_zero q).mp z with h | h | h
  · rcases q with ⟨x, y⟩; change x = 0 at h; subst x
    simpa [Pattern.fromSide, Pattern.toSide, reversal] using
      Pattern.sphere.glue true y
  · rcases q with ⟨x, y⟩; change y = 0 at h; subst y
    simpa [Pattern.fromSide, Pattern.toSide, reversal] using
      Pattern.sphere.glue false x
  · rw [rev_fix h]

private lemma base_fiber (q : Square) : q = base q ∨ q = reversal (base q) := by
  unfold base; split_ifs
  · exact .inl rfl
  · exact .inr (rev_rev q).symm

private lemma sphere_kernel (q r : Square) (e : toSphere q = toSphere r) :
    Pattern.sphere.surfacePt q = Pattern.sphere.surfacePt r := by
  let lift (a : S2) : V := (gauge a.val)⁻¹ • a.val
  have recov (s : Square) : lift (toSphere s) = sphereVec s := by
    have pos := norm_pos_iff.mpr (sphere_ne s)
    change
      (gauge (‖sphereVec s‖⁻¹ • sphereVec s))⁻¹ • (‖sphereVec s‖⁻¹ • sphereVec s) =
        _
    rw [gauge_smul _ (inv_nonneg.mpr pos.le), gauge_one, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ pos.ne', one_smul]
  have eq := congrArg lift e; rw [recov, recov] at eq
  obtain ⟨a, b, _⟩ := coordinates q; obtain ⟨c, d, _⟩ := coordinates r
  rw [eq, c] at a; rw [eq, d] at b
  have br : base q = base r := by apply Prod.ext <;> apply Subtype.ext <;> linarith
  have hi := base_mem q
  rcases base_fiber q with u | u <;> rcases base_fiber r with v | v <;>
    rw [← br] at v
  · rw [u, v]
  · have eo :=
      congrArg (fun w : V ↦ w 2)
        ((congrArg sphereVec u).symm.trans (eq.trans (congrArg sphereVec v)))
    rw [north _ hi, south _ hi] at eo; change roof (base q) = -roof (base q) at eo
    exact
      (congrArg Pattern.sphere.surfacePt u).trans
        ((on_seam _ (by linarith)).trans (congrArg Pattern.sphere.surfacePt v.symm))
  · have eo :=
      congrArg (fun w : V ↦ w 2)
        ((congrArg sphereVec u).symm.trans (eq.trans (congrArg sphereVec v)))
    rw [south _ hi, north _ hi] at eo; change -roof (base q) = roof (base q) at eo
    exact
      (congrArg Pattern.sphere.surfacePt u).trans
        ((on_seam _ (by linarith)).symm.trans
          (congrArg Pattern.sphere.surfacePt v.symm))
  · rw [u, v]

private lemma sphere_surj : Surjective toSphere := by
  intro p; have ha : gauge p.val > 0 := gauge_pos (ne_zero_of_mem_unit_sphere p)
  let v : V := (gauge p.val)⁻¹ • p.val
  have hv : gauge v = 1 := by
    rw [show gauge v = (gauge p.val)⁻¹ * gauge p.val from
        gauge_smul _ (inv_nonneg.mpr ha.le) _,
      inv_mul_cancel₀ ha.ne']
  have row : tri (v 0) (v 1) + |v 2| = 1 := hv
  have st : tri (v 0) (v 1) ≤ 1 := by linarith [abs_nonneg (v 2)]
  obtain ⟨a, b, c⟩ := (tri_le ..).mp st
  let q : Square :=
    (⟨(v 0 + 1) / 3, by constructor <;> linarith⟩,
      ⟨(v 1 + 1) / 3, by constructor <;> linarith⟩)
  have eq0 : 3 * q.1.val - 1 = v 0 := by change 3 * ((v 0 + 1) / 3) - 1 = v 0; ring
  have eq1 : 3 * q.2.val - 1 = v 1 := by change 3 * ((v 1 + 1) / 3) - 1 = v 1; ring
  have eq2 : roof q = |v 2| := by unfold roof; rw [eq0, eq1]; linarith
  have h : xy q ≤ 1 := by change (v 0 + 1) / 3 + (v 1 + 1) / 3 ≤ 1; linarith
  have norm : NormedSpace.normalize v = p.val :=
    (normalize_smul_of_pos (inv_pos.mpr ha) _).trans
      (normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp p.property))
  rcases le_total 0 (v 2) with hz | hz
  · refine ⟨q, Subtype.ext ?_⟩; change NormedSpace.normalize (sphereVec q) = p.val
    rw [north _ h, ← norm]; congr 1
    exact vec_ext eq0 eq1 (eq2.trans (abs_of_nonneg hz))
  · refine ⟨reversal q, Subtype.ext ?_⟩
    change NormedSpace.normalize (sphereVec _) = p.val; rw [south _ h, ← norm]
    congr 1; apply vec_ext eq0 eq1; change -roof q = v 2
    rw [eq2, abs_of_nonpos hz, neg_neg]

namespace Pattern
/-- **Two reflected edge pairs form a round two-sphere.**

Identify a square’s bottom and left sides with their reflections across its descending
diagonal, respectively the right and top sides. The quotient is homeomorphic to the metric
unit sphere in real Euclidean three-space. The two triangular halves of the square
correspond to the two halves of a triangular bipyramid before radial normalization.

Source: Derived here for the surface construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press
(2002), online edition, §2.1, Exercise 2, printed p. 131 (not read; unverified); the online
edition's date could not be verified. -/
def sphereModel : sphere.Surface ≃ₜ S2 :=
  sphere.identify toSphere sphere_factors sphere_surj sphere_kernel

lemma sphere_point (q : Square) :
    (sphereModel (sphere.surfacePt q)).val = NormedSpace.normalize (sphereVec q) :=
  congrArg Subtype.val
    (sphere.identify_point toSphere sphere_factors sphere_surj sphere_kernel q)

end Pattern
private def flip (q : Square) : Square :=
  (unitInterval.symm q.1, unitInterval.symm q.2)

private lemma flip2 (q : Square) : flip (flip q) = q := by simp [flip]

private def width (v : V) : ℝ :=
  max |v 0| |v 1| + |v 2|

private lemma width_smul (a : ℝ) (v : V) : width (a • v) = |a| * width v := by
  change max |a * v 0| |a * v 1| + |a * v 2| = |a| * (max |v 0| |v 1| + |v 2|)
  rw [abs_mul, abs_mul, abs_mul, mul_add, mul_max_of_nonneg _ _ (abs_nonneg _)]

private lemma width_pos {v : V} (h : v ≠ 0) : 0 < width v := by
  by_contra! e
  change max |v 0| |v 1| + |v 2| ≤ 0 at e; apply h
  apply vec_ext <;> change _ = 0 <;> apply abs_eq_zero.mp <;>
    linarith [le_max_left |v 0| |v 1|, le_max_right |v 0| |v 1|, abs_nonneg (v 0),
      abs_nonneg (v 1), abs_nonneg (v 2)]

private def cen (t : I) : ℝ :=
  2 * t.val - 1

private lemma cen_rev (t : I) : cen (unitInterval.symm t) = -cen t := by
  change 2 * (1 - t.val) - 1 = -(2 * t.val - 1); ring

private lemma cen_bound (t : I) : |cen t| ≤ 1 := by
  rw [abs_le]; unfold cen
  constructor <;> linarith [t.2.1, t.2.2]

private lemma cen_end (t : I) : |cen t| = 1 ↔ t = 0 ∨ t = 1 := by
  rw [abs_eq (by norm_num : 0 ≤ (1 : ℝ))]; unfold cen; constructor
  · rintro (e | e)
    · right; apply Subtype.ext; change t.val = 1; linarith
    · left; apply Subtype.ext; change t.val = 0; linarith
  · rintro (rfl | rfl) <;> norm_num

private lemma cen_inj : Injective cen := by
  intro x y h; unfold cen at h
  apply Subtype.ext; linarith

-- This upper square pyramid meets every real line. Two normalized
-- representatives of a line can differ only by sign on its boundary.
private def peak (q : Square) : ℝ :=
  1 - max |cen q.1| |cen q.2|

private lemma peak_nonneg (q : Square) : 0 ≤ peak q :=
  sub_nonneg.mpr (max_le (cen_bound _) (cen_bound _))

private lemma peak_zero (q : Square) :
    peak q = 0 ↔ (q.1 = 0 ∨ q.1 = 1) ∨ (q.2 = 0 ∨ q.2 = 1) := by
  constructor
  · intro h; unfold peak at h
    rcases max_cases |cen q.1| |cen q.2| with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h
    · exact .inl ((cen_end _).mp (by linarith))
    · exact .inr ((cen_end _).mp (by linarith))
  · intro h; change 1 - max _ _ = 0; apply sub_eq_zero.mpr; apply le_antisymm
    · rcases h with u | v
      · exact ((cen_end _).mpr u).symm.le.trans (le_max_left ..)
      · exact ((cen_end _).mpr v).symm.le.trans (le_max_right ..)
    · exact max_le (cen_bound _) (cen_bound _)

def planeVec : C(Square, V) :=
  ⟨fun q ↦ vec (cen q.1) (cen q.2) (peak q), by
    apply vec_cont <;> fun_prop [cen, peak]⟩

private lemma width_one (q : Square) : width (planeVec q) = 1 := by
  change max |cen q.1| |cen q.2| + |peak q| = 1; rw [abs_of_nonneg (peak_nonneg q)]
  unfold peak; ring

lemma planeVec_ne_zero (q : Square) : planeVec q ≠ 0 := by
  intro h
  have e := width_one q; rw [h] at e; simp [width] at e

private def toPlane : C(Square, RP2) :=
  ⟨fun q ↦ Projectivization.mk ℝ (planeVec q) (planeVec_ne_zero q),
    Projectivization.continuous_mk planeVec.continuous planeVec_ne_zero⟩

private lemma plane_eq (q r : Square) :
    toPlane q = toPlane r ↔ ∃ a : ℝ, a • planeVec r = planeVec q :=
  Projectivization.mk_eq_mk_iff' ℝ _ _ _ _

private lemma peak_flip (q : Square) : peak (flip q) = peak q := by
  simp [peak, flip, cen_rev]

private lemma plane_seams (b : Bool) (t : I) :
    toPlane (Pattern.fromSide b t) = toPlane (Pattern.plane.toSide b t) := by
  let q := Pattern.fromSide b t
  have r : Pattern.plane.toSide b t = flip q := by
    cases b <;> simp [Pattern.fromSide, Pattern.toSide, flip, q]
  have z : peak q = 0 :=
    (peak_zero _).mpr (by
      cases b
      · exact .inr (.inl rfl)
      · exact .inl (.inl rfl))
  rw [r]; apply (plane_eq ..).mpr; refine ⟨-1, ?_⟩; rw [neg_one_smul]; apply vec_ext
  · change -cen (unitInterval.symm q.1) = cen q.1; rw [cen_rev, neg_neg]
  · change -cen (unitInterval.symm q.2) = cen q.2; rw [cen_rev, neg_neg]
  · change -peak (flip q) = peak q; rw [peak_flip, z, neg_zero]

private lemma flip_edge (q : Square) (e : peak q = 0) :
    Pattern.plane.surfacePt q = Pattern.plane.surfacePt (flip q) := by
  rcases q with ⟨x, y⟩
  rcases (peak_zero _).mp e with (hx | hx) | (hy | hy) <;> dsimp only at *
  · subst x
    simpa [Pattern.fromSide, Pattern.toSide, flip] using Pattern.plane.glue true y
  · subst x
    simpa [Pattern.fromSide, Pattern.toSide, flip] using
      (Pattern.plane.glue true (unitInterval.symm y)).symm
  · subst y
    simpa [Pattern.fromSide, Pattern.toSide, flip] using Pattern.plane.glue false x
  · subst y
    simpa [Pattern.fromSide, Pattern.toSide, flip] using
      (Pattern.plane.glue false (unitInterval.symm x)).symm

private lemma plane_kernel (q r : Square) (e : toPlane q = toPlane r) :
    Pattern.plane.surfacePt q = Pattern.plane.surfacePt r := by
  obtain ⟨a, h⟩ := (plane_eq q r).mp e; have eq := congrArg width h
  rw [width_smul, width_one, width_one, mul_one] at eq
  rcases (abs_eq (by norm_num : 0 ≤ (1 : ℝ))).mp eq with rfl | rfl
  · rw [one_smul] at h
    exact
      congrArg Pattern.plane.surfacePt
        (Prod.ext (cen_inj (congrArg (fun v : V ↦ v 0) h.symm))
          (cen_inj (congrArg (fun v : V ↦ v 1) h.symm)))
  · rw [neg_one_smul] at h; have hz := congrArg (fun v : V ↦ v 2) h
    change -peak r = peak q at hz
    have zero : peak r = 0 := by linarith [peak_nonneg q, peak_nonneg r]
    have ant : q = flip r := by
      apply Prod.ext <;> apply cen_inj
      · change cen q.1 = cen (unitInterval.symm r.1); rw [cen_rev]
        exact congrArg (fun v : V ↦ v 0) h.symm
      · change cen q.2 = cen (unitInterval.symm r.2); rw [cen_rev]
        exact congrArg (fun v : V ↦ v 1) h.symm
    rw [ant]; exact (flip_edge r zero).symm

private lemma represented (w : V) (hw : width w = 1) (z : 0 ≤ w 2) :
    ∃ q : Square, planeVec q = w := by
  change max |w 0| |w 1| + |w 2| = 1 at hw; rw [abs_of_nonneg z] at hw
  have le : max |w 0| |w 1| ≤ 1 := by linarith
  have x := abs_le.mp ((le_max_left ..).trans le)
  have y := abs_le.mp ((le_max_right ..).trans le)
  let q : Square :=
    (⟨(w 0 + 1) / 2, by constructor <;> linarith [x.1, x.2]⟩,
      ⟨(w 1 + 1) / 2, by constructor <;> linarith [y.1, y.2]⟩)
  have a : cen q.1 = w 0 := by change 2 * ((w 0 + 1) / 2) - 1 = _; ring
  have b : cen q.2 = w 1 := by change 2 * ((w 1 + 1) / 2) - 1 = _; ring
  refine ⟨q, vec_ext a b ?_⟩; change 1 - max |cen q.1| |cen q.2| = _; rw [a, b]
  linarith

private lemma plane_surj : Surjective toPlane := by
  intro p; obtain ⟨v, hv⟩ := Projectivization.exists_mk_sphere_eq p
  have pos := width_pos (ne_zero_of_mem_unit_sphere v)
  let a : ℝ := if 0 ≤ v.val 2 then (width v.val)⁻¹ else -(width v.val)⁻¹
  have wa : width (a • v.val) = 1 := by
    rw [width_smul]; unfold a
    split_ifs <;>
      simp [abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  have hz : 0 ≤ (a • v.val) 2 := by
    change 0 ≤ a * v.val 2; unfold a
    split_ifs with h
    · exact mul_nonneg (inv_pos.mpr pos).le h
    · exact
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_pos.mpr pos).le)
        (le_of_not_ge h)
  obtain ⟨q, hq⟩ := represented _ wa hz; refine ⟨q, Eq.trans ?_ hv⟩
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr; exact ⟨a, hq.symm⟩

namespace Pattern
/-- **Antipodal boundary points of a square represent the real projective plane.**

Pair the bottom edge of the square with the top in reverse order, and the left with the
right in reverse order. The resulting quotient is homeomorphic to the space of lines through
the origin in real Euclidean three-space. Interior square points give representatives of
positive height; opposite representatives are identified only on the boundary.

Source: Derived here for the surface exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press
(2002), online edition, Chapter 0, Example 0.4, printed p. 6, and §2.1, Exercise 2, printed p. 131
(not read; unverified); the online edition's date could not be verified. -/
def planeModel : plane.Surface ≃ₜ RP2 :=
  plane.identify toPlane plane_seams plane_surj plane_kernel

lemma plane_point (q : Square) :
    planeModel (plane.surfacePt q) =
      Projectivization.mk ℝ (planeVec q) (planeVec_ne_zero q) :=
  plane.identify_point toPlane plane_seams plane_surj plane_kernel q

end Pattern
lemma sphere_coordinates (q : Square) :
    (q.1.val + q.2.val ≤ 1 →
        (Pattern.sphereModel (Pattern.sphere.surfacePt q)).val =
          let x := 3 * q.1.val - 1
          let y := 3 * q.2.val - 1
          NormedSpace.normalize
            (WithLp.toLp 2 ![x, y, 1 - max (-x) (max (-y) (x + y))] : V)) ∧
      (1 ≤ q.1.val + q.2.val →
        (Pattern.sphereModel (Pattern.sphere.surfacePt q)).val =
          let x := 3 * (1 - q.2.val) - 1
          let y := 3 * (1 - q.1.val) - 1
          NormedSpace.normalize
            (WithLp.toLp 2 ![x, y, max (-x) (max (-y) (x + y)) - 1] : V)) := by
  constructor
  · intro h; rw [Pattern.sphere_point, north q h]; rfl
  · intro h
    have hi : xy (reversal q) ≤ 1 := by rw [xy_rev]; change 1 ≤ xy q at h; linarith
    have eq : sphereVec q = lower (reversal q) := by
      simpa only [rev_rev] using south (reversal q) hi
    rw [Pattern.sphere_point, eq]; congr 1
    apply vec_ext <;>
      first
      | rfl
      | exact neg_sub _ _

lemma plane_coordinates (q : Square) :
    planeVec q =
      WithLp.toLp 2
        ![2 * q.1.val - 1, 2 * q.2.val - 1,
          1 - max |2 * q.1.val - 1| |2 * q.2.val - 1|] :=
  by unfold planeVec cen peak vec; rfl

end TetrahedronPairs
