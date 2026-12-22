/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Equiv
import MathlibExt.Topology.Convenient.QuotientProduct
import Mathlib.Topology.Perfect
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

/-!
# Expanding tangent circles and the weak bouquet

The circle with label `n` has radius `n + 1`. Unlike the shrinking Hawaiian earring, its
remote arc escapes every bounded set as the label grows. Pinching a fixed angular collar
provides a continuous inverse up to based homotopy for the natural map from the weak wedge.
-/

public noncomputable section
open Metric Set Topology Filter Function ContinuousMap
open scoped unitInterval
namespace ExpandingCircles

private abbrev rad (n : ℕ) : ℝ := (n : ℝ) + 1
private theorem pos (n : ℕ) : 0 < rad n := by dsimp [rad]; positivity
private def val (n : ℕ) (w : Circle) : ℂ := rad n • (1 - (w : ℂ))
private lemma norm_val (n : ℕ) (w : Circle) : ‖val n w‖ = rad n * ‖1 - (w : ℂ)‖ := by
  rw [val, norm_smul, Real.norm_eq_abs, abs_of_pos (pos n)]
private lemma sphere_val (n : ℕ) (w : Circle) : val n w ∈ sphere ((rad n : ℝ) : ℂ) (rad n) := by
  rw [mem_sphere, dist_eq_norm]; have e : val n w - (rad n : ℂ) = -(rad n • (w : ℂ)) := by
    simp [val, Complex.real_smul]; ring
  rw [e, norm_neg, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (pos n)]

abbrev Plane := ↥(⋃ n : ℕ, sphere (((n : ℝ) + 1 : ℝ) : ℂ) ((n : ℝ) + 1))

def petal (n : ℕ) : C(Circle, Plane) :=
  ⟨fun w ↦ ⟨val n w, mem_iUnion.mpr ⟨n, sphere_val n w⟩⟩, by dsimp [val]; fun_prop⟩

def origin : Plane := petal 0 1
@[simp] theorem origin_val : origin.val = 0 := by simp [origin, petal, val]
@[simp] theorem petal_one (n : ℕ) : petal n 1 = origin := by
  apply Subtype.ext; simp [petal, val, origin_val]

private def index (z : Plane) : ℕ := (mem_iUnion.mp z.property).choose
private lemma lies (z : Plane) : z.val ∈ sphere ((rad (index z) : ℝ) : ℂ) (rad (index z)) :=
  (mem_iUnion.mp z.property).choose_spec
private def angle (n : ℕ) (z : ℂ) : ℂ := 1 - z / (rad n : ℂ)
private def unit (z : Plane) : Circle := ⟨angle (index z) z.val, by
  let r := rad (index z)
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos (index z)).ne'
  have eq : angle (index z) z.val = -(z.val - r) / r := by dsimp [angle, r] at *; field_simp; ring
  have h : ‖z.val - (r : ℂ)‖ = r := by simpa only [mem_sphere, dist_eq_norm] using lies z
  apply mem_sphere_zero_iff_norm.mpr
  rw [eq, norm_div, norm_neg, h, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (pos _), div_self (pos _).ne']⟩

private lemma rep (z : Plane) : petal (index z) (unit z) = z := by
  apply Subtype.ext; change rad (index z) • (1 - (1 - z.val / _)) = z.val
  rw [sub_sub_cancel, Complex.real_smul]; field_simp [show (rad (index z) : ℂ) ≠ 0 by
    exact_mod_cast (pos (index z)).ne']

private lemma read_radius {z : ℂ} {r : ℝ} (h : z ∈ sphere (r : ℂ) r) :
    Complex.normSq z = 2 * z.re * r := by
  have eq : ‖z - (r : ℂ)‖ = r := by simpa only [mem_sphere, dist_eq_norm] using h
  have sq := congrArg (· ^ 2) eq
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, sub_zero] at sq
  rw [Complex.normSq_apply]; nlinarith
private lemma idx_eq {z : Plane} (hz : z ≠ origin) {n : ℕ}
    (h : z.val ∈ sphere (rad n : ℂ) (rad n)) :
    index z = n := by
  have a := read_radius (lies z); have b := read_radius h
  have ne : Complex.normSq z.val ≠ 0 := by
    rw [ne_eq, Complex.normSq_eq_zero]; intro he; exact hz (Subtype.ext (he.trans origin_val.symm))
  have hn : 2 * z.val.re ≠ 0 := fun e ↦ ne (by simpa [e] using a)
  have eq := mul_left_cancel₀ hn (a.symm.trans b); dsimp [rad] at eq
  exact_mod_cast add_right_cancel eq
private lemma locally_same {z : Plane} (hz : z ≠ origin) : ∀ᶠ y in 𝓝 z, index y = index z := by
  let f (y : Plane) := Complex.normSq y.val / (2 * y.val.re)
  have valf (y : Plane) (h : y ≠ origin) : f y = rad (index y) := by
    have ne : y.val ≠ 0 := fun he ↦ h (Subtype.ext (he.trans origin_val.symm))
    have e := read_radius (lies y)
    have d : 2 * y.val.re ≠ 0 := fun hd ↦
      (Complex.normSq_eq_zero.not.mpr ne) (by simpa [hd] using e)
    exact (div_eq_iff d).mpr (e.trans (mul_comm ..))
  have d : 2 * z.val.re ≠ 0 := by
    intro h; have e := read_radius (lies z); rw [h, zero_mul, Complex.normSq_eq_zero] at e
    exact hz (Subtype.ext (e.trans origin_val.symm))
  have fc : ContinuousAt f z :=
    (Complex.continuous_normSq.comp continuous_subtype_val).continuousAt.div
    (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)).continuousAt d
  filter_upwards [fc (ball_mem_nhds (f z) (show (0 : ℝ) < 1 by norm_num)),
    isOpen_compl_singleton.mem_nhds hz] with y hy hy'
  change dist (f y) (f z) < 1 at hy; rw [valf y hy', valf z hz, Real.dist_eq, abs_lt] at hy
  dsimp [rad] at hy; exact_mod_cast (show (index y : ℝ) = index z by
    rcases lt_trichotomy (index y) (index z) with h | h | h
    · have : (index y : ℝ) + 1 ≤ index z := by exact_mod_cast h
      linarith
    · exact_mod_cast h
    · have : (index z : ℝ) + 1 ≤ index y := by exact_mod_cast h
      linarith)

private lemma petal_inj (n : ℕ) : Injective (petal n) := by
  intro x y h; apply Subtype.ext; have eq := congrArg Subtype.val h
  change rad n • (1 - (x : ℂ)) = rad n • (1 - (y : ℂ)) at eq
  simpa using (smul_right_injective ℂ (pos n).ne' eq)
private lemma petal_eq_iff {n m : ℕ} {x y : Circle} :
    petal n x = petal m y ↔ (n = m ∧ x = y) ∨ (x = 1 ∧ y = 1) := by
  constructor
  · intro h; by_cases hz : petal n x = origin
    · right; exact ⟨petal_inj n (hz.trans (petal_one n).symm),
        petal_inj m (h.symm.trans (hz.trans (petal_one m).symm))⟩
    · have e := (idx_eq hz (sphere_val n x)).symm.trans
        (idx_eq hz (by rw [h]; exact sphere_val m y))
      subst m; exact Or.inl ⟨rfl, petal_inj n h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/- Quotient of the topological disjoint union (the index has the discrete topology). -/
def petals : Setoid (ℕ × Circle) := Setoid.ker fun p ↦ petal p.1 p.2
abbrev Wedge := Quotient petals

def arm (n : ℕ) : C(Circle, Wedge) := ⟨fun x ↦ Quotient.mk petals (n, x),
  continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩
def vertex : Wedge := arm 0 1
@[simp] theorem arm_one (n : ℕ) : arm n 1 = vertex :=
  Quotient.sound (by exact (petal_one n).trans (petal_one 0).symm)
theorem arm_eq {x y : Circle} {n m : ℕ} : arm n x = arm m y ↔
    (n = m ∧ x = y) ∨ (x = 1 ∧ y = 1) := by exact Quotient.eq.trans petal_eq_iff

private lemma indexed {B : Type*} [TopologicalSpace B] (g : ℕ × Circle → B)
    (h : ∀ n, Continuous fun x ↦ g (n, x)) : Continuous g := by
  rw [continuous_iff_continuousAt]; rintro ⟨n, x⟩
  apply (continuousAt_congr (g := fun p : ℕ × Circle ↦ g (n, p.2)) ?_).mpr
    ((h n).comp continuous_snd).continuousAt
  have nh := (isOpen_discrete ({n} : Set ℕ)).mem_nhds (mem_singleton n)
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds nh] with p hp
  change p.1 = n at hp; cases p; simp_all

def project : C(Wedge, Plane) := ⟨Quotient.lift (fun p ↦ petal p.1 p.2) (fun _ _ h ↦ h),
  continuous_quot_lift _ (indexed _ fun n ↦ (petal n).continuous)⟩
@[simp] theorem project_arm (n : ℕ) (w : Circle) : project (arm n w) = petal n w := by rfl

/- The geometric parametrization uses the oriented unit circle marked at one. -/
theorem petal_val (n : ℕ) (w : Circle) : (petal n w).val = ((n : ℝ) + 1) • (1 - (w : ℂ)) := by
  rfl

theorem arm_surjective (z : Wedge) : ∃ (n : ℕ) (w : Circle), arm n w = z := by
  obtain ⟨⟨n, w⟩, rfl⟩ := Quotient.exists_rep z; exact ⟨n, w, rfl⟩

/- Glue continuous maps on the arms whose values at the vertex agree. -/
def desc {Y : Type*} [TopologicalSpace Y] (g : ℕ → C(Circle, Y)) (y : Y) (h : ∀ n, g n 1 = y) :
    C(Wedge, Y) := ⟨Quotient.lift (fun p : ℕ × Circle ↦ g p.1 p.2) (by
      rintro ⟨n, x⟩ ⟨m, z⟩ e
      rcases petal_eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (h n).trans (h m).symm), continuous_quot_lift _ (indexed _ fun n ↦ (g n).continuous)⟩

@[simp] theorem desc_arm {Y : Type*} [TopologicalSpace Y] (g : ℕ → C(Circle, Y))
    (y : Y) (h : ∀ n, g n 1 = y) (n : ℕ) (w : Circle) : desc g y h (arm n w) = g n w := by rfl

-- The weight interpolates from the identity to a pinch; normalization stays away
-- from zero since a point with chordal distance at least one does not move.
private def cut (w : Circle) : ℝ := min 1 (max 0 (2 - 2 * ‖(w : ℂ) - 1‖))
private def weight (t : I) (w : Circle) := 1 - (t : ℝ) * cut w
private lemma wt (t : I) (w : Circle) : weight t w ∈ Icc (0 : ℝ) 1 := by
  have c : cut w ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left c.1 t.property.2).trans c.2),
    sub_le_self _ (mul_nonneg t.property.1 c.1)⟩
private def segment (t : I) (w : Circle) : ℂ := 1 + weight t w • ((w : ℂ) - 1)
private lemma seg_bound (t : I) (w : Circle) : ‖segment t w - 1‖ ≤ ‖(w : ℂ) - 1‖ := by
  rw [segment, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (wt t w).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (wt t w).2
private lemma seg_ne (t : I) (w : Circle) : segment t w ≠ 0 := by
  by_cases h : 1 ≤ ‖(w : ℂ) - 1‖
  · have c : cut w = 0 := by simp [cut, max_eq_left (by linarith : 2 - 2 * ‖(w : ℂ) - 1‖ ≤ 0)]
    simp [segment, weight, c]
  · intro e; have a := seg_bound t w; rw [e] at a; exact h (by simpa using a)
private def pinch : C(I × Circle, Circle) where
  toFun z := ⟨segment z.1 z.2 / (‖segment z.1 z.2‖ : ℝ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (seg_ne z.1 z.2))])⟩
  continuous_toFun := Continuous.subtype_mk (by
    have cs : Continuous fun z : I × Circle ↦ segment z.1 z.2 := by
      unfold segment weight cut; fun_prop
    exact cs.div (Complex.continuous_ofReal.comp cs.norm) (fun z ↦
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (seg_ne z.1 z.2)))) _
private lemma pinch_start (w : Circle) : pinch (0, w) = w := by
  apply Subtype.ext; change segment 0 w / _ = _; simp [segment, weight]
private lemma pinch_fixed (t : I) : pinch (t, 1) = 1 := by
  apply Subtype.ext; change segment t 1 / _ = 1; simp [segment]
private lemma pinch_close (w : Circle) (h : ‖(w : ℂ) - 1‖ ≤ 1 / 2) : pinch (1, w) = 1 := by
  have c : cut w = 1 :=
    min_eq_left ((show 1 ≤ 2 - 2 * ‖(w : ℂ) - 1‖ by linarith).trans (le_max_right ..))
  apply Subtype.ext; change segment 1 w / _ = 1; simp [segment, weight, c]
private lemma pinch_bound (t : I) (w : Circle) : ‖(pinch (t, w) : ℂ) - 1‖ ≤ 2 * ‖(w : ℂ) - 1‖ := by
  let v := segment t w
  have he : ((pinch (t, w) : Circle) : ℂ) * (‖v‖ : ℝ) = v := div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (seg_ne t w)))
  have h₁ : ‖(pinch (t, w) : ℂ) - v‖ ≤ ‖v - 1‖ := by
    calc ‖(pinch (t, w) : ℂ) - v‖ = ‖(pinch (t, w) : ℂ) * (1 - (‖v‖ : ℝ))‖ := by
            congr 1; rw [mul_sub, mul_one, he]
         _ = |1 - ‖v‖| := by rw [norm_mul, Circle.norm_coe, one_mul, ← Complex.ofReal_one,
           ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
         _ ≤ ‖v - 1‖ := by simpa [abs_sub_comm] using abs_norm_sub_norm_le v (1 : ℂ)
  have h₂ := dist_triangle (pinch (t, w) : ℂ) v 1
  simp only [dist_eq_norm] at h₂; linarith [show ‖v - 1‖ ≤ _ from seg_bound t w]

private lemma project_inj : Injective project := by
  intro x y; induction x using Quotient.inductionOn with | _ p =>
    induction y using Quotient.inductionOn with | _ q =>
      intro he; exact Quotient.sound (s := petals) he
private def raw (z : Plane) := arm (index z) (unit z)
private lemma project_raw (z : Plane) : project (raw z) = z := rep z
private lemma raw_project (z : Wedge) : raw (project z) = z := project_inj (project_raw _)
private lemma raw_origin : raw origin = vertex := project_inj (project_raw origin)

private lemma raw_at {z : Plane} (hz : z ≠ origin) : ContinuousAt raw z := by
  have h : ContinuousAt (fun p : Plane ↦ ((unit p : Circle) : ℂ)) z := by
    apply (continuousAt_congr (g := fun p : Plane ↦ angle (index z) p.val) ?_).mpr
      (by unfold angle; fun_prop)
    filter_upwards [locally_same hz] with y hy
    change angle (index y) y.val = _; rw [hy]
  have hu : ContinuousAt unit z := IsInducing.subtypeVal.continuousAt_iff.mpr h
  apply (continuousAt_congr (g := fun p ↦ arm (index z) (unit p)) ?_).mpr
    ((arm _).continuous.continuousAt.comp hu)
  filter_upwards [locally_same hz] with y hy; simp only [raw, hy]

private def deform (z : I × Wedge) : Wedge := Quotient.liftOn z.2
  (fun p : ℕ × Circle ↦ arm p.1 (pinch (z.1, p.2))) (by
    rintro ⟨n, x⟩ ⟨m, y⟩ eq; rcases petal_eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp [pinch_fixed])
private theorem continuous_deform : Continuous deform := by
  apply (isQuotientMap_quotient_mk' (s := petals) |>.prodMap_right (K := I)).continuous_iff.mpr
  rw [continuous_iff_continuousAt]; rintro ⟨t, n, w⟩
  apply (continuousAt_congr (g := fun p : I × (ℕ × Circle) ↦ arm n (pinch (p.1, p.2.2))) ?_).mpr
    (by fun_prop)
  have h : Continuous (fun p : I × (ℕ × Circle) ↦ p.2.1) := continuous_snd.fst
  have nh := (isOpen_discrete {n}).mem_nhds (mem_singleton n)
  filter_upwards [h.continuousAt.preimage_mem_nhds nh] with p hp
  rcases p with ⟨s, m, x⟩; change m = n at hp; subst m; rfl
private lemma deform_arm (s : I) (n : ℕ) (x : Circle) :
    deform (s, arm n x) = arm n (pinch (s, x)) := rfl
private lemma deform_vertex (s : I) : deform (s, vertex) = vertex := by
  change deform (s, arm 0 1) = _; rw [deform_arm, pinch_fixed, arm_one]
private lemma deform_zero (y : Wedge) : deform (0, y) = y := by
  induction y using Quotient.inductionOn with | _ p =>
    change deform (0, arm p.1 p.2) = _; rw [deform_arm, pinch_start]; rfl

private lemma size_unit (z : Plane) : ‖(unit z : ℂ) - 1‖ ≤ ‖z.val‖ := by
  have hn := congrArg (fun y : Plane ↦ ‖y.val‖) (rep z)
  change ‖val _ _‖ = _ at hn; rw [norm_val, norm_sub_rev (1 : ℂ)] at hn
  rw [← hn]; exact le_mul_of_one_le_left (norm_nonneg _) (by
    dsimp [rad]; linarith [Nat.cast_nonneg (α := ℝ) (index z)])

private lemma return_near (z : Plane) (h : ‖z.val‖ ≤ 1 / 2) : deform (1, raw z) = vertex := by
  rw [raw, deform_arm, pinch_close _ ((size_unit z).trans h), arm_one]

/-- **Pinching a collar gives a continuous map from the planar circles to the weak wedge.**
The inverse petal coordinates are continuous away from the common vertex. To obtain a
continuous map at the origin too, collapse the angular collar of chordal radius $1/2$ on
every unit circle. The resulting map is constant on the whole planar ball of radius $1/2$.

Source: Derived for the equivalence posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 20, p. 55. -/
def recover : C(Plane, Wedge) where
  toFun z := deform (1, raw z)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases h : z = origin
    · subst z; apply (continuousAt_congr (g := fun _ ↦ vertex) ?_).mpr continuousAt_const
      have nh := continuous_subtype_val.continuousAt
        (ball_mem_nhds origin.val (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [nh] with y hy; apply return_near
      change dist y.val origin.val < _ at hy; simpa [origin_val] using hy.le
    · exact continuous_deform.continuousAt.comp (continuousAt_const.prodMk (raw_at h))

theorem recover_small (z : Plane) (h : ‖z.val‖ ≤ 1 / 2) : recover z = vertex := return_near z h

theorem recover_far (n : ℕ) (w : Circle) (h : 1 ≤ ‖(w : ℂ) - 1‖) :
    recover (petal n w) = arm n w := by
  have c : cut w = 0 := by simp [cut, max_eq_left (by linarith : 2 - 2 * ‖(w : ℂ) - 1‖ ≤ 0)]
  have e : pinch (1, w) = w := by
    apply Subtype.ext; change segment 1 w / _ = _; simp [segment, weight, c]
  change deform (1, raw (project (arm n w))) = _; rw [raw_project, deform_arm, e]

private lemma plane_bound (s : I) (z : Plane) :
    ‖(project (deform (s, raw z))).val‖ ≤ 2 * ‖z.val‖ := by
  have hn := congrArg (fun y : Plane ↦ ‖y.val‖) (rep z)
  change ‖val _ _‖ = _ at hn; rw [← hn, raw, deform_arm, project_arm]
  change ‖val _ _‖ ≤ _; rw [norm_val, norm_val, norm_sub_rev (1 : ℂ), norm_sub_rev (1 : ℂ)]
  calc _ ≤ rad (index z) * (2 * ‖(unit z : ℂ) - 1‖) := mul_le_mul_of_nonneg_left
           (pinch_bound s (unit z)) (pos _).le
       _ = _ := by ring

private def planarDeform : C(I × Plane, Plane) where
  toFun p := project (deform (p.1, raw p.2))
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; rintro ⟨s, z⟩; by_cases h : z = origin
    · subst z; apply IsInducing.subtypeVal.continuousAt_iff.mpr
      have ez : (project (deform (s, raw origin))).val = 0 := by
        rw [raw_origin, deform_vertex]; exact origin_val
      rw [Metric.continuousAt_iff]; intro ε he
      refine ⟨ε / 2, by positivity, ?_⟩; rintro ⟨t, y⟩ hy
      have bound := plane_bound t y
      change dist (project (deform (t, raw y))).val (project (deform (s, raw origin))).val < ε
      rw [ez, dist_zero_right]; have near := (le_max_right _ _).trans_lt hy
      change dist y.val origin.val < _ at near; rw [origin_val, dist_zero_right] at near; linarith
    · have hs : ContinuousAt (fun p : I × Plane ↦ raw p.2) (s, z) :=
        (raw_at h).comp (g := raw) (f := (Prod.snd : I × Plane → Plane)) (x := (s, z))
          continuous_snd.continuousAt
      have hh : ContinuousAt (fun p : I × Plane ↦ (p.1, raw p.2)) (s, z) :=
        continuous_fst.continuousAt.prodMk hs
      exact project.continuous.continuousAt.comp (continuous_deform.continuousAt.comp hh)

@[simp] theorem project_vertex : project vertex = origin := by rfl
@[simp] theorem recover_origin : recover origin = vertex := by
  change deform (1, raw origin) = vertex; rw [raw_origin, deform_vertex]

/-- **The growing-circle comparison has inverse homotopies fixed at the common vertex.**
The parametrization from the quotient wedge sends each marked unit circle to the planar
circle of radius $n+1$. It has a continuous homotopy inverse, and both composites deform
to the identity without moving the vertex. On the plane, all intermediate maps satisfy a
uniform bound $|H(t,z)|\le 2|z|$ at the origin.

Source: The homotopy equivalence is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 20, p. 55. The marked inverse homotopies are constructed here. -/
theorem based_homotopies : (ContinuousMap.id Wedge).HomotopicRel (recover.comp project) {vertex} ∧
    (ContinuousMap.id Plane).HomotopicRel (project.comp recover) {origin} := by
  constructor
  · refine ⟨⟨⟨⟨deform, continuous_deform⟩, deform_zero, ?_⟩, ?_⟩⟩
    · intro x; change _ = deform (1, raw (project x)); rw [raw_project]
    · rintro t _ rfl; exact deform_vertex t
  · refine ⟨⟨⟨planarDeform, ?_, fun _ ↦ rfl⟩, ?_⟩⟩
    · intro x; change project (deform (0, raw x)) = x; rw [deform_zero, project_raw]
    · rintro t _ rfl; change project (deform (t, raw origin)) = _
      rw [raw_origin, deform_vertex, project_vertex]; rfl

/-- **Expanding tangent circles have the homotopy type of the countable weak wedge.**
Give the union of the circles with centers $(n,0)$ and radii $n$, for $n=1,2,\ldots$,
the subspace topology from the complex plane. Give the wedge its quotient topology
from the disjoint union of circles. The natural continuous bijection is a homotopy
equivalence; its inverse up to homotopy pinches a collar, rather than using the
discontinuous set-theoretic inverse.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 20, p. 55. -/
def equivalence : Wedge ≃ₕ Plane where
  toFun := project
  invFun := recover
  left_inv := ⟨based_homotopies.1.some.toHomotopy.symm⟩
  right_inv := ⟨based_homotopies.2.some.toHomotopy.symm⟩

theorem project_bijective : Bijective project := ⟨project_inj, fun z ↦ ⟨raw z, project_raw z⟩⟩

/-- **A closed selector in the weak bouquet meets each circle in its one chosen point.**
Choose one nonvertex point on each circle of the countable quotient wedge. The resulting
set is closed, because its inverse image on each summand is a singleton. In particular the
complement is a neighborhood of the common vertex, with independent choices on the arms.

Source: The closed selector is the weak-wedge argument in the ATLAS homotopy-theory
roadmap, “The shrinking circles and the countable wedge”. It is used here for the different
nonhomeomorphism posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 20, p. 55. -/
theorem closed_selector (f : ℕ → Circle) (hf : ∀ n, f n ≠ 1) :
    IsClosed (range fun n ↦ arm n (f n)) := by
  rw [← (isQuotientMap_quotient_mk' (s := petals)).isClosed_preimage]
  have e : (Quotient.mk petals ⁻¹' range (fun n ↦ arm n (f n))) =
      {p : ℕ × Circle | f p.1 = p.2} := by
    ext ⟨n, x⟩; change (∃ m, arm m (f m) = arm n x) ↔ f n = x
    constructor
    · rintro ⟨m, h⟩; rcases arm_eq.mp h with ⟨rfl, rfl⟩ | ⟨a, _⟩
      · rfl
      · exact (hf m a).elim
    · rintro rfl; exact ⟨n, rfl⟩
  erw [e]; exact isClosed_eq ((continuous_of_discreteTopology (f := f)).comp continuous_fst)
    continuous_snd

/-- **The weak circle bouquet has no countable neighborhood basis at its vertex.**
From each candidate neighborhood with index $n$, pick a nonvertex point on circle $n$.
Deleting those chosen points gives a vertex neighborhood containing none of the candidates
as a subset. This concerns the weak quotient topology, not the planar subspace topology.

Source: Derived using the closed-selector argument in the ATLAS homotopy-theory roadmap
for the nonhomeomorphism posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 20, p. 55. -/
theorem vertex_not_countably_generated : ¬ (𝓝 vertex).IsCountablyGenerated := by
  intro h
  obtain ⟨U, basis⟩ := (𝓝 vertex).exists_antitone_basis
  have pick (n : ℕ) : ∃ x : Circle, x ≠ 1 ∧ arm n x ∈ U n := by
    have hu : U n ∈ 𝓝 (arm n 1) := by rw [arm_one]; exact basis.mem n
    have hv : arm n ⁻¹' U n ∈ 𝓝 (1 : Circle) := (arm n).continuous.continuousAt hu
    have g := (Filter.Eventually.filter_mono nhdsWithin_le_nhds hv).and
      (self_mem_nhdsWithin : {1}ᶜ ∈ 𝓝[≠] (1 : Circle))
    have : Nontrivial Circle := ⟨⟨-1, 1, Circle.neg_ne_self 1⟩⟩
    have := PerfectSpace.not_isolated (1 : Circle)
    obtain ⟨x, hx, hn⟩ := g.exists; exact ⟨x, hn, hx⟩
  choose f hf hU using pick
  have base : vertex ∉ range (fun n ↦ arm n (f n)) := by
    rintro ⟨m, hm⟩; rw [← arm_one m] at hm
    rcases arm_eq.mp hm with ⟨_, h⟩ | ⟨h, _⟩ <;> exact hf m h
  obtain ⟨n, _, hn⟩ := basis.toHasBasis.mem_iff.mp
    ((closed_selector f hf).isOpen_compl.mem_nhds base)
  exact hn (hU n) ⟨n, rfl⟩

/-- **The growing tangent circles are not homeomorphic to the countable weak bouquet.**
The growing circles have a metric subspace topology and thus countable neighborhood bases
everywhere. The weak bouquet has no such basis at the vertex. This rules out every
homeomorphism, not just the inverse to the continuous bijection that preserves petal labels.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 20, p. 55. The first-countability argument uses the independent
neighborhoods of the weak wedge. -/
theorem not_homeomorphic : ¬ Nonempty (Wedge ≃ₜ Plane) := by
  rintro ⟨e⟩; have := e.isEmbedding.firstCountableTopology
  exact vertex_not_countably_generated inferInstance

/-- **Pinching the growing circles sends each compact set into finitely many bouquet arms.**
The homotopy inverse collapses a fixed angular collar of the origin on each circle. A
point not collapsed on the circle of radius $r$ has norm greater than $r/2$. Thus the
image of any compact family uses a finite initial set of labels, even if the original
family meets infinitely many circles near the origin.

Source: Derived for the equivalence posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 20, p. 55. -/
theorem compact_recover {K : Set Plane} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ z ∈ K, recover z = vertex ∨ ∃ n < N, recover z ∈ range (arm n) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun z : Plane ↦ z.val)
    continuous_subtype_val.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B); refine ⟨N, fun z hz ↦ ?_⟩
  by_cases h : ‖(unit z : ℂ) - 1‖ ≤ 1 / 2
  · left; change deform (1, arm _ _) = _; rw [deform_arm, pinch_close _ h, arm_one]
  · right; refine ⟨index z, ?_, pinch (1, unit z), rfl⟩
    have eq := congrArg (fun y : Plane ↦ ‖y.val‖) (rep z)
    change ‖val _ _‖ = _ at eq; rw [norm_val, norm_sub_rev (1 : ℂ)] at eq
    have lo := mul_lt_mul_of_pos_left (lt_of_not_ge h) (pos (index z)); have hi := hB z hz
    dsimp [rad] at lo eq; exact_mod_cast (show (index z : ℝ) < N by linarith)

end ExpandingCircles
