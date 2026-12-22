/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import MathlibExt.Topology.Category.TopCat.MappingCone
import MathlibExt.Topology.Covering.CyclicWedge
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Tactic

/-! # The symmetric square of the circle

The unordered pair includes its multiplicities, in the quotient topology on `Sym2 Circle`.
The Möbius band and the mapping-cone comparison are posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §4.K, Exercise 4, p. 486, referring to Example 4K.5, p. 482.
-/

public section
noncomputable section
open Set Function Topology
open scoped unitInterval

namespace CircleSymmetricSquare

local notation "J" => Set.Icc (-1 : ℝ) 1
local notation "Pairs" => Sym2 Circle

private abbrev angle :=
  AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)

abbrev turn (s : ℝ) : Circle := Real.fourierChar s

private lemma turn_angle (s : ℝ) : turn s = angle (s : UnitAddCircle) := by
  rw [angle, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]; rfl

lemma continuous_turn : Continuous turn := Real.continuous_fourierChar

lemma turn_add (a b : ℝ) : turn (a + b) = turn a * turn b := Real.fourierChar.map_add_eq_mul ..

lemma turn_zero : turn 0 = 1 := Real.fourierChar.map_zero_eq_one

lemma turn_one : turn 1 = 1 := by
  rw [turn_angle, AddCircle.coe_period]; simp [angle, AddCircle.homeomorphCircle_apply]

private lemma square_surj (q : Circle) : ∃ c : Circle, c ^ 2 = q :=
  (Circle.isQuotientCoveringMap_npow 2).surjective q

private def cmul : C(Circle × Circle, Circle) :=
  ⟨fun z ↦ z.1 * z.2, continuous_fst.mul continuous_snd⟩

private def csum : C(Circle × Circle, ℂ) :=
  ⟨fun z ↦ (z.1 : ℂ) + (z.2 : ℂ),
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)⟩

private lemma pair_q : IsQuotientMap (fun z : Circle × Circle ↦ s(z.1, z.2)) :=
  isQuotientMap_quot_mk

def product : C(Pairs, Circle) :=
  ⟨Sym2.mul, pair_q.continuous_iff.mpr cmul.continuous⟩

lemma product_pair (z w : Circle) : product s(z, w) = z * w := by rfl

def trace : C(Pairs, ℂ) :=
  ⟨fun a ↦ Sym2.add (Sym2.map ((↑) : Circle → ℂ) a),
    pair_q.continuous_iff.mpr csum.continuous⟩

lemma trace_pair (z w : Circle) : trace s(z, w) = (z : ℂ) + (w : ℂ) := by rfl

private lemma pair_ext {a b : Pairs} (hp : product a = product b) (hs : trace a = trace b) :
    a = b := by
  induction a using Sym2.inductionOn with
  | _ x y =>
    induction b using Sym2.inductionOn with
    | _ u v =>
      rw [product_pair, product_pair] at hp; rw [trace_pair, trace_pair] at hs
      have h : (x : ℂ) * (y : ℂ) = (u : ℂ) * (v : ℂ) := congrArg Subtype.val hp
      have hz : ((x : ℂ) - u) * (x - v) = 0 := by linear_combination (x : ℂ) * hs - h
      rcases mul_eq_zero.mp hz with l | r
      · have xx : x = u := Subtype.ext (sub_eq_zero.mp l); subst u
        exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, Subtype.ext (add_left_cancel hs)⟩)
      · have xx : x = v := Subtype.ext (sub_eq_zero.mp r); subst v
        rw [add_comm (u : ℂ)] at hs
        exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, Subtype.ext (add_left_cancel hs)⟩)

private instance pairHausdorff : T2Space Pairs :=
  T2Space.of_injective_continuous (f := fun a : Pairs ↦ (product a, trace a))
    (fun _ _ h ↦ pair_ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (product.continuous.prodMk trace.continuous)

def reflect (t : J) : J :=
  ⟨-t.val, by constructor <;> linarith [t.2.1, t.2.2]⟩

local notation "rimTop" => (⟨1,by norm_num,by norm_num⟩ : J)
local notation "middle" => (⟨0,by norm_num,by norm_num⟩ : J)
def upper (t : J) : Circle :=
  ⟨⟨t.val, Real.sqrt (1 - t.val ^ 2)⟩,
    by
    apply mem_sphere_zero_iff_norm.mpr
    have h :=
      Real.sq_sqrt
        (show 0 ≤ 1 - t.val ^ 2 by
          nlinarith [t.2.1, t.2.2,
            mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr t.2.1)])
    have eq := Complex.sq_norm (⟨t.val, Real.sqrt (1 - t.val ^ 2)⟩ : ℂ)
    rw [Complex.normSq_apply] at eq; dsimp at eq
    nlinarith [norm_nonneg (⟨t.val, Real.sqrt (1 - t.val ^ 2)⟩ : ℂ)]⟩

private lemma upper_cont : Continuous upper := by
  apply Continuous.subtype_mk
  exact
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_subtype_val.prodMk
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtype_val.pow 2))))

private lemma upper_trace (t : J) :
    (upper t : ℂ) + ((upper t)⁻¹ : Circle) = 2 * (t.val : ℂ) := by
  rw [Circle.coe_inv_eq_conj]; simpa [upper] using Complex.add_conj ((upper t : Circle) : ℂ)

def packet (c : Circle) (t : J) : Pairs :=
  s(c * upper t, c * (upper t)⁻¹)

lemma packet_product (c : Circle) (t : J) : product (packet c t) = c ^ 2 := by
  rw [packet, product_pair, sq]; simp [mul_mul_mul_comm]

private lemma packet_trace (c : Circle) (t : J) :
    trace (packet c t) = 2 * (t.val : ℂ) * c := by
  rw [packet, trace_pair, Circle.coe_mul, Circle.coe_mul, ← mul_add, upper_trace, mul_comm]

private lemma packet_cont : Continuous (fun z : Circle × J ↦ packet z.1 z.2) :=
  pair_q.continuous.comp
    ((continuous_fst.mul (upper_cont.comp continuous_snd)).prodMk
      (continuous_fst.mul (upper_cont.comp continuous_snd).inv))

private lemma packet_flip (c : Circle) (t : J) : packet (-c) (reflect t) = packet c t := by
  apply pair_ext
  · rw [packet_product, packet_product]; apply Subtype.ext
    change (-(c : ℂ)) ^ 2 = (c : ℂ) ^ 2; ring
  · rw [packet_trace, packet_trace]; change 2 * ((-t.val : ℝ) : ℂ) * (-(c : ℂ)) = _
    push_cast; ring

private lemma square_eq {c d : Circle} (h : c ^ 2 = d ^ 2) : c = d ∨ c = -d := by
  have eq : (c : ℂ) ^ 2 = (d : ℂ) ^ 2 := congrArg Subtype.val h
  exact
    (sq_eq_sq_iff_eq_or_eq_neg.mp eq).imp (fun e ↦ Subtype.ext e) (fun e ↦ Subtype.ext e)

private lemma packet_eq {c d : Circle} {t u : J} (h : packet c t = packet d u) :
    c = d ∧ t = u ∨ c = -d ∧ t = reflect u := by
  have hp := congrArg product h; rw [packet_product, packet_product] at hp
  have hs := congrArg trace h; rw [packet_trace, packet_trace] at hs
  rcases square_eq hp with rfl | rfl
  · left; refine ⟨rfl, Subtype.ext ?_⟩; have eq := mul_right_cancel₀ c.coe_ne_zero hs
    exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) eq
  · right; refine ⟨rfl, Subtype.ext ?_⟩; rw [Circle.coe_neg] at hs
    have eq : ((t.val : ℂ) + (u.val : ℂ)) * (d : ℂ) = 0 := by linear_combination -hs / 2
    have e := (mul_eq_zero.mp eq).resolve_right d.coe_ne_zero; change t.val = -u.val
    exact_mod_cast eq_neg_of_add_eq_zero_left e

private lemma packet_onto : Surjective (fun z : Circle × J ↦ packet z.1 z.2) := by
  intro a
  induction a using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨c, hc⟩ := square_surj (x * y); let h := x / c
    have ht := Complex.abs_re_le_norm (h : ℂ); rw [Circle.norm_coe] at ht
    let t : J := ⟨(h : ℂ).re, abs_le.mp ht⟩; refine ⟨(c, t), pair_ext ?_ ?_⟩
    · exact (packet_product c t).trans (hc.trans (product_pair ..).symm)
    · rw [packet_trace, trace_pair]; have hx : h * c = x := div_mul_cancel ..
      have hy : h⁻¹ * c = y := by
        rw [← hx] at hc; apply mul_left_cancel (a := h * c)
        calc
          _ = c ^ 2 := by rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, sq]
          _ = _ := hc
      have hr : 2 * ((h : ℂ).re : ℂ) = (h : ℂ) + ((h⁻¹ : Circle) : ℂ) := by
        rw [Circle.coe_inv_eq_conj]; simpa using (Complex.add_conj (h : ℂ)).symm
      change (2 * ((h : ℂ).re : ℂ)) * (c : ℂ) = _
      rw [hr, add_mul, ← Circle.coe_mul, ← Circle.coe_mul, hx, hy]

abbrev Band :=
  Quot (fun x y : Circle × J ↦ y = (-x.1, reflect x.2))

def mark (c : Circle) (t : J) : Band :=
  Quot.mk _ (c, t)

lemma mark_flip (c : Circle) (t : J) : mark c t = mark (-c) (reflect t) :=
  Quot.sound rfl

private def bandMap : C(Band, Pairs) :=
  ⟨Quot.lift (fun z ↦ packet z.1 z.2)
      (by rintro ⟨c, t⟩ _ rfl; exact (packet_flip c t).symm),
    continuous_quot_lift _ packet_cont⟩

def bandHomeomorph : Band ≃ₜ Pairs :=
  let e :=
    Equiv.ofBijective bandMap
      ⟨by
        rintro ⟨⟨c, t⟩⟩ ⟨⟨d, u⟩⟩ h
        rcases packet_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (mark_flip d u).symm, fun x ↦ by
        obtain ⟨⟨c, t⟩, h⟩ := packet_onto x
        exact ⟨mark c t, h⟩⟩
  e.toHomeomorphOfContinuousClosed bandMap.continuous bandMap.continuous.isClosedMap

/-- **A square root of the product and a signed interval coordinate specify a circle pair.**

Write $J=[-1,1]$. The quotient of $S^1\times J$ by $(c,t)\sim(-c,-t)$ is homeomorphic to the
symmetric square of the unit circle, with its quotient topology on unordered pairs,
repetitions allowed. At the class of $(c,t)$ the homeomorphism gives the pair
$\{c(t+i\sqrt{1-t^2}),c(t-i\sqrt{1-t^2})\}$. The square root in the formula is the nonnegative
real one.

Source: Posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §4.K,
Exercise 4, p. 486. The explicit coordinates over multiplication are derived here. -/
lemma band_at (c : Circle) (t : J) : bandHomeomorph (mark c t) = packet c t := by rfl

/-! ## The cone on the twice-traversed interval -/

private lemma turn_inj {u v : ℝ} (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1)
    (e : turn u = turn v) : u = v :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) (by simpa using hu)
        (by simpa using hv)).mp
    (angle.injective (by simpa only [← turn_angle] using e))

private lemma turn_arg (z : Circle) : ∃ s : ℝ, s ∈ Ico 0 1 ∧ turn s = z := by
  let t := AddCircle.equivIco 1 0 (angle.symm z)
  refine ⟨t.val, by simpa using t.property, ?_⟩
  rw [turn_angle]
  rw [show (t.val : UnitAddCircle) = angle.symm z from AddCircle.coe_equivIco]
  exact angle.apply_symm_apply _

def pad (q : Circle) : Pairs :=
  s(1, q)

private lemma cpad : Continuous pad :=
  pair_q.continuous.comp (continuous_const.prodMk continuous_id)

private lemma pad_inj : Injective pad := fun x y h ↦ by
  simpa [pad, product_pair] using congrArg product h

-- The base of the cone traverses the two short edges of the sorted-angle triangle.
private def lo (s : ℝ) :=
  max (2 * s - 1) 0

private def hi (s : ℝ) :=
  min (2 * s) 1

private def L (s h : ℝ) :=
  (1 - h) * lo s + h / 2

private def R (s h : ℝ) :=
  (1 - h) * hi s + h / 2

private lemma edge_sum (s : ℝ) : lo s + hi s = 2 * s := by
  unfold lo hi; rcases le_total (2 * s) 1 with a | a
  · rw [max_eq_right (by linarith), min_eq_left a]; ring
  · rw [max_eq_left (by linarith), min_eq_right a]; ring

private lemma edge_side (s : ℝ) : lo s = 0 ∨ hi s = 1 := by
  rcases le_total (2 * s) 1 with a | a
  · exact Or.inl (max_eq_right (by linarith))
  · exact Or.inr (min_eq_right a)

private lemma edge_bounds (s : unitInterval) : 0 ≤ lo s ∧ lo s ≤ hi s ∧ hi s ≤ 1 := by
  exact
    ⟨le_max_right ..,
      max_le (le_min (by linarith) (by linarith [s.property.2]))
        (le_min (by linarith [s.property.1]) zero_le_one),
      min_le_right ..⟩

private lemma bounds (s h : unitInterval) :
    h.val / 2 ≤ L s h ∧ L s h ≤ R s h ∧ R s h ≤ 1 - h.val / 2 := by
  obtain ⟨a, b, c⟩ := edge_bounds s; dsimp [L, R]
  exact
    ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h.2.2) a], by
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2.2) (sub_nonneg.mpr b)], by
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2.2) (sub_nonneg.mpr c)]⟩

-- The smaller distance to those two edges reads half the height everywhere in the triangle.
private lemma read_height (s h : unitInterval) : min (L s h) (1 - R s h) = h.val / 2 := by
  have := bounds s h; rcases edge_side s with l | r
  · rw [show L s h = h.val / 2 by simp [L, l], min_eq_left (by linarith [this.2.2])]
  · rw [show 1 - R s h = h.val / 2 by dsimp [R]; rw [r]; ring, min_eq_right this.1]

private lemma read_sum (s h : unitInterval) :
    L s h + R s h = (1 - h.val) * (2 * s.val) + h.val := by
  dsimp [L, R]
  nlinarith [congrArg ((1 - h.val) * ·) (edge_sum s)]

private def fan (s h : unitInterval) : Pairs :=
  s(turn (L s h), turn (R s h))

private lemma cfan : Continuous (fun p : unitInterval × unitInterval ↦ fan p.1 p.2) := by
  apply
    pair_q.continuous.comp (f := fun p : unitInterval × unitInterval ↦
      (turn (L p.1 p.2), turn (R p.1 p.2)))
  apply Continuous.prodMk <;> apply continuous_turn.comp <;> simp only [L, R, lo, hi] <;>
    fun_prop

private lemma fan_zero (s : unitInterval) : fan s 0 = pad (turn (2 * s.val)) := by
  change s(turn (L s 0), turn (R s 0)) = _
  simp only [L, R, sub_zero, one_mul, zero_div, add_zero]; rcases edge_side s with l | r
  · rw [l, turn_zero, ← edge_sum s, l, zero_add]; rfl
  · rw [r, turn_one, ← edge_sum s, r, turn_add, turn_one, mul_one]; exact Sym2.eq_swap

private lemma fan_one (s : unitInterval) : fan s 1 = Sym2.diag (turn (1 / 2)) := by
  simp [fan, L, R, Sym2.diag]

private lemma no_pad {s h : unitInterval} (hh : 0 < h.val) (z : Circle) : fan s h ≠ pad z := by
  obtain ⟨a, b, c⟩ := bounds s h
  have non (v : ℝ) (hv : v ∈ Ioo 0 1) : turn v ≠ 1 := by
    intro e
    have eq :=
      turn_inj ⟨hv.1.le, hv.2⟩ (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)
        (e.trans turn_zero.symm)
    linarith [hv.1]
  intro e; rcases Sym2.eq_iff.mp e with e | e
  · exact non _ ⟨by linarith, by linarith⟩ e.1
  · exact non _ ⟨by linarith, by linarith⟩ e.2

private lemma fan_eq_inner {s h v k : unitInterval} (hh : 0 < h.val) (hk : 0 < k.val)
    (e : fan s h = fan v k) : h = k ∧ (h = 1 ∨ s = v) := by
  obtain ⟨a, b, c⟩ := bounds s h; obtain ⟨d, f, g⟩ := bounds v k
  have l : L s h ∈ Ico 0 1 := ⟨by linarith, by linarith⟩
  have r : R s h ∈ Ico 0 1 := ⟨by linarith, by linarith⟩
  have l' : L v k ∈ Ico 0 1 := ⟨by linarith, by linarith⟩
  have r' : R v k ∈ Ico 0 1 := ⟨by linarith, by linarith⟩
  have same : L s h = L v k ∧ R s h = R v k := by
    rcases Sym2.eq_iff.mp e with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨turn_inj l l' p, turn_inj r r' q⟩
    · have p' := turn_inj l r' p; have q' := turn_inj r l' q; constructor <;> linarith
  have ht : h = k := by
    apply Subtype.ext; have eq := read_height s h
    rw [same.1, same.2, read_height] at eq; linarith
  subst k; refine ⟨rfl, ?_⟩; by_cases h1 : h = 1
  · exact Or.inl h1
  · right; apply Subtype.ext
    have hn : (1 : ℝ) - h.val ≠ 0 := sub_ne_zero.mpr (fun eq ↦ h1 (Subtype.ext eq.symm))
    have eq := read_sum s h; rw [same.1, same.2, read_sum] at eq
    have eq' := mul_left_cancel₀ hn (add_right_cancel eq); linarith

private lemma cover_triangle {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    ∃ s h : unitInterval, L s h = l ∧ R s h = r := by
  let a := min l (1 - r); have ha : 0 ≤ a := le_min hl (sub_nonneg.mpr hr)
  have al : a ≤ l := min_le_left ..; have ar : a ≤ 1 - r := min_le_right ..
  have ha' : 2 * a ≤ 1 := by linarith
  let h : unitInterval := ⟨2 * a, by constructor <;> linarith⟩
  by_cases h1 : 2 * a = 1
  · have H : h = 1 := Subtype.ext h1; refine ⟨0, 1, ?_, ?_⟩ <;> dsimp [L, R] <;> linarith
  · let u := (l + r - 2 * a) / (2 * (1 - 2 * a))
    have den : 0 < 2 * (1 - 2 * a) := by linarith [lt_of_le_of_ne ha' h1]
    have u0 : 0 ≤ u := div_nonneg (by linarith) den.le
    have u1 : u ≤ 1 := (div_le_one den).mpr (by linarith)
    let s : unitInterval := ⟨u, u0, u1⟩
    have mul : 2 * s.val * (1 - 2 * a) = l + r - 2 * a := by
      dsimp [s, u]
      field_simp [ne_of_gt den, show 1 - 2 * a ≠ 0 by linarith]
    refine ⟨s, h, ?_⟩; rcases le_total l (1 - r) with ha | ha
    · have ea : a = l := min_eq_left ha
      have hs : 2 * s.val ≤ 1 := by
        by_contra! no
        nlinarith [mul_pos (sub_pos.mpr no) (show 0 < 1 - 2 * a by linarith)]
      simp only [L, R, lo, hi, max_eq_right (show 2 * s.val - 1 ≤ 0 by linarith),
        min_eq_left hs]
      change (1 - 2 * a) * 0 + 2 * a / 2 = l ∧ (1 - 2 * a) * (2 * s.val) + 2 * a / 2 = r
      constructor <;> nlinarith
    · have ea : a = 1 - r := min_eq_right ha
      have hs : 1 ≤ 2 * s.val := by
        by_contra! no
        nlinarith [mul_pos (sub_pos.mpr no) (show 0 < 1 - 2 * a by linarith)]
      simp only [L, R, lo, hi, max_eq_left (show 0 ≤ 2 * s.val - 1 by linarith),
        min_eq_right hs]
      change
        (1 - 2 * a) * (2 * s.val - 1) + 2 * a / 2 = l ∧ (1 - 2 * a) * 1 + 2 * a / 2 = r
      constructor <;> nlinarith

private lemma fan_onto : Surjective (fun z : unitInterval × unitInterval ↦ fan z.1 z.2) := by
  intro a
  induction a using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨l, hl, rfl⟩ := turn_arg x; obtain ⟨r, hr, rfl⟩ := turn_arg y
    rcases le_total l r with h | h
    · obtain ⟨s, t, a, b⟩ := cover_triangle hl.1 h hr.2.le
      exact ⟨(s, t), by simp [fan, a, b]⟩
    · obtain ⟨s, t, a, b⟩ := cover_triangle hr.1 h hl.2.le
      exact ⟨(s, t), by simp [fan, a, b, Sym2.eq_swap]⟩

section Cone
open CategoryTheory Limits MonoidalCategory
local notation "U" => TopCat.of unitInterval
local notation "Z" => TopCat.of Circle
local notation "S²c" => TopCat.of Pairs
def attaching : C(unitInterval, Circle) :=
  ⟨fun s ↦ turn (2 * s.val),
    continuous_turn.comp (continuous_const.mul continuous_subtype_val)⟩

abbrev arrow : Arrow TopCat.{0} :=
  Arrow.mk (TopCat.ofHom attaching)

private lemma attach_onto : Surjective attaching := by
  intro z
  obtain ⟨r, hr, h⟩ := turn_arg z
  refine ⟨⟨r / 2, by constructor <;> linarith [hr.1, hr.2]⟩, ?_⟩
  change turn (2 * (r / 2)) = _; rwa [show 2 * (r / 2) = r by ring]

private def cf : U ⊗ TopCat.I ⟶ S²c :=
  let F : C(unitInterval × unitInterval, Pairs) := ⟨fun z ↦ fan z.1 z.2, cfan⟩
  let h : C(unitInterval × TopCat.I.{0}, unitInterval × unitInterval) :=
    ⟨Prod.map id (TopCat.I.homeomorph.{0}),
      continuous_id.prodMap (TopCat.I.homeomorph.{0}).continuous⟩
  TopCat.ofHom (F.comp h)

private def apexMap : TopCat.of PUnit.{1} ⟶ S²c :=
  TopCat.const (Sym2.diag (turn (1 / 2)))

private lemma cf_apex : TopCat.ι₁ ≫ cf = TopCat.isTerminalPUnit.from U ≫ apexMap := by
  apply ConcreteCategory.hom_ext; intro s; change fan s ((TopCat.I.homeomorph.{0}) 1) = _
  rw [TopCat.I.homeomorph_one.{0}]; exact fan_one s

private def fromCone : TopCat.cone U ⟶ S²c :=
  pushout.desc cf apexMap cf_apex

private lemma fc_eval (z : ↑(U ⊗ TopCat.I)) :
    fromCone (TopCat.coneCylinder U z) = fan z.1 ((TopCat.I.homeomorph.{0}) z.2) :=
  ConcreteCategory.congr_hom (pushout.inl_desc cf apexMap cf_apex) z

private def padded : Z ⟶ S²c :=
  TopCat.ofHom ⟨pad, cpad⟩

private lemma cf_base : arrow.hom ≫ padded = TopCat.coneBase U ≫ fromCone := by
  apply ConcreteCategory.hom_ext; intro s
  change pad (turn (2 * s.val)) = fromCone (TopCat.coneCylinder U (s, 0))
  exact
    ((fc_eval (s, 0)).trans (by rw [TopCat.I.homeomorph_zero.{0}]; exact fan_zero s)).symm

private def desc : TopCat.mappingCone arrow ⟶ S²c :=
  pushout.desc padded fromCone cf_base

def cylinder (s h : unitInterval) : TopCat.mappingCone arrow :=
  TopCat.mappingConeCylinder arrow (s, (TopCat.I.homeomorph.{0}).symm h)

def inclusion (z : Circle) : TopCat.mappingCone arrow :=
  TopCat.mappingConeInclusion.app arrow z

private lemma cylinder_zero (s : unitInterval) : cylinder s 0 = inclusion (attaching s) := by
  have h : (TopCat.I.homeomorph.{0}).symm (0 : unitInterval) = (0 : TopCat.I.{0}) :=
    (TopCat.I.homeomorph.{0}).symm_apply_eq.mpr TopCat.I.homeomorph_zero.{0}.symm
  unfold cylinder; rw [h]
  exact ConcreteCategory.congr_hom (TopCat.ι₀_mappingConeCylinder arrow) s

private lemma cylinder_one (s : unitInterval) :
    cylinder s 1 = TopCat.mappingConePoint arrow PUnit.unit := by
  have h : (TopCat.I.homeomorph.{0}).symm (1 : unitInterval) = (1 : TopCat.I.{0}) :=
    (TopCat.I.homeomorph.{0}).symm_apply_eq.mpr TopCat.I.homeomorph_one.{0}.symm
  unfold cylinder; rw [h]
  exact ConcreteCategory.congr_hom (TopCat.ι₁_mappingConeCylinder arrow) s

private lemma cylinder_onto :
    Surjective (fun q : unitInterval × unitInterval ↦ cylinder q.1 q.2) := by
  intro x
  obtain ⟨z, rfl⟩ | ⟨y, rfl⟩ :=
    Types.eq_or_eq_of_isPushout
      ((IsPushout.of_hasPushout arrow.hom (TopCat.coneBase arrow.left)).map (forget TopCat))
      x
  · obtain ⟨s, rfl⟩ := attach_onto z; exact ⟨(s, 0), cylinder_zero s⟩
  · obtain ⟨q, rfl⟩ := (TopCat.coneCylinder_isQuotientMap U).surjective y
    refine ⟨(q.1, (TopCat.I.homeomorph.{0}) q.2), ?_⟩
    change
      TopCat.mappingConeCylinder arrow
          (_, (TopCat.I.homeomorph.{0}).symm ((TopCat.I.homeomorph.{0}) q.2)) =
        _
    rw [(TopCat.I.homeomorph.{0}).symm_apply_apply]; rfl

private lemma ccyl : Continuous (fun q : unitInterval × unitInterval ↦ cylinder q.1 q.2) :=
  (TopCat.mappingConeCylinder arrow).hom.continuous.comp
    (continuous_fst.prodMk ((TopCat.I.homeomorph.{0}).symm.continuous.comp continuous_snd))

private lemma desc_at (s h : unitInterval) : desc (cylinder s h) = fan s h := by
  let q : ↑(U ⊗ TopCat.I) := (s, (TopCat.I.homeomorph.{0}).symm h)
  exact
    (ConcreteCategory.congr_hom (pushout.inr_desc padded fromCone cf_base)
          (TopCat.coneCylinder U q)).trans
      ((fc_eval q).trans (congrArg (fan s) ((TopCat.I.homeomorph.{0}).apply_symm_apply h)))

private lemma desc_bij : Bijective desc := by
  constructor
  · intro a b e; obtain ⟨⟨s, h⟩, rfl⟩ := cylinder_onto a
    obtain ⟨⟨v, k⟩, rfl⟩ := cylinder_onto b
    change cylinder s h = cylinder v k
    change desc (cylinder s h) = desc (cylinder v k) at e; rw [desc_at, desc_at] at e
    by_cases hh : h = 0
    · subst h; by_cases hk : k = 0
      · subst k; rw [fan_zero, fan_zero] at e; rw [cylinder_zero, cylinder_zero]
        exact congrArg inclusion (pad_inj e)
      · exact
          False.elim
            (no_pad (lt_of_le_of_ne k.property.1 (fun h ↦ hk (Subtype.ext h.symm))) _
              (e.symm.trans (fan_zero s)))
    · by_cases hk : k = 0
      · subst k
        exact
          False.elim
            (no_pad (lt_of_le_of_ne h.property.1 (fun p ↦ hh (Subtype.ext p.symm))) _
              (e.trans (fan_zero v)))
      · obtain ⟨rfl, h1 | rfl⟩ :=
          fan_eq_inner (lt_of_le_of_ne h.property.1 (fun p ↦ hh (Subtype.ext p.symm)))
            (lt_of_le_of_ne k.property.1 (fun p ↦ hk (Subtype.ext p.symm))) e
        · subst h; rw [cylinder_one, cylinder_one]
        · rfl
  · intro a; obtain ⟨⟨s, h⟩, rfl⟩ := fan_onto a; exact ⟨cylinder s h, desc_at s h⟩

/-- **The circle symmetric square is the mapping cone of a path winding twice around the circle.**

The mapping cone of the map $[0,1]\to S^1$, $s\mapsto e^{4\pi i s}$, is homeomorphic to the
symmetric square of $S^1$. Here the source is an interval, not another circle. Its cone base
at height zero is attached by the displayed map and the whole top at height one is collapsed.
The target consists of unordered pairs with their multiplicities.

Source: The mapping-cone compatibility is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §4.K,
Exercise 4, p. 486, referring to Example 4K.5, p. 482. The parametrization is derived here. -/
def coneHomeomorph : TopCat.mappingCone arrow ≃ₜ Pairs :=
  let _ : CompactSpace (TopCat.mappingCone arrow) := cylinder_onto.compactSpace ccyl
  (Equiv.ofBijective desc desc_bij).toHomeomorphOfContinuousClosed desc.hom.continuous
    desc.hom.continuous.isClosedMap

lemma cone_base_at (z : Circle) : coneHomeomorph (inclusion z) = s(1, z) :=
  ConcreteCategory.congr_hom (pushout.inl_desc padded fromCone cf_base) z

lemma cone_point_at :
    coneHomeomorph (TopCat.mappingConePoint arrow PUnit.unit) = Sym2.diag (turn (1 / 2)) :=
  by change desc _ = _; rw [← cylinder_one 0, desc_at, fan_one]

/-- **Mapping-cone coordinates give the two angles of an unordered circle pair.**

In the mapping cone of $s\mapsto e^{4\pi is}$ from the interval to the circle, take cylinder
coordinates $s,h\in[0,1]$, with the top $h=1$ collapsed. The homeomorphism to the circle
symmetric square takes this point to $\{e^{2\pi i l},e^{2\pi i r}\}$, where
$l=(1-h)\max(2s-1,0)+h/2$ and $r=(1-h)\min(2s,1)+h/2$. The angles $l,r$ are in positive turns.

Source: The mapping-cone compatibility is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §4.K,
Exercise 4, p. 486, referring to Example 4K.5, p. 482. The parametrization is derived here. -/
lemma cone_at (s h : unitInterval) :
    coneHomeomorph (cylinder s h) =
      s(turn ((1 - h.val) * max (2 * s.val - 1) 0 + h.val / 2),
        turn ((1 - h.val) * min (2 * s.val) 1 + h.val / 2)) :=
  desc_at s h

end Cone


/-! ## Closed interval coordinates, collision boundary and core -/

lemma packet_coordinates (c : Circle) (t : J) :
    packet c t = s(c * upper t, c * (upper t)⁻¹) := by rfl

lemma packet_read (c : Circle) (t : J) : (trace (packet c t) / (2 * (c : ℂ))).re = t.val := by
  rw [packet_trace]; have eq : 2 * (t.val : ℂ) * c / (2 * (c : ℂ)) = t.val := by field_simp
  rw [eq, Complex.ofReal_re]

private def ordinate (c : Circle) (a : Pairs) : ℝ :=
  (trace a / (2 * (c : ℂ))).re

private lemma ord_cont : Continuous (fun z : Circle × Pairs ↦ ordinate z.1 z.2) :=
  Complex.continuous_re.comp
    ((trace.continuous.comp continuous_snd).div
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      (fun z ↦ mul_ne_zero (by norm_num) z.1.coe_ne_zero))

private lemma with_root (c : Circle) (a : Pairs) (eq : c ^ 2 = product a) :
    ∃ t : J, packet c t = a := by
  obtain ⟨⟨d, u⟩, rfl⟩ := packet_onto a; change c ^ 2 = product (packet d u) at eq
  rw [packet_product] at eq; rcases square_eq eq with rfl | rfl
  · exact ⟨u, rfl⟩
  · exact ⟨reflect u, packet_flip d u⟩

private lemma ord_mem (c : Circle) (a : Pairs) (eq : c ^ 2 = product a) :
    ordinate c a ∈ Icc (-1) 1 := by
  obtain ⟨t, rfl⟩ := with_root c a eq
  rw [ordinate, packet_read]; exact t.property

private def coord (c : Circle) (a : Pairs) (eq : c ^ 2 = product a) : J :=
  ⟨ordinate c a, ord_mem c a eq⟩

private lemma coord_packet (c : Circle) (t : J) :
    coord c (packet c t) (packet_product c t).symm = t :=
  Subtype.ext (packet_read c t)

private lemma packet_coord (c : Circle) (a : Pairs) (eq : c ^ 2 = product a) :
    packet c (coord c a eq) = a := by obtain ⟨t, rfl⟩ := with_root c a eq; rw [coord_packet]

def intervalFiber (c : Circle) : J ≃ₜ product ⁻¹' {c ^ 2} where
  toFun t := ⟨packet c t, packet_product ..⟩
  invFun a := coord c a.val a.property.symm
  left_inv := coord_packet c
  right_inv a := Subtype.ext (packet_coord c a.val a.property.symm)
  continuous_toFun :=
    (packet_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun :=
    (ord_cont.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

lemma fiber_at (c : Circle) (t : J) : (intervalFiber c t).val = packet c t := by rfl

lemma sheet_transition (c : Circle) (t : J) : packet (-c) (reflect t) = packet c t :=
  packet_flip c t

private def square : C(Circle, Circle) :=
  ⟨(· ^ 2), continuous_id.pow 2⟩

private theorem sq_cover : IsCoveringMap square :=
  (Circle.isQuotientCoveringMap_npow 2).isCoveringMap

private def chart {V : Set Circle} (s : C(V, Circle)) (h : ∀ v : V, (s v) ^ 2 = v.val) :
    product ⁻¹' V ≃ₜ V × J where
  toFun
    a :=
    let v : V := ⟨product a.val, a.property⟩
    (v, coord (s v) a.val (h v))
  invFun
    x := ⟨packet (s x.1) x.2, by rw [mem_preimage, packet_product, h]; exact x.1.property⟩
  left_inv a := Subtype.ext (packet_coord (s ⟨product a.val, a.property⟩) a.val (h _))
  right_inv := by
    rintro ⟨v, t⟩; apply Prod.ext (Subtype.ext ((packet_product ..).trans (h v)))
    apply Subtype.ext
    change ordinate (s ⟨product (packet (s v) t), _⟩) (packet (s v) t) = t.val
    rw [show (⟨product (packet (s v) t), _⟩ : V) = v from
        Subtype.ext ((packet_product ..).trans (h v))]
    exact packet_read ..
  continuous_toFun := by
    have cv : Continuous (fun a : product ⁻¹' V ↦ (⟨product a.val, a.property⟩ : V)) :=
      (product.continuous.comp continuous_subtype_val).subtype_mk _
    exact
      cv.prodMk
        ((ord_cont.comp ((s.continuous.comp cv).prodMk continuous_subtype_val)).subtype_mk
          _)
  continuous_invFun :=
    (packet_cont.comp ((s.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk
      _

/-- **Multiplication on unordered circle pairs is locally a closed interval bundle.**

Take unordered pairs of points of $S^1$, with the quotient topology and with repeated points
included. Each $q\in S^1$ has an open neighborhood $V$ carrying a continuous square root
$c(v)$ of $v$. The pairs with product in $V$ are homeomorphic over $V$ to $V\times[-1,1]$. In
these coordinates $(v,t)$ represents $\{c(v)(t+i\sqrt{1-t^2}),c(v)(t-i\sqrt{1-t^2})\}$.

Source: Derived here for the Möbius-band identification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §4.K, Exercise 4, p. 486. -/
theorem local_intervals (q : Circle) :
    ∃ (V : Set Circle) (_ : IsOpen V) (_ : q ∈ V) (s : C(V, Circle)) (e :
      product ⁻¹' V ≃ₜ V × J),
      (∀ v : V, (s v) ^ 2 = v.val) ∧
        (∀ a, (e a).1.val = product a.val) ∧
          ∀ (v : V) t, (e.symm (v, t)).val = packet (s v) t := by
  obtain ⟨c, hc⟩ := square_surj q; let e := sq_cover.isLocalHomeomorph.localInverseAt c
  let V := e.source
  let s : C(V, Circle) :=
    ⟨fun v ↦ e v.val, continuousOn_iff_continuous_domRestrict.mp e.continuousOn⟩
  have h (v : V) : (s v) ^ 2 = v.val :=
    sq_cover.isLocalHomeomorph.apply_localInverseAt_of_mem v.property
  refine
    ⟨V, e.open_source, hc ▸ sq_cover.isLocalHomeomorph.apply_self_mem_localInverseAt_source,
      s, chart s h, h, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma packet_top (c : Circle) : packet c rimTop = Sym2.diag c := by
  have e : upper rimTop = 1 := by apply Subtype.ext; apply Complex.ext <;> norm_num [upper]
  rw [packet, e, inv_one, mul_one]; rfl

lemma reflect_reflect (t : J) : reflect (reflect t) = t :=
  Subtype.ext (neg_neg _)

/-- **The collision pairs are exactly the endpoints of the interval fibres.**

For $c\in S^1$ and $-1\le t\le1$, consider the unordered pair
$\{c(t+i\sqrt{1-t^2}),c(t-i\sqrt{1-t^2})\}$ of product $c^2$. The two points coincide if and
only if $|t|=1$. In particular the endpoints, not the midpoint, are the collisions in this
interval coordinate.

Source: Derived here for the Möbius-band identification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §4.K, Exercise 4, p. 486. -/
lemma diagonal_iff (c : Circle) (t : J) : (packet c t).IsDiag ↔ |t.val| = 1 := by
  constructor
  · intro h; have e := Sym2.mk_isDiag_iff.mp h; change c * upper t = c * (upper t)⁻¹ at e
    have a := congrArg (fun z : Circle ↦ (z : ℂ).im) (mul_left_cancel e)
    rw [Circle.coe_inv_eq_conj, Complex.conj_im] at a
    change Real.sqrt (1 - t.val ^ 2) = -Real.sqrt (1 - t.val ^ 2) at a
    have sq :=
      Real.sq_sqrt
        (show 0 ≤ 1 - t.val ^ 2 by
          nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr t.2.1)])
    nlinarith [sq_abs t.val, abs_nonneg t.val]
  · intro h; rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with l | r
    · rw [show t = rimTop from Subtype.ext l, packet_top]; exact Sym2.diag_isDiag _
    · have eq : t = reflect rimTop := Subtype.ext r
      rw [eq, ← show -(-c) = c from neg_neg _, packet_flip, packet_top]
      exact Sym2.diag_isDiag _

lemma boundary_at (z : Circle) : product (Sym2.diag z) = z ^ 2 := by
  change z * z = z ^ 2
  rw [sq]

def boundary : Circle ≃ₜ { a : Pairs // a.IsDiag } :=
  let e := (Sym2.diagElemEquiv : { a : Pairs // a.IsDiag } ≃ Circle).symm
  have c : Continuous e :=
    (pair_q.continuous.comp (continuous_id.prodMk continuous_id)).subtype_mk _
  e.toHomeomorphOfContinuousClosed c c.isClosedMap

lemma boundary_point (z : Circle) : (boundary z).val = Sym2.diag z := by rfl

private def antipodes : C(Circle, Pairs) :=
  ⟨fun c ↦ packet c middle,
    packet_cont.comp (continuous_id.prodMk (continuous_const (y := middle)))⟩

private theorem sq_q : IsQuotientMap square :=
  (show IsOpenQuotientMap square from
      ⟨square_surj, square.continuous, sq_cover.isOpenMap⟩).isQuotientMap

private lemma antipodes_factors : FactorsThrough antipodes square := by
  intro a b h; change packet a middle = packet b middle; rcases square_eq h with rfl | rfl
  · rfl
  · have eq : reflect middle = middle := Subtype.ext (neg_zero)
    simpa only [eq] using packet_flip b middle

def core : C(Circle, Pairs) :=
  sq_q.lift antipodes antipodes_factors

lemma core_at (c : Circle) : core (c ^ 2) = packet c middle :=
  DFunLike.congr_fun (sq_q.lift_comp antipodes antipodes_factors) c

lemma product_core (q : Circle) : product (core q) = q := by
  obtain ⟨c, rfl⟩ := square_surj q; rw [core_at, packet_product]

private def shrink (v : unitInterval) (t : J) : J :=
  ⟨(1 - v.val) * t.val, by
    constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr v.2.2) (sub_nonneg.mpr t.2.1),
        mul_nonneg (sub_nonneg.mpr v.2.2) (sub_nonneg.mpr t.2.2), v.2.1]⟩

private def coverAll : C(unitInterval × (Circle × J), unitInterval × Pairs) :=
  ⟨fun z ↦ (z.1, packet z.2.1 z.2.2),
    continuous_fst.prodMk (packet_cont.comp continuous_snd)⟩

private theorem coverAll_q : IsQuotientMap coverAll :=
  coverAll.continuous.isClosedMap.isQuotientMap coverAll.continuous
    (fun ⟨u, x⟩ ↦ by obtain ⟨z, rfl⟩ := packet_onto x; exact ⟨(u, z), rfl⟩)

private def shrinking : C(unitInterval × (Circle × J), Pairs) :=
  ⟨fun z ↦ packet z.2.1 (shrink z.1 z.2.2),
    packet_cont.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk
          _))⟩

private lemma shrink_factors : FactorsThrough shrinking coverAll := by
  rintro ⟨u, c, t⟩ ⟨v, d, s⟩ e; change (u, packet c t) = (v, packet d s) at e
  obtain ⟨rfl, h⟩ := Prod.mk.inj e; rcases packet_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · change packet (-d) (shrink u (reflect s)) = packet d (shrink u s)
    rw [show shrink u (reflect s) = reflect (shrink u s) from Subtype.ext (mul_neg ..),
    packet_flip]

private def slide :=
  coverAll_q.lift shrinking shrink_factors

private lemma slide_at (v : unitInterval) (c : Circle) (t : J) :
    slide (v, packet c t) = packet c (shrink v t) :=
  DFunLike.congr_fun (coverAll_q.lift_comp shrinking shrink_factors) (v, c, t)

def deformation :
    (ContinuousMap.id Pairs).HomotopyWith (core.comp product)
      (fun f ↦ (∀ x, product (f x) = product x) ∧ ∀ q, f (core q) = core q) where
  toContinuousMap := slide
  map_zero_left := by
    intro x; obtain ⟨⟨c, t⟩, rfl⟩ := packet_onto x
    change slide (0, packet c t) = _
    rw [slide_at,
      show shrink 0 t = t from Subtype.ext (by change (1 - 0) * t.val = t.val; ring)]
    rfl
  map_one_left := by
    intro x; obtain ⟨⟨c, t⟩, rfl⟩ := packet_onto x
    change slide (1, packet c t) = core (product (packet c t))
    rw [slide_at, packet_product, core_at]; congr 1; apply Subtype.ext
    change (1 - 1) * t.val = 0; ring
  prop' := by
    intro u; constructor
    · intro x; obtain ⟨⟨c, t⟩, rfl⟩ := packet_onto x
      change product (slide (u, packet c t)) = product (packet c t)
      rw [slide_at, packet_product, packet_product]
    · intro q; obtain ⟨c, rfl⟩ := square_surj q; rw [core_at]
      change slide (u, packet c middle) = _; rw [slide_at]; congr 1; apply Subtype.ext
      change (1 - u.val) * 0 = 0; ring

/-! ## The rectangle with reversed ends -/

lemma turn_half : turn (1 / 2) = -1 := by
  apply Subtype.ext
  rw [Real.fourierChar_apply, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  exact Complex.exp_pi_mul_I

private lemma square_turn (v : ℝ) : turn (v / 2) ^ 2 = turn v := by
  rw [sq, ← turn_add, show v / 2 + v / 2 = v by ring]

private lemma turn_Icc {s t : unitInterval} (e : turn s = turn t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  by_cases hs : s = 1
  · subst s; by_cases ht : t = 1
    · exact Or.inl ht.symm
    · right; right
      refine ⟨rfl, Subtype.ext ?_⟩
      apply
        turn_inj ⟨t.2.1, lt_of_le_of_ne t.2.2 (fun w ↦ ht (Subtype.ext w))⟩
          (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)
      exact e.symm.trans (turn_one.trans turn_zero.symm)
  · by_cases ht : t = 1
    · subst t; right; left; refine ⟨Subtype.ext ?_, rfl⟩
      apply
        turn_inj ⟨s.2.1, lt_of_le_of_ne s.2.2 (fun w ↦ hs (Subtype.ext w))⟩
          (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)
      exact e.trans (turn_one.trans turn_zero.symm)
    · left; apply Subtype.ext
      exact
        turn_inj ⟨s.2.1, lt_of_le_of_ne s.2.2 (fun w ↦ hs (Subtype.ext w))⟩
          ⟨t.2.1, lt_of_le_of_ne t.2.2 (fun w ↦ ht (Subtype.ext w))⟩ e

private lemma fixed_root {c : Circle} {s t : J} (h : packet c s = packet c t) : s = t :=
  Subtype.ext
    ((packet_read c s).symm.trans ((congrArg (ordinate c) h).trans (packet_read c t)))

abbrev Strip :=
  Quot (fun x y : unitInterval × J ↦ ∃ t : J, x = (0, t) ∧ y = (1, reflect t))

def stripPoint (u : unitInterval) (t : J) : Strip :=
  Quot.mk _ (u, t)

lemma twist_join (t : J) : stripPoint 0 t = stripPoint 1 (reflect t) :=
  Quot.sound ⟨t, rfl, rfl⟩

private def rect (z : unitInterval × J) : Pairs :=
  packet (turn (z.1.val / 2)) z.2

private lemma rect_cont : Continuous rect :=
  packet_cont.comp
    ((continuous_turn.comp
          ((continuous_subtype_val.comp continuous_fst).div_const _)).prodMk
      continuous_snd)

private lemma at_zero (t : J) : rect (0, t) = packet 1 t := by
  change packet (turn (0 / 2)) t = _; rw [zero_div, turn_zero]

private lemma at_one (t : J) : rect (1, t) = packet 1 (reflect t) := by
  change packet (turn (1 / 2)) t = _
  rw [turn_half, ← packet_flip 1 (reflect t), reflect_reflect]

private def stripMap : C(Strip, Pairs) :=
  ⟨Quot.lift rect (by rintro x y ⟨t, rfl, rfl⟩; rw [at_zero, at_one, reflect_reflect]),
    continuous_quot_lift _ rect_cont⟩

private lemma strip_bij : Bijective stripMap := by
  constructor
  · rintro ⟨⟨s, t⟩⟩ ⟨⟨v, w⟩⟩ e; change rect (s, t) = rect (v, w) at e
    have hp := congrArg product e
    change product (packet _ t) = product (packet _ w) at hp
    rw [packet_product, packet_product, square_turn, square_turn] at hp
    rcases turn_Icc hp with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg (stripPoint s) (fixed_root e)
    · rw [at_zero, at_one] at e; have h := fixed_root e; subst t
      exact (twist_join _).trans (congrArg (stripPoint 1) (reflect_reflect w))
    · rw [at_one, at_zero] at e; have h := fixed_root e; subst w
      exact ((twist_join _).trans (congrArg (stripPoint 1) (reflect_reflect t))).symm
  · intro a; obtain ⟨v, hv, ev⟩ := turn_arg (product a)
    let s : unitInterval := ⟨v, hv.1, hv.2.le⟩
    obtain ⟨t, h⟩ := with_root (turn (v / 2)) a ((square_turn v).trans ev)
    exact ⟨stripPoint s t, h⟩

def stripHomeomorph : Strip ≃ₜ Pairs :=
  (Equiv.ofBijective stripMap strip_bij).toHomeomorphOfContinuousClosed stripMap.continuous
    stripMap.continuous.isClosedMap

lemma strip_at (s : unitInterval) (t : J) :
    stripHomeomorph (stripPoint s t) = packet (turn (s.val / 2)) t := by rfl

/-- **The symmetric square of the circle is a Möbius band over multiplication.**

Identify $(0,t)$ with $(1,-t)$ in $[0,1]\times[-1,1]$. Under the homeomorphism from this
Möbius band to the unordered pairs of unit complex numbers, the product of the two points at
strip coordinates $(u,t)$ is $e^{2\pi i u}$. Pairs with repeated points are included. The
strip coordinate $u$ is measured in positive turns.

Source: Posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §4.K,
Exercise 4, p. 486. The explicit coordinates over multiplication are derived here. -/
lemma strip_projection (s : unitInterval) (t : J) :
    product (stripHomeomorph (stripPoint s t)) = turn s := by
  rw [strip_at, packet_product, square_turn]

lemma upper_value (t : J) : (upper t : ℂ) = ⟨t.val, Real.sqrt (1 - t.val ^ 2)⟩ := by rfl

/-- **The core section of the Möbius band consists of antipodal pairs.**

For multiplication on the symmetric square of $S^1$, let the core section select the midpoint
of each closed interval fibre. For each unit complex number $z$, the value of that section at
$-z^2$ is the unordered antipodal pair $\{z,-z\}$. The sign in the base value is part of the
formula.

Source: Derived here for the Möbius-band identification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §4.K, Exercise 4, p. 486. -/
lemma antipodal_core (z : Circle) : core (-(z ^ 2)) = s(z, -z) := by
  obtain ⟨c, hc⟩ := square_surj (-(z ^ 2)); rw [← hc, core_at]; apply pair_ext
  · rw [packet_product, hc, product_pair, sq, mul_neg]
  · rw [packet_trace, trace_pair, Circle.coe_neg]
    change 2 * ((0 : ℝ) : ℂ) * (c : ℂ) = (z : ℂ) + -(z : ℂ); simp

lemma padded_core_iff (q : Circle) : pad q = core q ↔ q = -1 := by
  constructor
  · intro eq; obtain ⟨c, h⟩ := square_surj q; have t := congrArg trace eq
    rw [← h, core_at, packet_trace] at t
    change (1 : ℂ) + (↑(c ^ 2) : ℂ) = 2 * ((0 : ℝ) : ℂ) * (c : ℂ) at t; rw [h] at t
    apply Subtype.ext; change (q : ℂ) = -(1 : ℂ); push_cast at t; linear_combination t
  · rintro rfl; simpa [pad] using (antipodal_core (1 : Circle)).symm

lemma cone_glue (s : unitInterval) : cylinder s 0 = inclusion (turn (2 * s.val)) :=
  cylinder_zero s

lemma deformation_at (v : unitInterval) (c : Circle) (t u : J)
    (hu : u.val = (1 - v.val) * t.val) : deformation (v, packet c t) = packet c u :=
  (slide_at v c t).trans (congrArg (packet c) (Subtype.ext hu.symm))

private abbrev halfEdge := CyclicWedgeCover.edge () 2 0

private def halfLap (c : Circle) : C(unitInterval, Circle) :=
  ⟨fun t ↦ c * angle (halfEdge t).val.1, continuous_const.mul (angle.continuous.comp
    (continuous_fst.comp (continuous_subtype_val.comp halfEdge.continuous)))⟩

private def lap (c : Circle) : C(unitInterval, Circle) :=
  ⟨fun t ↦ c ^ 2 * turn t.val,
    continuous_const.mul (continuous_turn.comp continuous_subtype_val)⟩

private lemma half_proj (c : Circle) (t : unitInterval) : (halfLap c t) ^ 2 = lap c t := by
  have h : 2 • (halfEdge t).val.1 = (t.val : UnitAddCircle) :=
    congrArg (fun w : CyclicWedgeCover.base () ↦ w.val.1)
      (CyclicWedgeCover.projection_edge () 2 0 t)
  change (c * angle (halfEdge t).val.1) ^ 2 = c ^ 2 * turn t.val
  rw [turn_angle]
  rw [mul_pow]; congr 1
  simp only [angle, AddCircle.homeomorphCircle_apply, ← AddCircle.toCircle_nsmul, h]

private lemma half_starts (c : Circle) : halfLap c 0 = c := by
  change c * angle (halfEdge 0).val.1 = c
  rw [halfEdge.source]; change c * angle (ZMod.toAddCircle (0 : ZMod 2)) = c
  simp [angle, AddCircle.homeomorphCircle_apply]

private lemma half_ends (c : Circle) : halfLap c 1 = -c := by
  change c * angle (halfEdge 1).val.1 = -c
  rw [halfEdge.target]; change c * angle (ZMod.toAddCircle (0 + 1 : ZMod 2)) = -c
  have h : ZMod.toAddCircle (1 : ZMod 2) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    simpa using (ZMod.toAddCircle_intCast (N := 2) (1 : ℤ))
  rw [zero_add, h, ← turn_angle, turn_half, mul_neg, mul_one]

def boundaryLap (c : Circle) : Path (Sym2.diag c) (Sym2.diag (-c)) :=
  ⟨⟨fun t ↦ Sym2.diag (halfLap c t),
      pair_q.continuous.comp ((halfLap c).continuous.prodMk (halfLap c).continuous)⟩,
    congrArg Sym2.diag (half_starts c), congrArg Sym2.diag (half_ends c)⟩

lemma lap_projects (c : Circle) (t : unitInterval) :
    product (boundaryLap c t) = c ^ 2 * turn t.val :=
  (boundary_at _).trans (half_proj c t)

/-- **One positive product turn carries a repeated point to its antipodal repeated point.**

Let $c$ be a unit complex number. Suppose a continuous path of unordered circle pairs starts
at $\{c,c\}$, remains on the collision diagonal at all times, and has product $c^2 e^{2\pi i
t}$ at each $t\in[0,1]$. Its final pair is $\{-c,-c\}$. The assertion concerns paths on the
diagonal, not arbitrary paths in the band with that same product.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §2.2, Example 2.47, p. 151, for the twice-wrapping boundary. The
symmetric-square readout is derived for the identification posed as an exercise in §4.K,
Exercise 4, p. 486. -/
theorem boundary_return (c : Circle) (L : C(unitInterval, Pairs)) (hd : ∀ t, (L t).IsDiag)
    (h₀ : L 0 = Sym2.diag c) (hp : ∀ t, product (L t) = c ^ 2 * turn t.val) :
    L 1 = Sym2.diag (-c) := by
  let e : C(unitInterval, Circle) :=
    ⟨fun t ↦ boundary.symm ⟨L t, hd t⟩,
      boundary.symm.continuous.comp (L.continuous.subtype_mk hd)⟩
  have he (t : unitInterval) : Sym2.diag (e t) = L t :=
    (boundary_point (e t)).symm.trans (congrArg Subtype.val (boundary.apply_symm_apply _))
  have lift : square ∘ e = lap c :=
    funext fun t ↦ (boundary_at _).symm.trans ((congrArg product (he t)).trans (hp t))
  have eq :=
    sq_cover.eq_of_comp_eq e.continuous (halfLap c).continuous
      (lift.trans (funext (half_proj c)).symm) 0
      ((Sym2.diag_injective ((he 0).trans h₀)).trans (half_starts c).symm)
  exact (he 1).symm.trans (congrArg Sym2.diag ((congrFun eq 1).trans (half_ends c)))

theorem no_endpoint_selection :
    ¬∃ s : C(Circle, Pairs), (∀ q, product (s q) = q) ∧ ∀ q, (s q).IsDiag := by
  rintro ⟨s, hp, hd⟩; let v := (s 1).diagElem (hd 1)
  have sv : Sym2.diag v = s 1 := Sym2.diag_diagElem _
  have hv : v ^ 2 = 1 := (boundary_at v).symm.trans ((congrArg product sv).trans (hp 1))
  let L := s.comp (lap v)
  have h0 : lap v 0 = 1 := by change v ^ 2 * turn 0 = 1; rw [hv, turn_zero, mul_one]
  have h1 : lap v 1 = 1 := by change v ^ 2 * turn 1 = 1; rw [hv, turn_one, mul_one]
  have e :=
    boundary_return v L (fun t ↦ hd _) ((congrArg s h0).trans sv.symm) (fun t ↦ hp _)
  have bad := Sym2.diag_injective (sv.trans ((congrArg s h1).symm.trans e))
  have h : (v : ℂ) = -(v : ℂ) := congrArg Subtype.val bad
  exact v.coe_ne_zero (by linear_combination h / 2)

/-! ## Consequences for the bundle and the two-point multiset -/

/-- **There is no global interval product chart over circle multiplication.**

There is no homeomorphism from the symmetric square of $S^1$ onto $S^1\times[-1,1]$ whose
first coordinate sends each unordered pair $\{z,w\}$ to $zw$. This rules out a product
trivialization over the given projection, without prescribing either the endpoint order or a
parametrization on an individual interval fibre.

Source: Derived here for the Möbius-band identification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §4.K, Exercise 4, p. 486. -/
lemma no_product_over : ¬∃ H : Pairs ≃ₜ Circle × J, ∀ a, (H a).1 = product a := by
  rintro ⟨H, pr⟩
  let f : C(Circle, ℝ) :=
    ⟨fun z ↦ (H (Sym2.diag z)).2.val,
      continuous_subtype_val.comp
        (continuous_snd.comp
          (H.continuous.comp
            (pair_q.continuous.comp (continuous_id.prodMk continuous_id))))⟩
  let g : Circle → ℝ := fun z ↦ f (-z)
  have cg : Continuous g := f.continuous.comp continuous_neg
  have ex : ∃ z, f z = g z := by
    rcases le_total (f 1) (f (-1)) with h | h
    · apply intermediate_value_univ₂ f.continuous cg (a := 1) (b := -1) h; simpa [g] using h
    · apply intermediate_value_univ₂ f.continuous cg (a := -1) (b := 1) _ h
      simpa [g] using h
  obtain ⟨z, e⟩ := ex
  have eq : Sym2.diag z = Sym2.diag (-z) :=
    H.injective
      (Prod.ext
        (by
          rw [pr, pr, boundary_at, boundary_at]; apply Subtype.ext
          change (z : ℂ) ^ 2 = (-(z : ℂ)) ^ 2; ring)
        (Subtype.ext e))
  have ne := congrArg Subtype.val (Sym2.diag_injective eq)
  exact z.coe_ne_zero (by change (z : ℂ) = -(z : ℂ) at ne; linear_combination ne / 2)

def diagonalLoop : Path (Sym2.diag (1 : Circle)) (Sym2.diag (1 : Circle)) :=
  ⟨⟨fun t ↦ Sym2.diag (turn t.val),
      pair_q.continuous.comp
        ((continuous_turn.comp continuous_subtype_val).prodMk
          (continuous_turn.comp continuous_subtype_val))⟩,
    congrArg Sym2.diag turn_zero, congrArg Sym2.diag turn_one⟩

lemma diagonal_product_at (t : unitInterval) :
    product (diagonalLoop t) = turn (2 * t.val) := by
  change product (Sym2.diag (turn t.val)) = _; rw [boundary_at, sq, ← turn_add]; congr 1
  ring

/-- **The collision diagonal winds twice positively under multiplication.**

Traverse the diagonal in the symmetric square of the unit circle by $t\mapsto\{e^{2\pi
it},e^{2\pi it}\}$, for $0\le t\le1$. The product of this loop, read in the angular circle
$\mathbb R/\mathbb Z$, has integer winding $+2$. The basepoint of the pair loop is $\{1,1\}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §2.2, Example 2.47, p. 151, for the twice-wrapping boundary. The
symmetric-square readout is derived for the identification posed as an exercise in §4.K,
Exercise 4, p. 486. -/
theorem boundary_winding :
    AddCircle.windingNumber
        (.of
          (.mk
            (diagonalLoop.map
              ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.comp
                product.continuous)))) =
      2 := by
  let γ := diagonalLoop.map (angle.symm.continuous.comp product.continuous)
  let L : C(unitInterval, ℝ) :=
    ⟨fun t ↦ 2 * t.val, continuous_const.mul continuous_subtype_val⟩
  have h : ((↑) : ℝ → UnitAddCircle) ∘ L = γ := by
    funext t
    change ((2 * t.val : ℝ) : UnitAddCircle) = angle.symm (product (diagonalLoop t))
    rw [diagonal_product_at,turn_angle]; exact (angle.symm_apply_apply _).symm
  apply Int.cast_injective (α := ℝ)
  change (AddCircle.windingNumber (.of (.mk γ)) : ℝ) = (2 : ℤ)
  rw [AddCircle.windingNumber_eq_div _ L h]; change (2 * (1 : ℝ) - 2 * 0) / 1 = (2 : ℤ)
  norm_num

private def tuple (v : Fin 2 → Circle) : Sym Circle 2 :=
  Sym.ofVector (List.Vector.ofFn v)

private lemma tuple_eq (v : Fin 2 → Circle) :
    (Sym2.equivSym Circle) s(v 0, v 1) = tuple v := by
  apply Sym.ext
  change (↑[v 0, v 1] : Multiset Circle) = ↑(List.Vector.toList (List.Vector.ofFn v))
  rw [List.Vector.toList_ofFn]; simp [List.ofFn_succ]

def multisetHomeomorph :
    letI :=
      TopologicalSpace.coinduced
        (fun v : Fin 2 → Circle ↦ Sym.ofVector (List.Vector.ofFn v)) inferInstance
    Pairs ≃ₜ Sym Circle 2 := by
  let _ := TopologicalSpace.coinduced tuple inferInstance
  let e := Sym2.equivSym Circle; let h := (Homeomorph.finTwoArrow (X := Circle))
  have raw : IsQuotientMap (fun v : Fin 2 → Circle ↦ s(v 0, v 1)) :=
    pair_q.comp h.isQuotientMap
  have eq : e ∘ (fun v : Fin 2 → Circle ↦ s(v 0, v 1)) = tuple := funext tuple_eq
  have qt : IsQuotientMap tuple := ⟨⟨rfl⟩, eq ▸ e.surjective.comp raw.surjective⟩
  have ce : Continuous e := raw.continuous_iff.mpr (eq ▸ qt.continuous)
  have ci : Continuous e.symm :=
    qt.continuous_iff.mpr
      (by rw [← eq, ← comp_assoc, e.symm_comp_self, id_comp]; exact raw.continuous)
  exact { toEquiv := e, continuous_toFun := ce, continuous_invFun := ci }

lemma multiset_at (z w : Circle) :
    multisetHomeomorph s(z, w) = Sym.ofVector (List.Vector.ofFn ![z, w]) :=
  tuple_eq ![z, w]

end CircleSymmetricSquare
