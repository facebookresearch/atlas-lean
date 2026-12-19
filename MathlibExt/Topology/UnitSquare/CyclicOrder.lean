/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundaryFixingHomeomorphismsOrderableKourovka17Problem20
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moving a cyclically ordered quartet to four different sides of the unit square

Parametrize the square by a radius and a boundary arclength. A strictly increasing change
of arclength fixes the two identified endpoints of the perimeter and descends to the square,
leaving the radius unchanged. No extension theorem or boundary parametrization is assumed.
-/

@[expose] public section

open Set Function
open scoped unitInterval

namespace UnitSquare

open MathlibExt.GroupTheory.BoundaryFixingHomeomorphismsOrderableKourovka17Problem20Wanted
  (Square squareBoundary)

private abbrev J := Icc (0 : ℝ) 4

private instance : BoundedOrder J where
  bot := ⟨0, by norm_num⟩
  top := ⟨4, by norm_num⟩
  bot_le x := x.2.1
  le_top x := x.2.2

/-- The counterclockwise unit-speed boundary walk starts at the upper left corner. At arclength
`t` its coordinates on successive unit intervals of `[0,4]` are `(0,1-t)`, `(t-1,0)`, `(1, t-2)`,
and `(4-t,1)`. Outside `[0,4]` it stays at the starting corner.
Sources: elementary arclength parametrization of the four sides of a square, derived here. -/
noncomputable def perimeter (t : ℝ) : I × I :=
  (projIcc 0 1 zero_le_one (min (t - 1) (4 - t)), projIcc 0 1 zero_le_one (max (1 - t) (t - 2)))

/-- Four points occur in positive cyclic order on the boundary of the unit square if their
arclengths in `[0,4)` are strictly increasing after a cyclic rotation of the list. The order
is strict, so the four points are distinct. It does not require them to be on different sides.
Sources: V. Gorbounov and A. Kazakov, *Electrical networks and data analysis in phylogenetics*,
§2.1 and Theorem 3.9 (cyclic order); the choice of arclength origin is made here. -/
def BoundaryCyclic (a b c d : I × I) : Prop :=
  ∃ s t u v : ℝ, 0 ≤ s ∧ s < t ∧ t < u ∧ u < v ∧ v < 4 ∧
    let p := (perimeter s, perimeter t, perimeter u, perimeter v)
    (a, b, c, d) = p ∨ (b, c, d, a) = p ∨ (c, d, a, b) = p ∨ (d, a, b, c) = p

private lemma left_side {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    ((perimeter t).1 : ℝ) = 0 ∧ ((perimeter t).2 : ℝ) = 1 - t := by
  simp only [perimeter, coe_projIcc, min_def, max_def]; split_ifs <;> constructor <;> linarith

private lemma bottom_side {t : ℝ} (h₀ : 1 ≤ t) (h₁ : t ≤ 2) :
    ((perimeter t).1 : ℝ) = t - 1 ∧ ((perimeter t).2 : ℝ) = 0 := by
  simp only [perimeter, coe_projIcc, min_def, max_def]; split_ifs <;> constructor <;> linarith

private lemma right_side {t : ℝ} (h₀ : 2 ≤ t) (h₁ : t ≤ 3) :
    ((perimeter t).1 : ℝ) = 1 ∧ ((perimeter t).2 : ℝ) = t - 2 := by
  simp only [perimeter, coe_projIcc, min_def, max_def]; split_ifs <;> constructor <;> linarith

private lemma top_side {t : ℝ} (h₀ : 3 ≤ t) (h₁ : t ≤ 4) :
    ((perimeter t).1 : ℝ) = 4 - t ∧ ((perimeter t).2 : ℝ) = 1 := by
  simp only [perimeter, coe_projIcc, min_def, max_def]; split_ifs <;> constructor <;> linarith

private lemma sectors (t : J) :
    (((perimeter t).1 : ℝ) = 0 ∧ ((perimeter t).2 : ℝ) = 1 - t) ∨
    (((perimeter t).1 : ℝ) = t - 1 ∧ ((perimeter t).2 : ℝ) = 0) ∨
    (((perimeter t).1 : ℝ) = 1 ∧ ((perimeter t).2 : ℝ) = t - 2) ∨
    (((perimeter t).1 : ℝ) = 4 - t ∧ ((perimeter t).2 : ℝ) = 1) := by
  rcases le_total (t : ℝ) 1 with h | h
  · exact Or.inl (left_side t.2.1 h)
  rcases le_total (t : ℝ) 2 with k | k
  · exact Or.inr (.inl (bottom_side h k))
  rcases le_total (t : ℝ) 3 with l | l
  · exact Or.inr (.inr (.inl (right_side k l)))
  exact Or.inr (.inr (.inr (top_side l t.2.2)))

private lemma endpoints : perimeter (0 : ℝ) = perimeter 4 := by
  apply Prod.ext <;> apply Subtype.ext <;> norm_num [perimeter, coe_projIcc]

private lemma perimeter_fiber {t u : J} (h : perimeter t = perimeter u) :
    t = u ∨ (t = ⊥ ∧ u = ⊤) ∨ (t = ⊤ ∧ u = ⊥) := by
  have ex := congrArg (fun p : Square => (p.1 : ℝ)) h
  have ey := congrArg (fun p : Square => (p.2 : ℝ)) h
  change ((perimeter t).1 : ℝ) = (perimeter u).1 at ex
  change ((perimeter t).2 : ℝ) = (perimeter u).2 at ey
  suffices (t : ℝ) = u ∨ ((t : ℝ) = 0 ∧ (u : ℝ) = 4) ∨ ((t : ℝ) = 4 ∧ (u : ℝ) = 0) by
    rcases this with h | ⟨h, k⟩ | ⟨h, k⟩
    · exact .inl (Subtype.ext h)
    · exact .inr (.inl ⟨Subtype.ext h, Subtype.ext k⟩)
    · exact .inr (.inr ⟨Subtype.ext h, Subtype.ext k⟩)
  rcases sectors t with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases sectors u with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> grind

private lemma perimeter_covers {p : Square} (hp : p ∈ squareBoundary) :
    ∃ t : J, perimeter t = p := by
  have hxy {t : ℝ} (hx : ((perimeter t).1 : ℝ) = p.1) (hy : ((perimeter t).2 : ℝ) = p.2) :
      perimeter t = p := Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  obtain ⟨hx, hx'⟩ := p.1.property
  obtain ⟨hy, hy'⟩ := p.2.property
  rcases hp with h | h | h | h
  · refine ⟨⟨1 - (p.2 : ℝ), by constructor <;> linarith⟩, ?_⟩
    obtain ⟨h₁, h₂⟩ := left_side (t := 1 - (p.2 : ℝ)) (by linarith) (by linarith)
    exact hxy (by simpa [h] using h₁) (by linarith)
  · refine ⟨⟨2 + (p.2 : ℝ), by constructor <;> linarith⟩, ?_⟩
    obtain ⟨h₁, h₂⟩ := right_side (t := 2 + (p.2 : ℝ)) (by linarith) (by linarith)
    exact hxy (by simpa [h] using h₁) (by linarith)
  · refine ⟨⟨1 + (p.1 : ℝ), by constructor <;> linarith⟩, ?_⟩
    obtain ⟨h₁, h₂⟩ := bottom_side (t := 1 + (p.1 : ℝ)) (by linarith) (by linarith)
    exact hxy (by linarith) (by simpa [h] using h₂)
  · refine ⟨⟨4 - (p.1 : ℝ), by constructor <;> linarith⟩, ?_⟩
    obtain ⟨h₁, h₂⟩ := top_side (t := 4 - (p.1 : ℝ)) (by linarith) (by linarith)
    exact hxy (by linarith) (by simpa [h] using h₂)

private noncomputable def radius (p : Square) : ℝ := max |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1|

private lemma abs_coord (x : I) : |2 * (x : ℝ) - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2]

private lemma radius_one_iff (p : Square) : radius p = 1 ↔ p ∈ squareBoundary := by
  have coord (x : I) : |2 * (x : ℝ) - 1| = 1 ↔ x = 0 ∨ x = 1 := by
    constructor
    · intro h; rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at h
      rcases h with k | k
      · right; apply Subtype.ext; change (x : ℝ) = 1; linarith
      · left; apply Subtype.ext; change (x : ℝ) = 0; linarith
    · rintro (rfl | rfl) <;> norm_num
  change max _ _ = 1 ↔ _
  have h₁ := abs_coord p.1
  have h₂ := abs_coord p.2
  change _ ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1
  grind

private noncomputable def blend (k x : I) : I :=
  ⟨(1 - (k : ℝ)) / 2 + k * x, by
    constructor <;> nlinarith [k.2.1, k.2.2, mul_nonneg k.2.1 x.2.1,
      mul_nonneg k.2.1 (sub_nonneg.mpr x.2.2)]⟩

private noncomputable def ray (k : I) (p : Square) : Square := (blend k p.1, blend k p.2)

private lemma ray_radius (k : I) (p : Square) : radius (ray k p) = k * radius p := by
  have hc (x : I) : 2 * (blend k x : ℝ) - 1 = k * (2 * (x : ℝ) - 1) := by dsimp [blend]; ring
  simp only [radius, ray, hc, abs_mul, abs_of_nonneg k.2.1, mul_max_of_nonneg _ _ k.2.1]

private lemma ray_one (p : Square) : ray 1 p = p := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [ray, blend]

private lemma ray_zero (p q : Square) : ray 0 p = ray 0 q := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [ray, blend]

private noncomputable def cone (x : I × J) := ray x.1 (perimeter x.2)

private lemma cone_radius (x : I × J) : radius (cone x) = x.1 := by
  rw [cone, ray_radius, (radius_one_iff _).2, mul_one]
  rcases sectors x.2 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (.inr (.inl (Subtype.ext h)))
  · exact Or.inr (.inl (Subtype.ext h))
  · exact Or.inr (.inr (.inr (Subtype.ext h)))

private lemma cone_onto : Surjective cone := by
  intro p
  let k : I := ⟨radius p, (abs_nonneg _).trans (le_max_left ..), max_le (abs_coord _) (abs_coord _)⟩
  have bound (i : I) (h : |2 * (i : ℝ) - 1| ≤ (k : ℝ)) := abs_le.mp h
  have bx := bound p.1 (le_max_left ..)
  have by' := bound p.2 (le_max_right ..)
  by_cases hk : (k : ℝ) = 0
  · refine ⟨(0, ⊥), ?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> simp [cone, ray, blend] <;> linarith
  have pos : 0 < (k : ℝ) := lt_of_le_of_ne k.2.1 (Ne.symm hk)
  let lift (i : I) (h : |2 * (i : ℝ) - 1| ≤ (k : ℝ)) : I :=
    ⟨((2 * (i : ℝ) - 1) / k + 1) / 2, by
      obtain ⟨h₁, h₂⟩ := bound i h
      have h₃ : -(1 : ℝ) ≤ (2 * (i : ℝ) - 1) / k := (le_div_iff₀ pos).2 (by linarith)
      have h₄ : (2 * (i : ℝ) - 1) / k ≤ 1 := (div_le_iff₀ pos).2 (by linarith)
      constructor <;> linarith⟩
  have restore (i : I) (hi) : blend k (lift i hi) = i := by
    apply Subtype.ext; dsimp [blend, lift]; field_simp; ring
  let q : Square := (lift p.1 (le_max_left ..), lift p.2 (le_max_right ..))
  have eq : ray k q = p := Prod.ext (restore p.1 (le_max_left ..)) (restore p.2 (le_max_right ..))
  have hrad := ray_radius k q
  rw [eq] at hrad
  change (k : ℝ) = k * radius q at hrad
  have hone : radius q = 1 := mul_left_cancel₀ hk (by simpa using hrad.symm)
  obtain ⟨t, ht⟩ := perimeter_covers ((radius_one_iff q).mp hone)
  exact ⟨(k, t), by simpa [cone, ht] using eq⟩

private def liftParam (e : J ≃o J) (x : I × J) := (x.1, e x.2)

private lemma respects_fiber (e : J ≃o J) {x y : I × J} (h : cone x = cone y) :
    cone (liftParam e x) = cone (liftParam e y) := by
  obtain ⟨k, t⟩ := x
  obtain ⟨m, u⟩ := y
  have hkm : k = m := Subtype.ext ((cone_radius (k, t)).symm.trans
    ((congrArg radius h).trans (cone_radius (m, u))))
  subst m
  change ray k (perimeter (e t)) = ray k (perimeter (e u))
  by_cases hk : k = 0
  · subst k; exact ray_zero ..
  have hn : (k : ℝ) ≠ 0 := fun z => hk (Subtype.ext z)
  have cancel (a b : I) (he : blend k a = blend k b) : a = b := by
    apply Subtype.ext
    have hh := congrArg Subtype.val he
    change (1 - (k : ℝ)) / 2 + k * a = (1 - (k : ℝ)) / 2 + k * b at hh
    exact mul_left_cancel₀ hn (add_left_cancel hh)
  have same : perimeter (t : ℝ) = perimeter (u : ℝ) :=
    Prod.ext (cancel _ _ (congrArg Prod.fst h)) (cancel _ _ (congrArg Prod.snd h))
  rcases perimeter_fiber same with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h]
  · rw [e.map_bot, e.map_top]; exact congrArg (ray k) endpoints
  · rw [e.map_top, e.map_bot]; exact congrArg (ray k) endpoints.symm

private lemma radial_extension (e : J ≃o J) : ∃ g : Square ≃ₜ Square,
    (∀ x : I × J, g (cone x) = cone (liftParam e x)) ∧ ∀ z, radius (g z) = radius z := by
  have hc : Continuous cone := by unfold cone ray blend perimeter; fun_prop
  have hq := Topology.IsQuotientMap.of_surjective_continuous cone_onto hc
  let f (g : J ≃o J) (z : Square) := cone (liftParam g (cone_onto z).choose)
  have eval (g : J ≃o J) (x : I × J) : f g (cone x) = cone (liftParam g x) :=
    respects_fiber g (cone_onto (cone x)).choose_spec
  have inv (g : J ≃o J) (z : Square) : f g.symm (f g z) = z := by
    obtain ⟨x, rfl⟩ := cone_onto z
    rw [eval g x, eval g.symm (liftParam g x)]
    simp [liftParam]
  let E : Square ≃ Square := ⟨f e, f e.symm, inv e, inv e.symm⟩
  have cont : Continuous (f e) := by
    apply hq.continuous_iff.mpr
    have he : Continuous (liftParam e) := continuous_fst.prodMk (e.continuous.comp continuous_snd)
    convert hc.comp he using 1
    exact funext (eval e)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := E) cont, eval e, ?_⟩
  intro z; obtain ⟨x, rfl⟩ := cone_onto z
  change radius (f e (cone x)) = _
  rw [eval, cone_radius, cone_radius]; rfl

-- A small strictly increasing background slope plus four nondecreasing ramps makes the
-- interpolation work even when the first marked point is the arclength origin.
private noncomputable def ramp (a b t : ℝ) := max 0 (min 1 ((t - a) / (b - a)))

private lemma ramp_low {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : ramp a b t = 0 := by
  have h : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (sub_nonneg.mpr hab.le)
  exact max_eq_left ((min_le_right ..).trans h)

private lemma ramp_high {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : ramp a b t = 1 := by
  have h : 1 ≤ (t - a) / (b - a) := (le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)
  simp [ramp, min_eq_left h]

private lemma ramp_mono {a b : ℝ} (hab : a < b) : Monotone (ramp a b) :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right
    (sub_le_sub_right h _) (sub_nonneg.mpr hab.le)))

private lemma spread {s t u v : ℝ} (hs : 0 ≤ s) (hst : s < t) (htu : t < u) (huv : u < v)
    (hv : v < 4) : ∃ e : J ≃o J, ∀ {x : J},
      ((x : ℝ) = s → (e x : ℝ) ∈ Icc 0 1) ∧ ((x : ℝ) = t → (e x : ℝ) ∈ Icc 1 2) ∧
      ((x : ℝ) = u → (e x : ℝ) ∈ Icc 2 3) ∧ ((x : ℝ) = v → (e x : ℝ) ∈ Icc 3 4) := by
  let F (x : ℝ) := x / 8 + ramp s t x + ramp t u x + ramp u v x + ramp v 4 x / 2
  have strict : StrictMono F := by
    intro x y h
    dsimp [F]
    linarith [ramp_mono hst h.le, ramp_mono htu h.le, ramp_mono huv h.le, ramp_mono hv h.le]
  have f0 : F 0 = 0 := by
    simp [F, ramp_low hst hs, ramp_low htu (by linarith : 0 ≤ t),
      ramp_low huv (by linarith : 0 ≤ u), ramp_low hv (by linarith : 0 ≤ v)]
  have f4 : F 4 = 4 := by
    norm_num [F, ramp_high hst (by linarith : t ≤ 4), ramp_high htu (by linarith : u ≤ 4),
      ramp_high huv hv.le, ramp_high hv le_rfl]
  let f (x : J) : J := ⟨F x, by
    constructor
    · rw [← f0]; exact strict.monotone x.2.1
    · rw [← f4]; exact strict.monotone x.2.2⟩
  have cf : Continuous F := by unfold F ramp; fun_prop
  have onto : Surjective f := by
    intro y
    have hm : (y : ℝ) ∈ Icc (F 0) (F 4) := by simp [f0, f4]
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4) cf.continuousOn hm
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let e := StrictMono.orderIsoOfSurjective f (fun _ _ h => strict h) onto
  refine ⟨e, fun {x} => ?_⟩
  change ((x : ℝ) = s → F x ∈ _) ∧ _
  have key (a b z : ℝ) (hab : a < b) :
      (z ≤ a → ramp a b z = 0) ∧ (b ≤ z → ramp a b z = 1) := ⟨ramp_low hab, ramp_high hab⟩
  change ((x : ℝ) = s → F x ∈ _) ∧ ((x : ℝ) = t → F x ∈ _) ∧
    ((x : ℝ) = u → F x ∈ _) ∧ ((x : ℝ) = v → F x ∈ _)
  rcases key s t x hst with ⟨l₁, h₁⟩
  rcases key t u x htu with ⟨l₂, h₂⟩
  rcases key u v x huv with ⟨l₃, h₃⟩
  rcases key v 4 x hv with ⟨l₄, -⟩
  dsimp only [F, mem_Icc]; grind

private abbrev Normalizes (a b c d : Square) := ∃ g : Square ≃ₜ Square,
  (∀ z, g z ∈ squareBoundary ↔ z ∈ squareBoundary) ∧
    (g a).1 = 0 ∧ (g b).2 = 0 ∧ (g c).1 = 1 ∧ (g d).2 = 1

private lemma normalize_sorted {s t u v : ℝ} (hs : 0 ≤ s) (hst : s < t) (htu : t < u)
    (huv : u < v) (hv : v < 4) : Normalizes (perimeter s) (perimeter t) (perimeter u)
      (perimeter v) := by
  obtain ⟨e, he⟩ := spread hs hst htu huv hv
  obtain ⟨g, hg, rad⟩ := radial_extension e
  have act (x : J) : g (perimeter x) = perimeter (e x) := by
    simpa [cone, liftParam, ray_one] using hg (1, x)
  let s' : J := ⟨s, hs, by linarith⟩
  let t' : J := ⟨t, by constructor <;> linarith⟩
  let u' : J := ⟨u, by constructor <;> linarith⟩
  let v' : J := ⟨v, by constructor <;> linarith⟩
  obtain ⟨s₀, s₁⟩ := (he (x := s')).1 rfl
  obtain ⟨t₀, t₁⟩ := (he (x := t')).2.1 rfl
  obtain ⟨u₀, u₁⟩ := (he (x := u')).2.2.1 rfl
  obtain ⟨v₀, v₁⟩ := (he (x := v')).2.2.2 rfl
  refine ⟨g, fun z => by rw [← radius_one_iff, ← radius_one_iff, rad], ?_⟩
  change (g (perimeter s')).1 = 0 ∧ (g (perimeter t')).2 = 0 ∧
    (g (perimeter u')).1 = 1 ∧ (g (perimeter v')).2 = 1
  rw [act, act, act, act]
  exact ⟨Subtype.ext (left_side s₀ s₁).1, Subtype.ext (bottom_side t₀ t₁).2,
    Subtype.ext (right_side u₀ u₁).1, Subtype.ext (top_side v₀ v₁).2⟩

private lemma rotate {a b c d : Square} (h : Normalizes a b c d) : Normalizes b c d a := by
  obtain ⟨g, hg, ha, hb, hc, hd⟩ := h
  let rot := (Homeomorph.prodComm I I).trans ((Homeomorph.refl I).prodCongr
    unitInterval.symmHomeomorph)
  have f (z : Square) : rot z = (z.2, unitInterval.symm z.1) := rfl
  refine ⟨g.trans rot, fun z => ?_, ?_⟩
  · change rot (g z) ∈ squareBoundary ↔ _
    rw [← hg z, f]; simp only [squareBoundary, mem_ofPred_eq, unitInterval.symm_eq_zero,
      unitInterval.symm_eq_one]; tauto
  · change (rot (g b)).1 = 0 ∧ (rot (g c)).2 = 0 ∧ (rot (g d)).1 = 1 ∧ (rot (g a)).2 = 1
    simp [f, ha, hb, hc, hd]

/-- Four points in positive cyclic order along the boundary of the closed unit square can be
sent to the left, bottom, right and top sides by a homeomorphism preserving the boundary in
both directions. The four original points can lie on any combination of sides.
Sources: elementary piecewise-linear boundary reparametrization and radial extension, derived here
for the cyclic-order hypothesis in Gorbounov and Kazakov, Theorem 3.9. -/
theorem BoundaryCyclic.exists_homeomorph_sides {a b c d : I × I} (h : BoundaryCyclic a b c d) :
    ∃ g : (I × I) ≃ₜ (I × I), (∀ z, g z ∈ squareBoundary ↔ z ∈ squareBoundary) ∧
      (g a).1 = 0 ∧ (g b).2 = 0 ∧ (g c).1 = 1 ∧ (g d).2 = 1 := by
  obtain ⟨s, t, u, v, hs, hst, htu, huv, hv, h⟩ := h
  have ok := normalize_sorted hs hst htu huv hv
  rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  · exact ok
  · exact rotate (rotate (rotate ok))
  · exact rotate (rotate ok)
  · exact rotate ok

end UnitSquare
