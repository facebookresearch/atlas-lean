/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.UniversalCover
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic

/-!
# The square with accumulating vertical rungs has no simply connected cover

Hatcher, *Algebraic Topology*, §1.3, Exercise 5, p. 79.
-/

public section

open Set Function Filter Topology ContinuousMap
open scoped unitInterval
noncomputable section

namespace IsLocalHomeomorph

/-- **Extending a sheet over the image of a compact set.** Let a local homeomorphism to a
Hausdorff base be injective on a compact subset of its source. The inverse on the image of
that subset extends to a continuous section on a neighborhood of the whole image. This
section is a homeomorphism onto an open subset upstairs. The whole preimage need not
be a product over that neighborhood.

Source: This criterion is derived here for the left edge in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 5, p. 79, which poses the neighborhood-lifting problem for the ladder. -/
theorem sheet_along_compact {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
    {p : E → X} (hp : IsLocalHomeomorph p) {K : Set E} (hK : IsCompact K) (hi : InjOn p K) :
    ∃ U : Set X, IsOpen U ∧ ∃ (hk : ∀ x ∈ K, p x ∈ U) (s : C(U, E)), IsOpenEmbedding s ∧
      (∀ u, p (s u) = u.val) ∧ ∀ x (hx : x ∈ K), s ⟨p x, hk x hx⟩ = x := by
  obtain ⟨V, hV, sub, hI⟩ := hi.exists_isOpen_superset hK (fun _ _ ↦ hp.continuous.continuousAt)
    (fun x _ ↦ by
      obtain ⟨u, hu, hx, h⟩ := hp.isLocallyInjective x; exact ⟨u, hu.mem_nhds hx, h⟩)
  let q : V → X := fun x ↦ p x.val
  have hq : IsOpenEmbedding q := (hp.comp hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    |>.isOpenEmbedding_of_injective (fun a b e ↦ Subtype.ext (hI a.property b.property e))
  let e := hq.toIsEmbedding.toHomeomorph
  let s : C(range q, E) := ⟨fun u ↦ (e.symm u).val, continuous_subtype_val.comp e.symm.continuous⟩
  have hk (x : E) (hx : x ∈ K) : p x ∈ range q := ⟨⟨x, sub hx⟩, rfl⟩
  refine ⟨_, hq.isOpen_range, hk, s, hV.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding,
    fun u ↦ congrArg Subtype.val (e.apply_symm_apply u), fun x hx ↦ ?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x, sub hx⟩)

end IsLocalHomeomorph

namespace RungLadder

/-- **Two rails with a prescribed set of rungs.** In the unit square keep both horizontal
edges and the full vertical interval at each abscissa in a chosen set. Give the result
the subspace topology. A limit abscissa need not itself carry a rung unless it was selected.

Source: This family is derived from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 5, p. 79, which specifies zero and the reciprocal abscissas. -/
abbrev Space (R : Set I) := {z : I × I // z.2 = 0 ∨ z.2 = 1 ∨ z.1 ∈ R}

-- Two continuous rails and the vertical segment at each rung.

@[expose] def rail (R : Set I) (top : Bool) : C(I, Space R) where
  toFun x := ⟨(x, if top then 1 else 0), by cases top <;> simp⟩
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _

@[expose] def rung {R : Set I} (x : I) (hx : x ∈ R) : C(I, Space R) where
  toFun y := ⟨(x, y), Or.inr (Or.inr hx)⟩
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- **A neighborhood of an entire rung lifts homeomorphically.** Given a covering of a
ladder and a point over the foot of a vertical rung, one open neighborhood of the whole
rung has a continuous section through that point. Its image is open upstairs. This asserts
one sheet over this neighborhood, not that a common such neighborhood works for all sheets.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 5, p. 79, poses this for the limiting left edge of
the reciprocal-rung square. The marked statement for arbitrary rung sets is derived here. -/
theorem rung_sheet {E : Type*} [TopologicalSpace E] {R : Set I} {p : E → Space R}
    (hp : IsCoveringMap p) (x : I) (hx : x ∈ R) (e : E) (he : p e = rung x hx 0) :
    ∃ U : Set (Space R), IsOpen U ∧ range (rung x hx) ⊆ U ∧
      ∃ s : C(U, E), IsOpenEmbedding s ∧ (∀ u, p (s u) = u.val) ∧ e ∈ range s := by
  obtain ⟨k, h, h₀⟩ := hp.exists_path_lifts (rung x hx) e he.symm
  have hi : Injective (p ∘ k) := by rw [h]; exact fun _ _ v ↦ congrArg (fun z ↦ z.val.2) v
  have inj : InjOn p (range k) := by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ eq; exact congrArg k (hi eq)
  obtain ⟨U, ho, mem, s, hs, sect, ext⟩ :=
    hp.isLocalHomeomorph.sheet_along_compact (isCompact_range k.continuous) inj
  exact ⟨U, ho, by rintro _ ⟨t, rfl⟩; exact congrFun h t ▸ mem _ (mem_range_self t),
    s, hs, sect, ⟨_, (ext _ (mem_range_self 0)).trans h₀⟩⟩

private def along (x y : I) : Path x y where
  toFun := Icc.convexComb x y
  continuous_toFun := Icc.continuous_convexComb x y
  source' := Icc.convexComb_zero ..
  target' := Icc.convexComb_one ..

variable {R : Set I} {a b : I}

private def down (hb : b ∈ R) : Path (rail R true b) (rail R false b) :=
  (along 1 0).map (rung b hb).continuous

private def up (ha : a ∈ R) : Path (rail R false a) (rail R true a) :=
  (along 0 1).map (rung a ha).continuous

-- Start at the left end of the upper rail; return along the lower rail.
def rectangle (ha : a ∈ R) (hb : b ∈ R) : Path (rail R true a) (rail R true a) :=
  ((along a b).map (rail R true).continuous).trans <|
    (down hb).trans <| ((along b a).map (rail R false).continuous).trans (up ha)

private abbrev T := AddCircle (1 : ℝ)

private def phase (a b x : I) : ℝ := max 0 (min 1 (((x : ℝ) - a) / (b - a : ℝ)))

private lemma phase_left (hab : a < b) {x : I} (hx : x ≤ a) : phase a b x = 0 :=
  max_eq_left ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_nonneg.mpr hab.le)))

private lemma phase_right (hab : a < b) {x : I} (hx : b ≤ x) : phase a b x = 1 := by
  have divis : 1 ≤ ((x : ℝ) - a) / (b - a : ℝ) :=
    (one_le_div (sub_pos.mpr (show (a : ℝ) < b from hab))).mpr
      (by linarith [show (b : ℝ) ≤ x from hx])
  simp [phase, min_eq_left divis]

private lemma phase_along (hab : a < b) (t : I) : phase a b (along a b t) = t := by
  have eq : (((along a b t : I) : ℝ) - a) / (b - a : ℝ) = t := by
    apply (div_eq_iff (sub_ne_zero.mpr (show (a : ℝ) < b from hab).ne')).mpr
    change (1 - (t : ℝ)) * a + t * b - a = _; ring
  simp [phase, eq, min_eq_right t.2.2, max_eq_right t.2.1]

/-- **The circle detector of a ladder gap.** Collapse the bottom rail and
all rungs to the circle basepoint, keeping one positive turn along an interval of the top
rail whose interior contains no rung. Its ends need not themselves carry rungs for this
map to exist. Outside that interval the top rail maps to the
basepoint too. This is a continuous map of the whole ladder, including accumulation rungs.

Source: This detector is derived here to solve A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 5, p. 79; the exercise does not prescribe a winding map. -/
def detector (hab : a < b) (gap : ∀ x ∈ R, x ≤ a ∨ b ≤ x) : C(Space R, AddCircle (1 : ℝ)) where
  toFun z := if (z.val.2 : ℝ) ≤ 1 / 2 then 0 else ((phase a b z.val.1 : ℝ) : T)
  continuous_toFun := by
    have hc : Continuous (fun z : Space R ↦ phase a b z.val.1) := by unfold phase; fun_prop
    apply Continuous.if_le continuous_const ((AddCircle.continuous_mk' 1).comp hc)
      (by fun_prop) continuous_const
    intro z h
    have mem : z.val.1 ∈ R := by
      rcases z.property with h₀ | h₁ | hR
      · rw [h₀] at h; norm_num at h
      · rw [h₁] at h; norm_num at h
      · exact hR
    change (0 : T) = (phase a b z.val.1 : T)
    rcases gap _ mem with hx | hx
    · rw [phase_left hab hx]; simp
    · rw [phase_right hab hx]; exact (AddCircle.coe_period (1 : ℝ)).symm

variable (ha : a ∈ R) (hb : b ∈ R) (hab : a < b) (gap : ∀ x ∈ R, x ≤ a ∨ b ≤ x)

theorem detector_apply (z : Space R) : detector hab gap z =
    if (z.val.2 : ℝ) ≤ 1 / 2 then 0
    else ((max 0 (min 1 (((z.val.1 : ℝ) - a) / (b - a : ℝ))) : ℝ) : AddCircle (1 : ℝ)) := by rfl

private lemma detect_top (t : I) : detector hab gap (rail R true (along a b t)) = (t.val : T) := by
  change (if (1 : ℝ) ≤ 1 / 2 then _ else ((phase a b (along a b t)) : T)) = _
  rw [ite_eq_right (by norm_num), phase_along hab]

private lemma detect_bottom (x : I) : detector hab gap (rail R false x) = 0 := by
  change (if (0 : ℝ) ≤ 1 / 2 then _ else _) = _; norm_num

private lemma detect_rung (x : I) (hx : x ∈ R) (t : I) : detector hab gap (rung x hx t) = 0 := by
  change (if (t : ℝ) ≤ 1 / 2 then _ else ((phase a b x) : T)) = _
  split_ifs with h
  · rfl
  · rcases gap x hx with hl | hr
    · rw [phase_left hab hl]; rfl
    · rw [phase_right hab hr]; exact AddCircle.coe_period 1

private def rise : Path (0 : ℝ) 1 := ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl, rfl⟩

private def realTurn : Path (0 : ℝ) 1 :=
  rise.trans <| (Path.refl 1).trans <| (Path.refl 1).trans (Path.refl 1)

private lemma trans_matches {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {x y z : A} {i j k : B} (q : A → C) (d : B → C) (u : Path x y) (v : Path y z)
    (u' : Path i j) (v' : Path j k) (hu : ∀ t, q (u t) = d (u' t))
    (hv : ∀ t, q (v t) = d (v' t)) (t : I) : q (u.trans v t) = d (u'.trans v' t) := by
  rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> first | apply hu | apply hv

/-- **The boundary of a gap has winding number one.** Start on the upper rail at the left
end of a gap, travel right, down, left and up around its rectangle. Under the gap detector,
the top path makes one positive circle turn and the other three sides stay at the basepoint.
The boundary loop is therefore not nullhomotopic even in the entire ladder.

Source: Derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 5, p. 79. The winding computation is not stated there. -/
theorem rectangle_winding : AddCircle.windingNumber (FundamentalGroup.fromPath
    (.mk ((rectangle ha hb).map (detector hab gap).continuous))) = 1 := by
  let d := detector hab gap
  have lifts : ((↑) : ℝ → T) ∘ realTurn.toContinuousMap = (rectangle ha hb).map d.continuous := by
    funext t
    change ((realTurn t : ℝ) : T) = d (rectangle ha hb t)
    apply trans_matches
    · intro v; exact (detect_top hab gap v).symm
    · apply trans_matches
      · intro v; exact (AddCircle.coe_period 1).trans (detect_rung hab gap b hb (along 1 0 v)).symm
      · apply trans_matches
        · intro v
          exact (AddCircle.coe_period 1).trans (detect_bottom hab gap (along b a v)).symm
        · intro v
          exact (AddCircle.coe_period 1).trans (detect_rung hab gap a ha (along 0 1 v)).symm
  have e := AddCircle.windingNumber_eq_div ((rectangle ha hb).map d.continuous) realTurn lifts
  change (_ : ℝ) = (realTurn 1 - realTurn 0) / 1 at e
  rw [realTurn.target, realTurn.source] at e
  exact_mod_cast (show (AddCircle.windingNumber _ : ℝ) = 1 by simpa using e)

include hab gap in
theorem rectangle_not_null : ¬(rectangle ha hb).Homotopic (Path.refl _) := by
  intro H
  let d := detector hab gap
  have e : FundamentalGroup.fromPath (.mk ((rectangle ha hb).map d.continuous)) = 1 := by
    apply CategoryTheory.End.ext; exact Path.Homotopic.Quotient.eq.mpr (H.map d)
  have z : AddCircle.windingNumber (FundamentalGroup.fromPath
      (.mk ((rectangle ha hb).map d.continuous))) = 0 := by
    rw [e]; exact congrArg Multiplicative.toAdd (map_one _)
  exact zero_ne_one (z.symm.trans (rectangle_winding ha hb hab gap))

-- Every point of this loop lies in the closed vertical strip [a,b].

include hab in
private lemma rectangle_strip (t : I) : (rectangle ha hb t).val.1 ≤ b := by
  unfold rectangle
  rw [Path.trans_apply]; split_ifs
  · exact Icc.convexComb_le hab.le _
  · rw [Path.trans_apply]; split_ifs
    · exact le_refl _
    · rw [Path.trans_apply]; split_ifs
      · change Icc.convexComb b a _ ≤ b
        rw [← Icc.convexComb_symm]; exact Icc.convexComb_le hab.le _
      · exact hab.le

-- If the entire left edge is in an open set of the ladder, a uniform strip is inside it.

private lemma uniform_strip {U : Set (Space R)} (hU : IsOpen U) (h₀ : (0 : I) ∈ R)
    (left : range (rung 0 h₀) ⊆ U) : ∃ ε : ℝ, 0 < ε ∧ ∀ z : Space R, (z.val.1 : ℝ) < ε → z ∈ U := by
  obtain ⟨O, hO, eq⟩ := isOpen_induced_iff.mp hU
  have sub : ({(0 : I)} : Set I) ×ˢ (univ : Set I) ⊆ O := by
    rintro ⟨x, y⟩ ⟨rfl, _⟩
    have h := left (mem_range_self (f := rung 0 h₀) y); rw [← eq] at h; exact h
  obtain ⟨V, W, hV, _, inc, all, small⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hO sub
  obtain ⟨ε, pos, ball⟩ := Metric.isOpen_iff.mp hV 0 (inc rfl)
  refine ⟨ε, pos, fun z hz ↦ ?_⟩; rw [← eq]
  apply small; refine ⟨ball ?_, all trivial⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; simpa [abs_of_nonneg z.val.1.2.1] using hz

/-- **Rung positions for the reciprocal ladder.** The selected coordinates are $0$ and
$1/(n+1)$ for natural $n$. They include $1$, the right edge. The corresponding ladder
keeps the vertical segments at these coordinates and both horizontal rails in the unit square.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 5, p. 79. -/
def reciprocalRungs : Set I := {x | x = 0 ∨ ∃ n : ℕ, (x : ℝ) = 1 / (n + 1 : ℝ)}

theorem mem_reciprocalRungs_iff (x : I) : x ∈ reciprocalRungs ↔
    x = 0 ∨ ∃ n : ℕ, (x : ℝ) = 1 / (n + 1 : ℝ) := by rfl

@[simp] theorem zero_mem_reciprocalRungs : (0 : I) ∈ reciprocalRungs := by left; rfl

private def atRung (n : ℕ) : I := ⟨1 / (n + 1 : ℝ), by
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr; linarith [n.cast_nonneg (α := ℝ)]⟩

private lemma is_rung (n : ℕ) : atRung n ∈ reciprocalRungs := .inr ⟨n, rfl⟩

private lemma step_lt (n : ℕ) : atRung (n + 1) < atRung n := by
  change 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 / (n + 1 : ℝ)
  apply one_div_lt_one_div_of_lt <;> push_cast <;> linarith [n.cast_nonneg (α := ℝ)]

private lemma next_gap (n : ℕ) : ∀ x ∈ reciprocalRungs, x ≤ atRung (n + 1) ∨ atRung n ≤ x := by
  rintro x (rfl | ⟨m, eq⟩)
  · exact .inl (atRung (n + 1)).property.1
  · rcases le_or_gt m n with h | h
    · right; change _ ≤ (x : ℝ); rw [eq]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
    · left; change (x : ℝ) ≤ _; rw [eq]
      apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.add_le_add_right h 1

private def GapsAtZero (R : Set I) := ∀ ε : ℝ, 0 < ε →
  ∃ a ∈ R, ∃ b ∈ R, a < b ∧ (b : ℝ) < ε ∧ ∀ x ∈ R, x ≤ a ∨ b ≤ x

private lemma reciprocal_gaps : GapsAtZero reciprocalRungs := by
  intro ε pos; obtain ⟨n, hn⟩ := exists_nat_one_div_lt pos
  exact ⟨_, is_rung (n + 1), _, is_rung n, step_lt n, hn, next_gap n⟩

private lemma essential_in {R : Set I} (h₀ : (0 : I) ∈ R) (gaps : GapsAtZero R)
    {U : Set (Space R)} (ho : IsOpen U) (hL : range (rung 0 h₀) ⊆ U) :
    ∃ (x : Space R) (γ : Path x x), (∀ t, γ t ∈ U) ∧ ¬γ.Homotopic (.refl x) := by
  obtain ⟨ε, pos, incl⟩ := uniform_strip ho h₀ hL
  obtain ⟨a, ha, b, hb, hab, small, gap⟩ := gaps ε pos
  refine ⟨_, rectangle ha hb, fun t ↦ incl _ ?_, rectangle_not_null ha hb hab gap⟩
  exact lt_of_le_of_lt
    (show ((rectangle ha hb t).val.1 : ℝ) ≤ b from rectangle_strip ha hb hab t) small

/-- **Every neighborhood of the limiting rung contains an essential loop.** No matter how
narrow the open neighborhood of the entire left edge, it contains a loop that is not
nullhomotopic even in the whole ladder. The basepoint is not fixed in advance.

Source: Derived here to solve the last assertion of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 5, p. 79. -/
theorem essential_near_edge {U : Set (Space reciprocalRungs)} (hU : IsOpen U)
    (hL : range (rung 0 zero_mem_reciprocalRungs) ⊆ U) :
    ∃ (x : Space reciprocalRungs) (γ : Path x x), (∀ t, γ t ∈ U) ∧ ¬γ.Homotopic (.refl x) :=
  essential_in zero_mem_reciprocalRungs reciprocal_gaps hU hL

-- Restrict an essential loop to an open set admitting a section. Its lift is still essential.

private lemma lift_essential {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cp : Continuous p) {U : Set X} (s : C(U, E)) (sect : ∀ u, p (s u) = u.val)
    {x : X} (γ : Path x x) (mem : ∀ t, γ t ∈ U) (bad : ¬γ.Homotopic (.refl x)) :
    ∃ (e : E) (η : Path e e), p e = x ∧ (∀ t, p (η t) = γ t) ∧ ¬η.Homotopic (.refl e) := by
  have hx : x ∈ U := γ.source ▸ mem 0
  let γ' : Path (⟨x, hx⟩ : U) ⟨x, hx⟩ :=
    ⟨⟨fun t ↦ ⟨γ t, mem t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
  let e := s ⟨x, hx⟩; let η := γ'.map s.continuous
  have he : p e = x := sect _
  have hv (t : I) : p (η t) = γ t := sect (γ' t)
  refine ⟨e, η, he, hv, fun H ↦ bad ?_⟩
  have hh := (H.map (⟨p, cp⟩ : C(E, X))).pathCast he.symm he.symm
  have eq : ((η.map cp).cast he.symm he.symm) = γ := Path.ext (funext hv)
  have eq₂ : (((Path.refl e).map cp).cast he.symm he.symm) = Path.refl x :=
    Path.ext (funext fun _ ↦ he)
  exact eq ▸ eq₂ ▸ hh

/-- **Accumulating gaps force essential loops in every covering.** Keep the rung at zero.
Suppose that within every positive distance of it are two distinct rungs with no rung
strictly between them. Every covering with a point over the foot of the zero rung then
contains an essential loop upstairs. The rest of the rung set need not be discrete,
countable, or even closed.

Source: This gap criterion is derived here from the example posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 5, p. 79, for reciprocal rungs. -/
theorem essential_of_gaps {E : Type*} [TopologicalSpace E] {R : Set I} (h₀ : (0 : I) ∈ R)
    (gaps : ∀ ε : ℝ, 0 < ε → ∃ a ∈ R, ∃ b ∈ R, a < b ∧ (b : ℝ) < ε ∧ ∀ x ∈ R, x ≤ a ∨ b ≤ x)
    {p : E → Space R} (hp : IsCoveringMap p) (e : E) (he : p e = rail R false 0) :
    ∃ (z : E) (η : Path z z), ¬η.Homotopic (.refl z) := by
  obtain ⟨U, ho, left, s, _, sect, _⟩ := rung_sheet hp 0 h₀ e he
  obtain ⟨_, γ, mem, bad⟩ := essential_in h₀ gaps ho left
  obtain ⟨z, η, _, _, hn⟩ := lift_essential hp.continuous s sect γ mem bad
  exact ⟨z, η, hn⟩

theorem essential_upstairs {E : Type*} [TopologicalSpace E] {p : E → Space reciprocalRungs}
    (hp : IsCoveringMap p) (e : E) (he : p e = rail reciprocalRungs false 0) :
    ∃ (z : E) (η : Path z z), ¬η.Homotopic (.refl z) :=
  essential_of_gaps zero_mem_reciprocalRungs reciprocal_gaps hp e he

private theorem reciprocalPathConnected : PathConnectedSpace (Space reciprocalRungs) := by
  have join (z : Space reciprocalRungs) : Joined (rail reciprocalRungs false 0) z := by
    let k := rung 0 zero_mem_reciprocalRungs
    have left : Joined (rail reciprocalRungs false 0) (rail reciprocalRungs true 0) :=
      ⟨(along 0 1).map k.continuous⟩
    have horiz (i : Bool) (x : I) : Joined (rail reciprocalRungs i 0) (rail reciprocalRungs i x) :=
      ⟨(along 0 x).map (rail reciprocalRungs i).continuous⟩
    rcases z.property with h | h | h
    · have eq : rail reciprocalRungs false z.val.1 = z := Subtype.ext (Prod.ext rfl h.symm)
      exact eq ▸ horiz false _
    · have eq : rail reciprocalRungs true z.val.1 = z := Subtype.ext (Prod.ext rfl h.symm)
      exact eq ▸ left.trans (horiz true _)
    · exact (horiz false z.val.1).trans ⟨(along 0 z.val.2).map (rung z.val.1 h).continuous⟩
  exact ⟨⟨rail _ false 0⟩, fun x y ↦ (join x).symm.trans (join y)⟩

/-- **The reciprocal ladder has no simply connected covering space.** No covering map to
this ladder has simply connected total space. The assertion does not assume surjectivity.
For a cover with a point over the lower left corner, there is a noncontractible loop upstairs.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, p. 56 (empty fibers allowed) and Exercise 5, p. 79, where
nonexistence is posed as an exercise. The essential loop for a cover meeting the corner is
derived here. -/
theorem no_simply_connected_cover {E : Type*} [TopologicalSpace E] {p : E → Space reciprocalRungs}
    (hp : IsCoveringMap p) : ¬SimplyConnectedSpace E := by
  intro h
  have : PathConnectedSpace (Space reciprocalRungs) := reciprocalPathConnected
  obtain ⟨e, he⟩ := hp.surjective (rail reciprocalRungs false 0)
  obtain ⟨z, η, hn⟩ := essential_upstairs hp e he
  exact hn (SimplyConnectedSpace.paths_homotopic η (.refl z))

abbrev Lower (R : Set I) := {z : Space R // z.val.2 ≠ 1}

abbrev Upper (R : Set I) := {z : Space R // z.val.2 ≠ 0}

private def shrunk {R : Set I} (t : I) (z : Lower R) : Lower R := by
  let y := t * z.val.val.2
  have hy : y ≠ 1 := by
    have lt : (z.val.val.2 : ℝ) < 1 :=
      lt_of_le_of_ne z.val.val.2.2.2 (fun e ↦ z.property (Subtype.ext e))
    have le : (y : ℝ) ≤ z.val.val.2 := mul_le_of_le_one_left z.val.val.2.2.1 t.2.2
    exact fun e ↦ (lt_of_le_of_lt le lt).ne (congrArg Subtype.val e)
  refine ⟨⟨(z.val.val.1, y), ?_⟩, hy⟩
  rcases z.val.property with h | h | h
  · left; simp [y, h]
  · exact False.elim (z.property h)
  · exact Or.inr (Or.inr h)

private def lowerEquiv (R : Set I) : HomotopyEquiv (Lower R) I where
  toFun := ⟨fun z ↦ z.val.val.1,
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  invFun := ⟨fun x ↦ ⟨rail R false x, zero_ne_one⟩, (rail R false).continuous.subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun u ↦ shrunk u.1 u.2
    continuous_toFun := by
      apply Continuous.subtype_mk; apply Continuous.subtype_mk
      exact (show Continuous (fun u : I × Lower R ↦ u.2.val.val.1) by fun_prop).prodMk
        (continuous_fst.mul (by fun_prop))
    map_zero_left := fun z ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (zero_mul _)))
    map_one_left := fun z ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (one_mul _))) }⟩
  right_inv := .refl _

private def flip {R : Set I} (z : Space R) : Space R := ⟨(z.val.1, unitInterval.symm z.val.2), by
  rcases z.property with h | h | h
  · right; left; simp [h]
  · left; simp [h]
  · exact Or.inr (Or.inr h)⟩

private lemma flip_cont (R : Set I) : Continuous (flip (R := R)) :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

private def halfEquiv (R : Set I) : Upper R ≃ₜ Lower R where
  toFun z := ⟨flip z.val, fun he ↦ z.property (unitInterval.symm_eq_one.mp he)⟩
  invFun z := ⟨flip z.val, fun he ↦ z.property (unitInterval.symm_eq_zero.mp he)⟩
  left_inv _ := Subtype.ext (Subtype.ext (Prod.ext rfl (unitInterval.symm_symm _)))
  right_inv _ := Subtype.ext (Subtype.ext (Prod.ext rfl (unitInterval.symm_symm _)))
  continuous_toFun := ((flip_cont R).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((flip_cont R).comp continuous_subtype_val).subtype_mk _

/-- **The two open rail neighborhoods are contractible.** Delete the entire top rail, or
delete the entire bottom rail. Each remaining open subspace is contractible. These two
open sets cover the ladder, even when the rung coordinates accumulate.

Source: This strengthening is derived here from the space in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 5, p. 79, and applies to arbitrary sets of rungs. -/
theorem contractible_halves (R : Set I) :
    ContractibleSpace (Lower R) ∧ ContractibleSpace (Upper R) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have lo : ContractibleSpace (Lower R) := (lowerEquiv R).contractibleSpace
  exact ⟨lo, (halfEquiv R).contractibleSpace⟩

private lemma null_in {X : Type*} [TopologicalSpace X] {U : Set X} [ContractibleSpace U]
    {x : X} (γ : Path x x) (h : ∀ t, γ t ∈ U) : γ.Homotopic (.refl x) := by
  let u : U := ⟨x, γ.source ▸ h 0⟩
  let l : Path u u :=
    ⟨⟨fun t ↦ ⟨γ t, h t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
  exact (SimplyConnectedSpace.paths_homotopic l (.refl u)).map ⟨Subtype.val, continuous_subtype_val⟩

instance instSemilocallySimplyConnectedSpace (R : Set I) :
    SemilocallySimplyConnectedSpace (Space R) where
  exists_mem_nhds z := by
    obtain ⟨lo, hi⟩ := contractible_halves R
    have ho (a : I) : IsOpen {v : Space R | v.val.2 ≠ a} :=
      isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const
    by_cases h : z.val.2 = 1
    · refine ⟨_, (ho 0).mem_nhds (by simp [h] : z.val.2 ≠ 0), ?_⟩
      exact fun γ hγ ↦ @null_in _ _ _ hi z γ hγ
    · exact ⟨_, (ho 1).mem_nhds h, fun γ hγ ↦ @null_in _ _ _ lo z γ hγ⟩

/-- **Semilocal simple connectivity does not guarantee a simply connected cover.**
The reciprocal ladder is compact, metrizable and path connected. Every point has a
neighborhood with trivial loops in the whole space, yet the space is not locally path
connected. Thus semilocal simple connectivity alone cannot replace local path connectivity
in the existence theorem for a simply connected covering space.

Source: This distinction is derived here for the space in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.3, Exercise 5, p. 79, which asks for nonexistence of a simply connected cover. -/
theorem local_distinction : CompactSpace (Space reciprocalRungs) ∧
    PathConnectedSpace (Space reciprocalRungs) ∧
    SemilocallySimplyConnectedSpace (Space reciprocalRungs) ∧
      ¬LocallyPathConnectedSpace (Space reciprocalRungs) := by
  have conv : Tendsto atRung atTop (𝓝 0) :=
    tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have rr : reciprocalRungs = insert 0 (range atRung) := by
    ext x; constructor
    · rintro (h | ⟨n, eq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨n, Subtype.ext eq.symm⟩
    · rintro (h | ⟨n, rfl⟩)
      · exact Or.inl h
      · exact is_rung n
  have hR : IsClosed reciprocalRungs := rr.symm ▸ conv.isCompact_insert_range.isClosed
  have closed : IsClosed {z : I × I | z.2 = 0 ∨ z.2 = 1 ∨ z.1 ∈ reciprocalRungs} :=
    (isClosed_eq continuous_snd continuous_const).union
      ((isClosed_eq continuous_snd continuous_const).union (hR.preimage continuous_fst))
  have pc : PathConnectedSpace (Space reciprocalRungs) := reciprocalPathConnected
  refine ⟨isCompact_iff_compactSpace.mp closed.isCompact, pc, inferInstance, fun hl ↦ ?_⟩
  obtain ⟨E, t, p, hs, hp, _⟩ :=
    UniversalCover.exists_isCoveringMap_simplyConnectedSpace (X := Space reciprocalRungs)
  exact no_simply_connected_cover hp hs

end RungLadder
