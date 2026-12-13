/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The one-sided interval arguments at the two copies of a point are adapted from
`Counterexamples/SeparableNotSecondCountable.lean` (Mathlib).
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Yury G. Kudryashov
-/

module

public import MathlibExt.Topology.Maps.IrreducibleSurjection
public import Counterexamples.SeparableNotSecondCountable
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-! # The irreducible projection of the split interval -/

public section

open Set Filter Topology Function unitInterval

namespace IrreducibleSurjection

local notation "K" => Icc (toLex ((0 : ℝ), true)) (toLex ((1 : ℝ), false))
private abbrev pr (p : ℝ ×ₗ Bool) := (ofLex p).1

private lemma left_interval {U : Set (ℝ ×ₗ Bool)} {x : ℝ} (h : U ∈ 𝓝 (toLex (x, false))) :
    ∃ l < x, ∀ y ∈ Ioo l x, ∀ b : Bool, toLex (y,b) ∈ U := by
  obtain ⟨p,hp,hU⟩ := exists_Ioc_subset_of_mem_nhds h (exists_lt _)
  obtain ⟨⟨v,b⟩,rfl⟩ := toLex.surjective p
  have hl : v < x := by simpa [Prod.Lex.toLex_lt_toLex, b.false_le.not_gt] using hp
  exact ⟨v,hl,fun y hy c ↦ hU ⟨Prod.Lex.toLex_lt_toLex.mpr (.inl hy.1),
    (Prod.Lex.toLex_lt_toLex.mpr (.inl hy.2)).le⟩⟩

private lemma right_interval {U : Set (ℝ ×ₗ Bool)} {x : ℝ} (h : U ∈ 𝓝 (toLex (x, true))) :
    ∃ r > x, ∀ y ∈ Ioo x r, ∀ b : Bool, toLex (y,b) ∈ U := by
  obtain ⟨p,hp,hU⟩ := exists_Ico_subset_of_mem_nhds h (exists_gt _)
  obtain ⟨⟨v,b⟩,rfl⟩ := toLex.surjective p
  have hr : x < v := by simpa [Prod.Lex.toLex_lt_toLex, b.le_true.not_gt] using hp
  exact ⟨v,hr,fun y hy c ↦ hU ⟨(Prod.Lex.toLex_lt_toLex.mpr (.inl hy.1)).le,
    Prod.Lex.toLex_lt_toLex.mpr (.inl hy.2)⟩⟩

private lemma pr_cont : Continuous pr := by
  apply OrderTopology.continuous_iff.mpr; intro a
  have hl : pr ⁻¹' Ioi a = Ioi (toLex (a,true)) := by
    ext p; obtain ⟨⟨x,b⟩,rfl⟩ := toLex.surjective p
    simp [pr, Prod.Lex.toLex_lt_toLex, b.le_true.not_gt]
  have hr : pr ⁻¹' Iio a = Iio (toLex (a,false)) := by
    ext p; obtain ⟨⟨x,b⟩,rfl⟩ := toLex.surjective p
    simp [pr, Prod.Lex.toLex_lt_toLex, b.false_le.not_gt]
  rw [hl,hr]; exact ⟨isOpen_Ioi,isOpen_Iio⟩

private lemma pr_proper : IsProperMap pr := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr; refine ⟨pr_cont,?_,?_⟩
  · intro F hF; apply isOpen_compl_iff.mp; rw [isOpen_iff_mem_nhds]; intro x hx
    have both (b : Bool) : toLex (x,b) ∈ Fᶜ := fun h ↦ hx ⟨_,h,rfl⟩
    obtain ⟨l,hl,hL⟩ := left_interval (hF.isOpen_compl.mem_nhds (both false))
    obtain ⟨r,hr,hR⟩ := right_interval (hF.isOpen_compl.mem_nhds (both true))
    apply mem_of_superset (Ioo_mem_nhds hl hr); rintro y hy ⟨z,hz,rfl⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := toLex.surjective z
    rcases lt_trichotomy a x with h | rfl | h
    · exact hL a ⟨hy.1,h⟩ b hz
    · exact both b hz
    · exact hR a ⟨h,hy.2⟩ b hz
  · intro x
    have he : pr ⁻¹' {x} = (fun b : Bool ↦ toLex (x,b)) '' univ := by
      ext z; obtain ⟨⟨a,b⟩,rfl⟩ := toLex.surjective z; cases b <;> simp [pr]
    rw [he]; exact (finite_univ.image _).isCompact

/-- **Projection from the endpoint-trimmed split interval.**

In the lexicographically ordered real line with a lower and upper copy of each point, take
the closed interval from the upper copy of $0$ to the lower copy of $1$. Projection forgets
the copy and takes values in the ordinary closed unit interval. Thus the two outermost
endpoint twins, not the interior twins, have been removed.

Source: Classical ordered split construction on Mathlib's lexicographic doubled line.
M. I. Cortez and T. Hauser, [*A note on the structural stability of almost one-to-one
maps*](https://arxiv.org/pdf/2509.23015v1), §1, p. 2, discuss irreducible maps without dense
injectivity points; this concrete projection is considered here. -/
@[expose]
def splitProjection (z : K) : I := ⟨(ofLex z.val).1, Prod.Lex.monotone_fst _ _ z.prop.1,
  Prod.Lex.monotone_fst _ _ z.prop.2⟩

private lemma compact_split : CompactSpace K := by
  constructor
  apply isCompact_iff_isCompact_univ.mp
  apply (pr_proper.isCompact_preimage (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    isClosed_Icc
  exact fun x hx ↦ (splitProjection ⟨x,hx⟩).prop

private lemma interior_mem {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) (b : Bool) : toLex (x,b) ∈ K :=
  ⟨Prod.Lex.toLex_le_toLex.mpr (.inl h₀),Prod.Lex.toLex_le_toLex.mpr (.inl h₁)⟩

private lemma lower_pos {x : ℝ} (hx : toLex (x, false) ∈ K) : 0 < x := by
  simpa [Prod.Lex.toLex_le_toLex, show ¬ true ≤ false by decide] using hx.1

private lemma upper_lt {x : ℝ} (hx : toLex (x, true) ∈ K) : x < 1 := by
  simpa [Prod.Lex.toLex_le_toLex, show ¬ true ≤ false by decide] using hx.2

private lemma endpoints : (toLex ((0 : ℝ),true) ∈ K) ∧ (toLex ((1 : ℝ),false) ∈ K) := by
  have h : toLex ((0 : ℝ),true) ≤ toLex (1,false) := Prod.Lex.toLex_le_toLex.mpr (.inl zero_lt_one)
  exact ⟨⟨le_rfl,h⟩,h,le_rfl⟩

private lemma split_onto : Surjective splitProjection := by
  intro y; rcases eq_or_lt_of_le y.prop.1 with h | h
  · exact ⟨⟨_,endpoints.1⟩,Subtype.ext h⟩
  rcases eq_or_lt_of_le y.prop.2 with h' | h'
  · exact ⟨⟨_,endpoints.2⟩,Subtype.ext h'.symm⟩
  · exact ⟨⟨_,interior_mem h h' false⟩,rfl⟩

private lemma split_irr : Irreducible splitProjection := by
  apply (open_fiber_iff split_onto).1.mpr
  intro U ho hn
  obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨⟨z,hz⟩,hWz⟩ := hn
  obtain ⟨⟨x, b⟩,rfl⟩ := toLex.surjective z
  have fit (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (H : ∀ b : Bool, toLex (y,b) ∈ W) :
      ∃ a : I, splitProjection ⁻¹' {a} ⊆ Subtype.val ⁻¹' W := by
    refine ⟨⟨y,hy⟩,?_⟩; rintro ⟨z,hz'⟩ h
    obtain ⟨⟨v,c⟩,rfl⟩ := toLex.surjective z
    have he : v = y := congrArg Subtype.val (show splitProjection _ = _ from h)
    exact he.symm ▸ H c
  have xb := (splitProjection ⟨toLex (x,b),hz⟩).prop
  change x ∈ Icc (0 : ℝ) 1 at xb
  cases b with
  | false =>
    have hp := lower_pos hz
    obtain ⟨l,hl,hL⟩ := left_interval (hW.mem_nhds hWz)
    obtain ⟨y,hy₁,hy₂⟩ := exists_between (max_lt hl hp)
    exact fit y ⟨(le_max_right ..).trans hy₁.le,hy₂.le.trans xb.2⟩
      fun c ↦ hL y ⟨(le_max_left ..).trans_lt hy₁,hy₂⟩ c
  | true =>
    have hp := upper_lt hz
    obtain ⟨r,hr,hR⟩ := right_interval (hW.mem_nhds hWz)
    obtain ⟨y,hy₁,hy₂⟩ := exists_between (lt_min hr hp)
    exact fit y ⟨xb.1.trans hy₁.le,hy₂.le.trans (min_le_right ..)⟩
      fun c ↦ hR y ⟨hy₁,hy₂.trans_le (min_le_left ..)⟩ c

private lemma singleton_split : singletonValues splitProjection = ({0,1} : Set I) := by
  ext y; constructor
  · intro h; by_contra hn
    have h₀ : 0 < y.val := lt_of_le_of_ne y.prop.1 fun e ↦ hn (.inl (Subtype.ext e.symm))
    have h₁ : y.val < 1 := lt_of_le_of_ne y.prop.2 fun e ↦ hn (.inr (Subtype.ext e))
    obtain ⟨z,hz⟩ := h
    let a : K := ⟨_,interior_mem h₀ h₁ false⟩; let b : K := ⟨_,interior_mem h₀ h₁ true⟩
    have he : a = b := (subsingleton_singleton (hz.le (show a ∈ splitProjection ⁻¹' {y} from rfl))
      (hz.le (show b ∈ splitProjection ⁻¹' {y} from rfl)))
    exact Bool.false_ne_true (congrArg (fun v : K ↦ (ofLex v.val).2) he)
  · rintro (rfl | rfl)
    · refine ⟨⟨_,endpoints.1⟩,?_⟩; ext ⟨z,hz⟩; obtain ⟨⟨x,b⟩,rfl⟩ := toLex.surjective z
      cases b with
      | false => simp [splitProjection, Subtype.ext_iff, (lower_pos hz).ne']
      | true => simp [splitProjection, Subtype.ext_iff]
    · refine ⟨⟨_,endpoints.2⟩,?_⟩; ext ⟨z,hz⟩; obtain ⟨⟨x,b⟩,rfl⟩ := toLex.surjective z
      cases b with
      | false => simp [splitProjection, Subtype.ext_iff]
      | true => simp [splitProjection, Subtype.ext_iff, (upper_lt hz).ne]

/-- **An irreducible compact split interval with only two singleton values.**

The endpoint-trimmed split interval is compact Hausdorff. Its projection to $[0,1]$ is a
continuous irreducible surjection. Its singleton values are exactly $0$ and $1$; thus they
are not dense, although every nonempty open subset of the split interval contains a whole
fiber. Compact Hausdorff irreducibility alone does not imply the metric-source conclusion.

Source: Concrete calculation derived here in the ordered split interval. M. I. Cortez and
T. Hauser, [*A note on the structural stability of almost one-to-one maps*](https://arxiv.org/pdf/2509.23015v1),
§1, p. 2, state the general distinction and cite [Ell69, Example 5.29]; no identification
with that particular example is assumed here. -/
theorem split_interval : CompactSpace K ∧ T2Space K ∧ Continuous splitProjection ∧
    Irreducible splitProjection ∧ singletonValues splitProjection = ({0,1} : Set I) :=
  ⟨compact_split,inferInstance,(pr_cont.comp continuous_subtype_val).subtype_mk _,
    split_irr,singleton_split⟩

end IrreducibleSurjection
