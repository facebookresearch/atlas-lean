/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Maps.CompactFiberBound
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.SeparatedMap
import Mathlib.Tactic

open Set Filter Topology

namespace CompactFiberBoundTest

private def fold (x : Bool × ℝ) := x.2 ^ 2
private def centers : Set (Bool × ℝ) := {(false, 0), (true, 0)}
private def sheet (b : Bool) : Set (Bool × ℝ) := Prod.fst ⁻¹' {b}

private lemma sheet_open (b : Bool) : IsOpen (sheet b) :=
  (isOpen_discrete _).preimage continuous_fst

private lemma pair_le {X : Type*} (a b : X) : ({a, b} : Set X).encard ≤ 2 := by
  simpa [one_add_one_eq_two] using encard_insert_le ({b} : Set X) a

-- The fold has at most two preimages in each separate sheet.
private lemma sheet_bound (b : Bool) (y : ℝ) : (sheet b ∩ fold ⁻¹' {y}).encard ≤ 2 := by
  rcases (sheet b ∩ fold ⁻¹' {y}).eq_empty_or_nonempty with e | ⟨⟨b', s⟩, hb, hs⟩
  · simp [e]
  · change b' = b at hb; subst b'
    apply le_trans (encard_mono (b := {(b, s), (b, -s)}) ?_) (pair_le _ _)
    rintro ⟨c, t⟩ ⟨hc, ht⟩; change c = b at hc; subst c
    have eq : t ^ 2 = s ^ 2 := (show t ^ 2 = y from ht).trans (show s ^ 2 = y from hs).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with rfl | rfl <;> simp

private def point (t : ℝ) (i : Bool × Bool) : Bool × ℝ := (i.1, if i.2 then t else -t)

private lemma four_near (U : Set (Bool × ℝ)) (ho : IsOpen U) (sub : centers ⊆ U) :
    ∃ y, 4 ≤ (U ∩ fold ⁻¹' {y}).encard := by
  have near (i : Bool × Bool) : ∀ᶠ t in 𝓝 (0 : ℝ), point t i ∈ U := by
    have hc : Continuous (fun t ↦ point t i) := by
      rcases i with ⟨a, b⟩; cases b
      · exact continuous_const.prodMk continuous_neg
      · exact continuous_const.prodMk continuous_id
    apply hc.continuousAt.preimage_mem_nhds (ho.mem_nhds (sub ?_))
    rcases i with ⟨a, b⟩; cases a <;> cases b <;> simp [point, centers]
  have allNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, point t i ∈ U :=
    (eventually_all.mpr near).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hin, ht⟩ := (allNear.and self_mem_nhdsWithin).exists
  have pos : 0 < t := ht
  have inj : Function.Injective (point t) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    have ac : a = c := congrArg Prod.fst e
    subst c
    have h := congrArg Prod.snd e
    cases b <;> cases d <;> try rfl
    · change -t = t at h; exfalso; linarith
    · change t = -t at h; exfalso; linarith
  have sub' : range (point t) ⊆ U ∩ fold ⁻¹' {t ^ 2} := by
    rintro _ ⟨i, rfl⟩; refine ⟨hin i, ?_⟩
    rcases i with ⟨_, b⟩; cases b <;> simp [point, fold]
  refine ⟨t ^ 2, ?_⟩
  simpa [inj.encard_range, ENat.card_eq_coe_fintype_card] using encard_mono sub'

-- On the compact marked set the sharp bound is two, and local two-to-one bounds hold.
-- These hypotheses cannot replace local injectivity: four sheets of the same fiber appear.
example : IsCompact centers ∧ Continuous fold ∧
    (∀ y, (centers ∩ fold ⁻¹' {y}).encard ≤ 2) ∧
    (∀ x ∈ centers, ∃ N, IsOpen N ∧ x ∈ N ∧ ∀ y, (N ∩ fold ⁻¹' {y}).encard ≤ 2) ∧
    ∀ U, IsOpen U → centers ⊆ U → ∃ y, 4 ≤ (U ∩ fold ⁻¹' {y}).encard := by
  refine ⟨(finite_singleton _ |>.insert _).isCompact, continuous_snd.pow _,
    fun _ ↦ (encard_mono inter_subset_left).trans (pair_le _ _), ?_, four_near⟩
  exact fun x _ ↦ ⟨sheet x.1, sheet_open _, rfl, sheet_bound _⟩

-- A second projection has no folds, but an injective restriction need not thicken without compactness.
private def escaping : Set (Bool × ℝ) := {(false, 0)} ∪ ({true} ×ˢ Ioi 0)

private lemma escaping_inj : escaping.InjOn Prod.snd := by
  rintro ⟨a, s⟩ ha ⟨b, t⟩ hb e
  change s = t at e; subst t; cases a <;> cases b <;> simp_all [escaping]

private lemma escaping_collision (U : Set (Bool × ℝ)) (ho : IsOpen U) (sub : escaping ⊆ U) :
    ¬ U.InjOn Prod.snd := by
  have h0 : (false, (0 : ℝ)) ∈ U := sub (Or.inl rfl)
  have hN' : ∀ᶠ t in 𝓝 (0 : ℝ), (false, t) ∈ U :=
    ((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds (ho.mem_nhds h0)
  have hN := hN'.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, hfalse, ht⟩ := (hN.and self_mem_nhdsWithin).exists
  intro h
  have eq := h hfalse (sub (show (true, t) ∈ escaping from Or.inr ⟨rfl, ht⟩)) rfl
  exact Bool.false_ne_true (congrArg Prod.fst eq)

example : escaping.InjOn Prod.snd ∧ IsLocallyInjective (Prod.snd : Bool × ℝ → ℝ) ∧
    ¬ IsCompact escaping ∧ ∀ U, IsOpen U → escaping ⊆ U → ¬ U.InjOn Prod.snd := by
  have hl : IsLocallyInjective (Prod.snd : Bool × ℝ → ℝ) := fun x ↦
    ⟨sheet x.1, sheet_open _, rfl, fun a ha b hb e ↦ Prod.ext
      ((show a.1 = x.1 from ha).trans (show b.1 = x.1 from hb).symm) e⟩
  refine ⟨escaping_inj, hl, ?_, escaping_collision⟩
  intro hk
  obtain ⟨U, ho, hsub, hinj⟩ := escaping_inj.exists_isOpen_superset hk
    (fun _ _ ↦ continuous_snd.continuousAt) (fun x _ ↦ isLocallyInjective_iff_nhds.mp hl x)
  exact escaping_collision _ ho hsub hinj

end CompactFiberBoundTest
