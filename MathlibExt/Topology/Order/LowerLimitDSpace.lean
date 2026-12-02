/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import MathlibExt.Topology.DSpace
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# The D property of the countable Sorgenfrey power

This module uses the product of `Topology.lower ℝ ⊓ Topology.upperSet ℝ` to state
Theorem 2.4 from Mikhail Patrakeev's paper *Reverse induction proof of D property of
the countable power of the Sorgenfrey line* (arXiv:2004.10775v1).

The proof comes from this repository's formalization of Patrakeev's paper in
`FormalizedPapers/Topology/Patrakeev2020/SorgenfreyPower` (`Foundations.lean` and
`DProperty.lean`). The producer of the legacy proof is unverified.
-/

open Set Filter Topology

namespace TopologicalSpace

noncomputable section

private abbrev X := ℕ → ℝ

local instance instSorgenfreyProduct : TopologicalSpace X :=
  @Pi.topologicalSpace ℕ (fun _ => ℝ) (fun _ => Topology.lower ℝ ⊓ Topology.upperSet ℝ)

private def rad (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private def box (x : X) (n : ℕ) : Set X :=
  {y | ∀ i < n, x i ≤ y i ∧ y i < x i + rad n}

private lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  positivity

private lemma rad_anti {m n : ℕ} (h : m ≤ n) : rad n ≤ rad m := by
  unfold rad
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_right h 1

private lemma rad_small {e : ℝ} (h : 0 < e) (m : ℕ) : ∃ n ≥ m, rad n < e := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt h
  refine ⟨max m k, le_max_left _ _, ?_⟩
  exact (rad_anti (le_max_right m k)).trans_lt hk

private lemma self_box (x : X) (n : ℕ) : x ∈ box x n :=
  fun _ _ => ⟨le_rfl, lt_add_of_pos_right _ (rad_pos n)⟩

private lemma box_anti (x : X) {m n : ℕ} (h : m ≤ n) : box x n ⊆ box x m := by
  intro y hy i hi
  exact ⟨(hy i (hi.trans_le h)).1,
    (hy i (hi.trans_le h)).2.trans_le (add_le_add_right (rad_anti h) _)⟩

private lemma lowerLimit_isOpen_Ico (a b : ℝ) :
    (Topology.lower ℝ ⊓ Topology.upperSet ℝ).IsOpen (Ico a b) := by
  have ha : (Topology.upperSet ℝ).IsOpen (Ici a) := IsUpperSet.Ici a
  have hb : (Topology.lower ℝ).IsOpen (Iio b) := by
    rw [← compl_Ici]
    exact TopologicalSpace.GenerateOpen.basic _ ⟨b, rfl⟩
  rw [← Ici_inter_Iio]
  exact @IsOpen.inter _ (Topology.lower ℝ ⊓ Topology.upperSet ℝ) _ _
    ((inf_le_right : Topology.lower ℝ ⊓ Topology.upperSet ℝ ≤ Topology.upperSet ℝ) _ ha)
    ((inf_le_left : Topology.lower ℝ ⊓ Topology.upperSet ℝ ≤ Topology.lower ℝ) _ hb)

private lemma exists_Ico_subset_of_mem_nhds {x : ℝ} {U : Set ℝ}
    (hU : U ∈ @nhds ℝ (Topology.lower ℝ ⊓ Topology.upperSet ℝ) x) :
    ∃ ε > 0, Ico x (x + ε) ⊆ U := by
  have hlower : (inferInstance : TopologicalSpace ℝ) ≤ Topology.lower ℝ := by
    apply le_generateFrom
    rintro s ⟨b, rfl⟩
    simpa only [compl_Ici] using isOpen_Iio (a := b)
  have hprincipal : @nhds ℝ (Topology.upperSet ℝ) x = 𝓟 (Ici x) := by
    let : TopologicalSpace ℝ := Topology.upperSet ℝ
    let : Topology.IsUpperSet ℝ := ⟨rfl⟩
    exact Topology.IsUpperSet.nhds_eq_principal_Ici x
  rw [@nhds_inf ℝ (Topology.lower ℝ) (Topology.upperSet ℝ) x, hprincipal] at hU
  have hle : 𝓝 x ⊓ 𝓟 (Ici x) ≤ @nhds ℝ (Topology.lower ℝ) x ⊓ 𝓟 (Ici x) :=
    inf_le_inf_right _ (nhds_mono hlower)
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_inf_iff_superset.mp (hle hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ε, hε, fun y hy => hVW ⟨hball ?_, (mem_principal.mp hW) hy.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  exact sub_lt_iff_lt_add'.mpr hy.2

private lemma box_open (x : X) (n : ℕ) : IsOpen (box x n) := by
  have hbox : box x n = (↑(Finset.range n) : Set ℕ).pi (fun i => Ico (x i) (x i + rad n)) := by
    ext y
    simp [box, Set.mem_pi]
  rw [hbox]
  exact @isOpen_set_pi ℕ (fun _ => ℝ) (fun _ => Topology.lower ℝ ⊓ Topology.upperSet ℝ)
    _ _ (Finset.range n).finite_toSet (fun i _ => lowerLimit_isOpen_Ico (x i) (x i + rad n))

private lemma finite_small (A : Finset ℕ) (e : ℕ → ℝ) (he : ∀ i ∈ A, 0 < e i)
    (m : ℕ) : ∃ n ≥ m, ∀ i ∈ A, i < n ∧ rad n < e i := by
  classical
  induction A using Finset.induction_on generalizing m with
  | empty => exact ⟨m, le_rfl, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨k, hkm, hk⟩ := ih (fun i hi => he i (Finset.mem_insert_of_mem hi)) m
    obtain ⟨n, hn, hne⟩ := rad_small (he a (Finset.mem_insert_self _ _)) (max k (a + 1))
    refine ⟨n, hkm.trans ((le_max_left _ _).trans hn), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn), hne⟩
    · exact ⟨(hk i hi).1.trans_le ((le_max_left _ _).trans hn),
        (rad_anti ((le_max_left _ _).trans hn)).trans_lt (hk i hi).2⟩

private lemma open_box {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ n, box x n ⊆ U := by
  classical
  have h := hU.mem_nhds hx
  rw [@nhds_pi ℕ (fun _ => ℝ) (fun _ => Topology.lower ℝ ⊓ Topology.upperSet ℝ)] at h
  obtain ⟨A, V, hV, hVU⟩ := Filter.mem_pi'.mp h
  choose ε hε hIco using fun i => exists_Ico_subset_of_mem_nhds (hV i)
  obtain ⟨n, _, hn⟩ := finite_small A ε (fun i _ => hε i) 0
  refine ⟨n, fun y hy => hVU (fun i hi => ?_)⟩
  have hi' := hn i hi
  exact hIco i ⟨(hy i hi'.1).1, (hy i hi'.1).2.trans (add_lt_add_right hi'.2 _)⟩

private lemma box_basis (x : X) : (𝓝 x).HasBasis (fun _ : ℕ => True) (box x) := by
  refine ⟨fun U => ?_⟩
  constructor
  · intro h
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp h
    obtain ⟨n, hn⟩ := open_box hV hxV
    exact ⟨n, trivial, hn.trans hVU⟩
  · rintro ⟨n, _, hn⟩
    exact mem_of_superset ((box_open x n).mem_nhds (self_box x n)) hn

local instance instFirstCountable : FirstCountableTopology X :=
  ⟨fun x => (box_basis x).isCountablyGenerated⟩

private lemma coordinate_eventually {f : ℕ → X} {x : X} (hf : Tendsto f atTop (𝓝 x))
    (i : ℕ) : ∀ᶠ k in atTop, x i ≤ f k i := by
  exact Filter.Eventually.mono (hf ((box_open x (i + 1)).mem_nhds (self_box _ _)))
    (fun k hk => (hk i (Nat.lt_succ_self _)).1)

private lemma coordinate_tendsto {f : ℕ → X} {x : X} (hf : Tendsto f atTop (𝓝 x))
    (i : ℕ) : Tendsto (fun k => f k i) atTop (𝓝 (x i)) := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨n, hn, hne⟩ := rad_small he (i + 1)
  have h := hf ((box_open x n).mem_nhds (self_box _ _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun k hk => ?_⟩
  have hp := hN k hk i (lt_of_lt_of_le (Nat.lt_succ_self _) hn)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.1)]
  linarith [hp.2]

private lemma all_box_eq {x y : X} (h : ∀ n, y ∈ box x n) : y = x := by
  funext i
  apply le_antisymm _ (h (i + 1) i (Nat.lt_succ_self _)).1
  by_contra! hi
  obtain ⟨n, hn, hne⟩ := rad_small (sub_pos.mpr hi) (i + 1)
  have := (h n i (lt_of_lt_of_le (Nat.lt_succ_self _) hn)).2
  linarith

local instance instT1Space : T1Space X := by
  refine ⟨fun x => ?_⟩
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have h : ∃ n, x ∉ box y n := by
    by_contra! h
    exact hy (all_box_eq h).symm
  obtain ⟨n, hn⟩ := h
  refine mem_of_superset ((box_open y n).mem_nhds (self_box _ _)) ?_
  intro z hz hzx
  exact hn (hzx ▸ hz)

private def CD (D : Set X) : Prop := IsClosed D ∧ IsDiscrete D

private lemma cd_empty : CD ∅ := ⟨isClosed_empty, Set.subsingleton_empty.isDiscrete⟩

private lemma cd_singleton (x : X) : CD {x} :=
  ⟨isClosed_singleton, (Set.subsingleton_singleton).isDiscrete⟩

private lemma cd_subset {D E : Set X} (hD : CD D) (h : E ⊆ D) : CD E :=
  ⟨isClosed_of_subset_discrete_closed h hD.2 hD.1, hD.2.mono h⟩

private lemma cd_union {D E : Set X} (hD : CD D) (hE : CD E) : CD (D ∪ E) :=
  ⟨hD.1.union hE.1, hD.2.union hE.2 hD.1 hE.1⟩

private lemma cd_no_seq {D : Set X} (hD : CD D) {f : ℕ → X} {x : X}
    (hf : Tendsto f atTop (𝓝 x)) (hmem : ∀ k, f k ∈ D) (hne : ∀ k, f k ≠ x) : False := by
  have hc := (cd_subset hD (show D \ {x} ⊆ D from sdiff_subset)).1
  have hx : x ∈ D \ {x} := hc.mem_of_tendsto hf
    (Eventually.of_forall (fun k => ⟨hmem k, hne k⟩))
  exact hx.2 rfl

private lemma cd_of_seq {D : Set X}
    (h : ∀ (f : ℕ → X) x, Tendsto f atTop (𝓝 x) →
      (∀ k, f k ∈ D) → (∀ k, f k ≠ x) → False) : CD D := by
  have hn (x : X) : x ∉ closure (D \ {x}) := by
    intro hx
    obtain ⟨f, hfD, hf⟩ := mem_closure_iff_seq_limit.mp hx
    exact h f x hf (fun k => (hfD k).1) (fun k => (hfD k).2)
  have hu (x : X) : ∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ D ⊆ {x} := by
    refine ⟨(closure (D \ {x}))ᶜ, isClosed_closure.isOpen_compl, hn x, ?_⟩
    intro y hy
    by_contra hne
    exact hy.1 (subset_closure ⟨hy.2, hne⟩)
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U, hU, hxU, hUD⟩ := hu x
    refine mem_of_superset (hU.mem_nhds hxU) ?_
    intro y hy hyD
    exact hx ((hUD ⟨hy, hyD⟩ : y = x) ▸ hyD)
  · apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨U, hU, hxU, hUD⟩ := hu x
    exact ⟨U, hU, hUD.antisymm (singleton_subset_iff.mpr ⟨hxU, hx⟩)⟩

private lemma cd_iUnion_finite {ι : Type*} [Finite ι] (D : ι → Set X) (hD : ∀ i, CD (D i)) :
    CD (⋃ i, D i) :=
  ⟨isClosed_iUnion_of_finite (fun i => (hD i).1),
    IsDiscrete.iUnion (fun i => (hD i).2) (fun i => (hD i).1)⟩

private lemma finite_color {ι : Type*} [Finite ι] (c : ℕ → ι) :
    ∃ (g : ℕ → ℕ) (i : ι), StrictMono g ∧ ∀ k, c (g k) = i := by
  have h : ∃ᶠ k in atTop, ∃ i, c k = i :=
    (Eventually.of_forall (fun k => ⟨c k, rfl⟩)).frequently
  obtain ⟨i, hi⟩ := Filter.frequently_exists.mp h
  obtain ⟨g, hg, hgi⟩ := extraction_of_frequently_atTop hi
  exact ⟨g, i, hg, hgi⟩

private lemma descending_coordinate {f : ℕ → X} {x : X} (hf : Tendsto f atTop (𝓝 x))
    (i : ℕ) : ∃ g : ℕ → ℕ, StrictMono g ∧ Antitone (fun k => f (g k) i) := by
  obtain ⟨g, hgood | hbad⟩ := exists_increasing_or_nonincreasing_subseq
    (fun a b : ℝ => b ≤ a) (fun k => f k i)
  · refine ⟨g, g.strictMono, fun a b hab => ?_⟩
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    · exact hgood _ _ hab
  · have hs : StrictMono (fun k => f (g k) i) :=
      fun a b hab => lt_of_not_ge (hbad _ _ hab)
    have ht := (coordinate_tendsto hf i).comp g.strictMono.tendsto_atTop
    have hl := g.strictMono.tendsto_atTop.eventually (coordinate_eventually hf i)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hl
    have hle := hs.monotone.ge_of_tendsto ht (N + 1)
    exact False.elim ((hs (Nat.lt_succ_self N)).not_ge
      (hle.trans (hN N le_rfl)))

private lemma descending_subseq (A : Finset ℕ) {f : ℕ → X} {x : X}
    (hf : Tendsto f atTop (𝓝 x)) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i ∈ A, Antitone (fun k => f (g k) i) := by
  classical
  induction A using Finset.induction_on generalizing f with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨g, hg, hga⟩ := descending_coordinate hf a
    obtain ⟨k, hk, hkA⟩ := ih (hf.comp hg.tendsto_atTop)
    refine ⟨g ∘ k, hg.comp hk, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hga.comp_monotone hk.monotone
    · exact hkA i hi

private lemma tendsto_of_box {f : ℕ → X} {x : X} (h : ∀ k, f k ∈ box x k) :
    Tendsto f atTop (𝓝 x) := by
  apply (box_basis x).tendsto_right_iff.mpr
  intro n _
  exact eventually_atTop.mpr ⟨n, fun k hk => box_anti x hk (h k)⟩

private lemma approximate_closures {f : ℕ → X} {x : X} {S : ℕ → Set X}
    (hf : Tendsto f atTop (𝓝 x)) (hS : ∀ k, f k ∈ closure (S k)) :
    ∃ (g : ℕ → ℕ) (q : ℕ → X), StrictMono g ∧
      (∀ k, q k ∈ S (g k)) ∧ Tendsto q atTop (𝓝 x) := by
  have h (n : ℕ) : ∃ N, ∀ k ≥ N, f k ∈ box x n :=
    eventually_atTop.mp (hf ((box_open x n).mem_nhds (self_box _ _)))
  choose N hN using h
  let g : ℕ → ℕ := fun n => n + ∑ j ∈ Finset.range (n + 1), N j
  have hg : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro k
    dsimp [g]
    rw [Finset.sum_range_succ (n := k + 1)]
    omega
  have hNg (k : ℕ) : N k ≤ g k := by
    dsimp [g]
    rw [Finset.sum_range_succ]
    omega
  have hex (k : ℕ) : ∃ q, q ∈ S (g k) ∧ q ∈ box x k := by
    have hb := (box_open x k).mem_nhds (hN k _ (hNg k))
    obtain ⟨q, hqB, hqS⟩ := mem_closure_iff_nhds.mp (hS (g k)) _ hb
    exact ⟨q, hqS, hqB⟩
  choose q hqS hqB using hex
  exact ⟨g, q, hg, hqS, tendsto_of_box hqB⟩

private def leA (A : Finset ℕ) (x y : X) : Prop := ∀ i ∈ A, x i ≤ y i

private def ltA (A : Finset ℕ) (x y : X) : Prop := ∀ i ∈ A, x i < y i

private def eqA (A : Finset ℕ) (x y : X) : Prop := ∀ i ∈ A, x i = y i

private lemma ltA_leA {A : Finset ℕ} {x y : X} (h : ltA A x y) : leA A x y :=
  fun i hi => (h i hi).le

private lemma leA_ltA {A : Finset ℕ} {x y z : X} (h : leA A x y) (k : ltA A y z) :
    ltA A x z := fun i hi => (h i hi).trans_lt (k i hi)

private lemma ltA_le {A : Finset ℕ} {x y z : X} (h : ltA A x y) (k : leA A y z) :
    ltA A x z := fun i hi => (h i hi).trans_le (k i hi)

private def crown (A : Finset ℕ) (T : Set X) : Set X := {x | ∃ t ∈ T, ltA A t x}

private def upper (A : Finset ℕ) (T : Set X) : Set X :=
  {x | ∀ e : ℝ, 0 < e → ∃ t ∈ T, ∀ i ∈ A, t i < x i + e}

private def edge (A : Finset ℕ) (T : Set X) : Set X := upper A T \ crown A T

private def bottom (A : Finset ℕ) (T : Set X) : Set X :=
  {x | x ∈ edge A T ∧ ∀ y ∈ edge A T, leA A y x → eqA A y x}

private lemma mem_upper {A : Finset ℕ} {T : Set X} {x : X} (hx : x ∈ T) : x ∈ upper A T :=
  fun _ he => ⟨x, hx, fun _ _ => lt_add_of_pos_right _ he⟩

private lemma crown_up {A : Finset ℕ} {T : Set X} {x y : X}
    (hx : x ∈ crown A T) (hxy : leA A x y) : y ∈ crown A T := by
  obtain ⟨t, ht, htx⟩ := hx
  exact ⟨t, ht, ltA_le htx hxy⟩

private lemma upper_lt_crown {A : Finset ℕ} {T : Set X} {x y : X}
    (hx : x ∈ upper A T) (hxy : ltA A x y) : y ∈ crown A T := by
  obtain ⟨n, _, hn⟩ := finite_small A (fun i => y i - x i)
    (fun i hi => sub_pos.mpr (hxy i hi)) 0
  obtain ⟨t, ht, htx⟩ := hx (rad n) (rad_pos n)
  refine ⟨t, ht, fun i hi => ?_⟩
  have := htx i hi
  have := (hn i hi).2
  linarith

private lemma closure_upper {A : Finset ℕ} {T : Set X} : closure T ⊆ upper A T := by
  intro x hx e he
  obtain ⟨n, _, hn⟩ := finite_small A (fun _ => e) (fun _ _ => he) 0
  obtain ⟨t, htx, ht⟩ := mem_closure_iff_nhds.mp hx _
    ((box_open x n).mem_nhds (self_box _ _))
  exact ⟨t, ht, fun i hi => (htx i (hn i hi).1).2.trans_le
    (add_le_add_right (hn i hi).2.le _)⟩

private lemma edge_down {A : Finset ℕ} {T : Set X} {x y : X}
    (hx : x ∈ upper A T) (hy : y ∈ edge A T) (hxy : leA A x y) :
    x ∈ edge A T := ⟨hx, fun hc => hy.2 (crown_up hc hxy)⟩

private lemma below_bottom {A : Finset ℕ} {T : Set X} {x y : X}
    (hx : x ∈ closure T) (hy : y ∈ bottom A T) (hxy : leA A x y) : eqA A x y :=
  hy.2 x (edge_down (closure_upper hx) hy.1 hxy) hxy

private def plane (B : Finset ℕ) (w : X) : Set X := {x | eqA B x w}

private lemma plane_closed (B : Finset ℕ) (w : X) : IsClosed (plane B w) := by
  apply IsSeqClosed.isClosed
  intro f x hf hlim i hi
  apply tendsto_nhds_unique (coordinate_tendsto hlim i)
  simpa only [hf _ i hi] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => w i) atTop (𝓝 (w i)))

private def broom (B : Finset ℕ) (P : Set X) : Prop := ∀ x ∈ P, ∀ y ∈ P, eqA B x y

private lemma broom_subset {B : Finset ℕ} {P Q : Set X} (h : broom B P) (hQ : Q ⊆ P) :
    broom B Q := fun x hx y hy => h x (hQ hx) y (hQ hy)

private lemma broom_closure {B : Finset ℕ} {P : Set X} (h : broom B P) : broom B (closure P) := by
  by_cases hP : P.Nonempty
  · obtain ⟨w, hw⟩ := hP
    have hp : P ⊆ plane B w := fun x hx => h x hx w hw
    have hc := closure_minimal hp (plane_closed B w)
    exact fun x hx y hy i hi => (hc hx i hi).trans (hc hy i hi).symm
  · have : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hP
    simp [this, broom]

private def covers (U : X → Set X) (D : Set X) : Set X := {x | ∃ d ∈ D, x ∈ U d}

private lemma covers_open {U : X → Set X} (hU : ∀ x, IsOpen (U x)) (D : Set X) :
    IsOpen (covers U D) := by
  have : covers U D = ⋃ d ∈ D, U d := by ext x; simp [covers]
  rw [this]
  exact isOpen_iUnion (fun d => isOpen_iUnion (fun _ => hU d))

private lemma covers_mono {U : X → Set X} {D E : Set X} (h : D ⊆ E) : covers U D ⊆ covers U E := by
  rintro x ⟨d, hd, hxd⟩
  exact ⟨d, h hd, hxd⟩

private def kernel (U : X → Set X) (P S : Set X) : Prop :=
  ∃ D, CD D ∧ D ⊆ P ∧ S ⊆ covers U D

private lemma kernel_empty (U : X → Set X) (P : Set X) : kernel U P ∅ :=
  ⟨∅, cd_empty, empty_subset _, empty_subset _⟩

private def mobile (A B : Finset ℕ) (T : Set X) (x : X) : Prop :=
  x ∈ edge A T ∧ ∃ y ∈ edge A T, eqA B y x ∧ ltA (A \ B) y x

private def facet (A B : Finset ℕ) (T : Set X) : Set X :=
  {x | mobile A B T x ∧ ∀ C, C ⊂ B → ¬ mobile A C T x}

private lemma facet_comparable {A B : Finset ℕ} {T : Set X} {x y : X} (_hB : B ⊆ A)
    (hx : x ∈ facet A B T) (hy : y ∈ facet A B T) (hxy : leA A x y) : eqA B x y := by
  classical
  obtain ⟨z, hz, hzxB, hzxA⟩ := hx.1.2
  let C := B.filter (fun i => x i = y i)
  have hCB : C ⊆ B := Finset.filter_subset _ _
  have hCy : mobile A C T y := by
    refine ⟨hy.1.1, z, hz, ?_, ?_⟩
    · intro i hi
      obtain ⟨hiB, hieq⟩ := Finset.mem_filter.mp hi
      exact (hzxB i hiB).trans hieq
    · intro i hi
      obtain ⟨hiA, hiC⟩ := Finset.mem_sdiff.mp hi
      by_cases hiB : i ∈ B
      · have hne : x i ≠ y i := fun heq => hiC (Finset.mem_filter.mpr ⟨hiB, heq⟩)
        rw [hzxB i hiB]
        exact lt_of_le_of_ne (hxy i hiA) hne
      · exact (hzxA i (Finset.mem_sdiff.mpr ⟨hiA, hiB⟩)).trans_le (hxy i hiA)
  have hBC : B ⊆ C := by
    by_contra h
    exact hy.2 C (Finset.ssubset_def.mpr ⟨hCB, h⟩) hCy
  exact fun i hi => (Finset.mem_filter.mp (hBC hi)).2

private lemma facet_cover (A : Finset ℕ) (T : Set X) {x : X} (hx : x ∈ edge A T) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.Nonempty ∧ x ∈ facet A B T := by
  classical
  have hm : mobile A A T x := ⟨hx, x, hx, fun _ _ => rfl, by simp [ltA]⟩
  have hex : ∃ n : ℕ, ∃ B : Finset ℕ, B ⊆ A ∧ B.card = n ∧ mobile A B T x :=
    ⟨A.card, A, Finset.Subset.refl _, rfl, hm⟩
  obtain ⟨B, hBA, hBn, hBx⟩ := Nat.find_spec hex
  have hmin : ∀ C, C ⊂ B → ¬ mobile A C T x := by
    intro C hCB hCx
    have hh : ∃ D : Finset ℕ, D ⊆ A ∧ D.card = C.card ∧ mobile A D T x :=
      ⟨C, hCB.1.trans hBA, rfl, hCx⟩
    have := Nat.find_min' hex hh
    have := Finset.card_lt_card hCB
    omega
  have hBne : B.Nonempty := by
    by_contra h
    have hb : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    obtain ⟨y, hy, _, hlt⟩ := hBx.2
    have hlt' : ltA A y x := by simpa [hb] using hlt
    exact hx.2 (upper_lt_crown hy.1 hlt')
  exact ⟨B, hBA, hBne, hBx, hmin⟩

private lemma facet_union_cd (A B : Finset ℕ) (hB : B ⊆ A) (T : Set X)
    (D : (B → ℝ) → Set X) (hD : ∀ w, CD (D w))
    (hsub : ∀ w, D w ⊆ closure (T ∩ facet A B T ∩ {x | ∀ i : B, x i = w i})) :
    CD (⋃ w, D w) := by
  apply cd_of_seq
  intro f x hf hmem hne
  choose w hw using fun k => mem_iUnion.mp (hmem k)
  obtain ⟨g, q, hg, hq, hqt⟩ := approximate_closures hf (fun k => hsub (w k) (hw k))
  obtain ⟨k, hk, hkA⟩ := descending_subseq A hqt
  have heq (j : ℕ) : w (g (k j)) = w (g (k 0)) := by
    have hc := facet_comparable hB (hq (k j)).1.2 (hq (k 0)).1.2
      (fun i hi => hkA i hi (Nat.zero_le j))
    funext i
    exact ((hq (k j)).2 i).symm.trans ((hc i i.2).trans ((hq (k 0)).2 i))
  exact cd_no_seq (hD (w (g (k 0)))) (hf.comp (hg.comp hk).tendsto_atTop)
    (fun j => heq j ▸ hw (g (k j))) (fun j => hne (g (k j)))

private lemma bottom_union_cd (A : Finset ℕ) (T : Set X) (D : (A → ℝ) → Set X)
    (hD : ∀ w, CD (D w))
    (hsub : ∀ w, D w ⊆ bottom A T ∩ {x | ∀ i : A, x i = w i}) :
    CD (⋃ w, D w) := by
  apply cd_of_seq
  intro f x hf hmem hne
  choose w hw using fun k => mem_iUnion.mp (hmem k)
  obtain ⟨g, hg, hgA⟩ := descending_subseq A hf
  have heq (j : ℕ) : w (g j) = w (g 0) := by
    have hc := (hsub (w (g 0)) (hw (g 0))).1.2 (f (g j))
      (hsub (w (g j)) (hw (g j))).1.1 (fun i hi => hgA i hi (Nat.zero_le j))
    funext i
    exact ((hsub _ (hw (g j))).2 i).symm.trans
      ((hc i i.2).trans ((hsub _ (hw (g 0))).2 i))
  exact cd_no_seq (hD (w (g 0))) (hf.comp hg.tendsto_atTop)
    (fun j => heq j ▸ hw (g j)) (fun j => hne (g j))

private lemma fiber_closed (A : Finset ℕ) (w : A → ℝ) :
    IsClosed {x : X | ∀ i : A, x i = w i} := by
  apply IsSeqClosed.isClosed
  intro f x hf hlim i
  apply tendsto_nhds_unique (coordinate_tendsto hlim i)
  simpa only [hf _ i] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => w i) atTop (𝓝 (w i)))

private lemma upper_congr {A : Finset ℕ} {T : Set X} {x y : X} (h : eqA A x y) :
    x ∈ upper A T ↔ y ∈ upper A T := by
  constructor
  · intro hx e he
    obtain ⟨t, ht, htx⟩ := hx e he
    exact ⟨t, ht, fun i hi => h i hi ▸ htx i hi⟩
  · intro hy e he
    obtain ⟨t, ht, hty⟩ := hy e he
    exact ⟨t, ht, fun i hi => (h i hi).symm ▸ hty i hi⟩

private lemma crown_congr {A : Finset ℕ} {T : Set X} {x y : X} (h : eqA A x y) :
    x ∈ crown A T ↔ y ∈ crown A T := by
  unfold crown ltA
  simp only [mem_ofPred_eq]
  congr! 3
  exact forall_congr' (fun i => forall_congr' (fun hi => by rw [h i hi]))

private lemma edge_congr {A : Finset ℕ} {T : Set X} {x y : X} (h : eqA A x y) :
    x ∈ edge A T ↔ y ∈ edge A T :=
  and_congr (upper_congr h) (not_congr (crown_congr h))

private lemma bottom_congr {A : Finset ℕ} {T : Set X} {x y : X} (h : eqA A x y)
    (hx : x ∈ bottom A T) : y ∈ bottom A T := by
  refine ⟨(edge_congr h).mp hx.1, ?_⟩
  intro z hz hzy i hi
  have hzx : leA A z x := fun j hj => (h j hj).symm ▸ hzy j hj
  exact (hx.2 z hz hzx i hi).trans (h i hi)

private lemma wellorder_subseq {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] (f : ℕ → ι) :
    ∃ g : ℕ → ℕ, StrictMono g ∧
      ((∀ k, f (g k) = f (g 0)) ∨ StrictMono (f ∘ g)) := by
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (fun a b : ι => a < b) f
  · exact ⟨g, g.strictMono, Or.inr hg⟩
  · have ha : Antitone (f ∘ g) := by
      intro a b hab
      rcases hab.eq_or_lt with rfl | hab
      · exact le_rfl
      · exact le_of_not_gt (hg a b hab)
    obtain ⟨v, hv, hmin⟩ := wellFounded_lt.has_min (range (f ∘ g)) (range_nonempty _)
    obtain ⟨N, rfl⟩ := hv
    refine ⟨fun k => g (N + k), g.strictMono.comp (strictMono_id.const_add N), Or.inl ?_⟩
    intro k
    simp only [Nat.add_zero]
    apply le_antisymm (ha (Nat.le_add_right N k))
    exact le_of_not_gt (hmin _ (mem_range_self (N + k)))

private lemma edge_bottom_union_cd {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    (A : Finset ℕ) (U : X → Set X) (S F G : ι → Set X)
    (hF : ∀ a, CD (F a)) (hG : ∀ a, CD (G a))
    (hS : Antitone S)
    (hFc : ∀ a, F a ⊆ closure (S a ∩ edge A (S a)))
    (hGc : ∀ a, G a ⊆ closure (S a) ∩ bottom A (S a))
    (hFcov : ∀ a, S a ∩ edge A (S a) ⊆ covers U (F a ∪ G a))
    (hGcov : ∀ a, closure (S a) ∩ bottom A (S a) ⊆ covers U (F a ∪ G a))
    (havoid : ∀ a b, a < b → Disjoint (closure (S b)) (covers U (F a ∪ G a))) :
    CD (⋃ a, F a ∪ G a) := by
  apply cd_of_seq
  intro f x hf hmem hne
  choose a ha using fun k => mem_iUnion.mp (hmem k)
  obtain ⟨g, hg, heq | hstrict⟩ := wellorder_subseq a
  · exact cd_no_seq (cd_union (hF (a (g 0))) (hG (a (g 0))))
      (hf.comp hg.tendsto_atTop) (fun k => heq k ▸ ha (g k)) (fun k => hne (g k))
  · have htypes (k : ℕ) : ∃ b : Bool, f (g k) ∈ if b then G (a (g k)) else F (a (g k)) := by
      rcases ha (g k) with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    choose b hb using htypes
    obtain ⟨k, c, hk, hkc⟩ := finite_color b
    let v := g ∘ k
    have hv := hg.comp hk
    have hvt := hf.comp hv.tendsto_atTop
    have hvs : StrictMono (a ∘ v) := hstrict.comp hk
    cases c with
    | false =>
      have hvF (j : ℕ) : f (v j) ∈ F (a (v j)) := by
        simpa only [v, Function.comp_apply, hkc j, Bool.false_eq_true, ↓reduceIte] using hb (k j)
      obtain ⟨l, q, hl, hq, hqt⟩ := approximate_closures hvt (fun j => hFc _ (hvF j))
      obtain ⟨r, hr, hrA⟩ := descending_subseq A hqt
      let i := a (v (l (r 0)))
      let j := a (v (l (r 1)))
      have hij : i < j := hvs (hl (hr Nat.zero_lt_one))
      have hqj : q (r 1) ∈ S i := hS hij.le (hq (r 1)).1
      have he : q (r 1) ∈ edge A (S i) :=
        edge_down (mem_upper hqj) (hq (r 0)).2
          (fun d hd => hrA d hd (Nat.zero_le 1))
      exact Set.disjoint_left.mp (havoid i j hij) (subset_closure (hq (r 1)).1)
        (hFcov i ⟨hqj, he⟩)
    | true =>
      have hvG (j : ℕ) : f (v j) ∈ G (a (v j)) := by
        simpa only [v, Function.comp_apply, hkc j, ↓reduceIte] using hb (k j)
      obtain ⟨r, hr, hrA⟩ := descending_subseq A hvt
      let i := a (v (r 0))
      let j := a (v (r 1))
      have hij : i < j := hvs (hr Nat.zero_lt_one)
      have hqj : f (v (r 1)) ∈ closure (S i) :=
        closure_mono (hS hij.le) (hGc j (hvG (r 1))).1
      have heq := below_bottom hqj (hGc i (hvG (r 0))).2
        (fun d hd => hrA d hd (Nat.zero_le 1))
      have hb' : f (v (r 1)) ∈ bottom A (S i) :=
        bottom_congr (fun d hd => (heq d hd).symm) (hGc i (hvG (r 0))).2
      exact Set.disjoint_left.mp (havoid i j hij) (hGc j (hvG (r 1))).1
        (hGcov i ⟨hqj, hb'⟩)

private def pruneSeq (U : X → Set X) (T : Set X) (K : Set X → Set X)
    (a : Ordinal.{0}) : Set X := T \ ⋃ b < a, covers U (K (pruneSeq U T K b))
termination_by a

private lemma prune_eq (U : X → Set X) (T : Set X) (K : Set X → Set X) (a : Ordinal.{0}) :
    pruneSeq U T K a = T \ ⋃ b < a, covers U (K (pruneSeq U T K b)) := by
  rw [pruneSeq]

private lemma prune_subset (U : X → Set X) (T : Set X) (K : Set X → Set X) (a : Ordinal.{0}) :
    pruneSeq U T K a ⊆ T := by
  rw [pruneSeq]
  exact sdiff_subset

private lemma prune_anti (U : X → Set X) (T : Set X) (K : Set X → Set X) :
    Antitone (pruneSeq U T K) := by
  intro a b hab
  rw [prune_eq U T K a, prune_eq U T K b]
  apply sdiff_subset_sdiff_right
  exact iUnion₂_mono' (fun c hc => ⟨c, hc.trans_le hab, subset_rfl⟩)

private lemma prune_avoid (U : X → Set X) (hU : ∀ x, IsOpen (U x))
    (T : Set X) (K : Set X → Set X) {a b : Ordinal.{0}} (hab : a < b) :
    Disjoint (closure (pruneSeq U T K b)) (covers U (K (pruneSeq U T K a))) := by
  apply Set.disjoint_left.mpr
  have hh : pruneSeq U T K b ⊆ (covers U (K (pruneSeq U T K a)))ᶜ := by
    rw [prune_eq U T K b]
    exact fun x hx hc => hx.2 (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨hab, hc⟩⟩)
  exact fun x hx => closure_minimal hh (covers_open hU _).isClosed_compl hx

private lemma prune_stops (U : X → Set X) (T : Set X) (K : Set X → Set X) :
    ∃ a : Ordinal.{0}, Disjoint (pruneSeq U T K a) (covers U (K (pruneSeq U T K a))) := by
  have hn := Cardinal.not_injective_limitation_set (pruneSeq U T K)
  rw [Set.injOn_iff_injective, Function.not_injective_iff] at hn
  obtain ⟨a, b, hab, hne⟩ := hn
  have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
  have h (a b : Ordinal.{0}) (hab : a < b) (heq : pruneSeq U T K a = pruneSeq U T K b) :
      Disjoint (pruneSeq U T K a) (covers U (K (pruneSeq U T K a))) := by
    apply Set.disjoint_left.mpr
    intro x hx hc
    rw [heq, prune_eq U T K b] at hx
    exact hx.2 (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨hab, hc⟩⟩)
  rcases lt_or_gt_of_ne hne' with ha | hb
  · exact ⟨a.val, h a.val b.val ha hab⟩
  · exact ⟨b.val, h b.val a.val hb hab.symm⟩

private lemma prune_kernel (A : Finset ℕ) (U : X → Set X) (hU : ∀ x, IsOpen (U x))
    (T : Set X)
    (hF : ∀ S ⊆ T, kernel U (closure (S ∩ edge A S)) (S ∩ edge A S))
    (hG : ∀ S ⊆ T, kernel U (closure S ∩ bottom A S) (closure S ∩ bottom A S)) :
    ∃ Q ⊆ T, ∃ D, CD D ∧ D ⊆ closure T ∧ T \ Q ⊆ covers U D ∧
      Q ⊆ crown A Q ∧ Disjoint (closure Q) (bottom A Q) := by
  classical
  have hchoices (S : Set X) : ∃ F G, S ⊆ T →
      CD F ∧ F ⊆ closure (S ∩ edge A S) ∧ S ∩ edge A S ⊆ covers U F ∧
      CD G ∧ G ⊆ closure S ∩ bottom A S ∧ closure S ∩ bottom A S ⊆ covers U G := by
    by_cases hST : S ⊆ T
    · obtain ⟨F, hFc, hFs, hFcov⟩ := hF S hST
      obtain ⟨G, hGc, hGs, hGcov⟩ := hG S hST
      exact ⟨F, G, fun _ => ⟨hFc, hFs, hFcov, hGc, hGs, hGcov⟩⟩
    · exact ⟨∅, ∅, fun h => (hST h).elim⟩
  choose F G hFG using hchoices
  let K := fun S => F S ∪ G S
  let S := pruneSeq U T K
  have hSa (a : Ordinal.{0}) : S a ⊆ T := prune_subset U T K a
  obtain ⟨a, ha⟩ := prune_stops U T K
  let D := ⋃ b : Set.Iic a, K (S b)
  have hDc : CD D := by
    apply edge_bottom_union_cd A U (fun b : Set.Iic a => S b)
      (fun b => F (S b)) (fun b => G (S b))
    · intro b; exact (hFG _ (hSa b)).1
    · intro b; exact (hFG _ (hSa b)).2.2.2.1
    · exact fun b c hbc => prune_anti U T K hbc
    · intro b; exact (hFG _ (hSa b)).2.1
    · intro b; exact (hFG _ (hSa b)).2.2.2.2.1
    · intro b; exact ((hFG _ (hSa b)).2.2.1).trans (covers_mono subset_union_left)
    · intro b; exact ((hFG _ (hSa b)).2.2.2.2.2).trans (covers_mono subset_union_right)
    · intro b c hbc; exact prune_avoid U hU T K hbc
  have hDT : D ⊆ closure T := by
    rintro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    have hh := hFG _ (hSa b)
    rcases hb with h | h
    · exact closure_mono (inter_subset_left.trans (hSa b)) (hh.2.1 h)
    · exact closure_mono (hSa b) (hh.2.2.2.2.1 h).1
  have hcov : T \ S a ⊆ covers U D := by
    intro x hx
    have hnx : x ∈ ⋃ b < a, covers U (K (S b)) := by
      by_contra h
      exact hx.2 (by change x ∈ pruneSeq U T K a; rw [prune_eq]; exact ⟨hx.1, h⟩)
    obtain ⟨b, hb⟩ := mem_iUnion.mp hnx
    obtain ⟨hba, hb⟩ := mem_iUnion.mp hb
    exact covers_mono (subset_iUnion (fun c : Set.Iic a => K (S c)) ⟨b, hba.le⟩) hb
  have haC : Disjoint (closure (S a)) (covers U (K (S a))) := by
    apply Set.disjoint_left.mpr
    have hh : S a ⊆ (covers U (K (S a)))ᶜ :=
      fun x hx => Set.disjoint_left.mp ha hx
    exact fun x hx => closure_minimal hh (covers_open hU _).isClosed_compl hx
  refine ⟨S a, hSa a, D, hDc, hDT, hcov, ?_, ?_⟩
  · intro x hx
    by_contra hn
    have he : x ∈ S a ∩ edge A (S a) := ⟨hx, mem_upper hx, hn⟩
    exact Set.disjoint_left.mp ha hx
      (covers_mono subset_union_left ((hFG _ (hSa a)).2.2.1 he))
  · apply Set.disjoint_left.mpr
    intro x hx hb
    exact Set.disjoint_left.mp haC hx
      (covers_mono subset_union_right ((hFG _ (hSa a)).2.2.2.2.2 ⟨hx, hb⟩))

private lemma descend_avoid (A : Finset ℕ) (Q : Set X) (hQ : Q ⊆ crown A Q)
    (t : X) (ht : t ∈ Q) (H : Finset X) :
    ∃ q ∈ Q, leA A q t ∧ ∀ v ∈ H, ∀ i ∈ A, q i ≠ v i := by
  classical
  choose next hnQ hnext using fun q : Q => hQ q.2
  let u : ℕ → Q := fun n => Nat.rec ⟨t, ht⟩ (fun _ q => ⟨next q, hnQ q⟩) n
  have hus (n : ℕ) : ltA A (u (n + 1)).val (u n).val := by
    change ltA A (next (u n)) (u n).val
    exact hnext (u n)
  have hui (i : ℕ) (hi : i ∈ A) : StrictAnti (fun n => (u n).val i) :=
    strictAnti_nat_of_succ_lt (fun n => hus n i hi)
  let bad : Set ℕ := ⋃ i ∈ A, (fun n => (u n).val i) ⁻¹' ((fun v : X => v i) '' (↑H : Set X))
  have hbad : bad.Finite := by
    apply Set.Finite.biUnion A.finite_toSet
    intro i hi
    exact (H.finite_toSet.image (fun v => v i)).preimage (hui i hi).injective.injOn
  obtain ⟨n, hn⟩ := hbad.exists_notMem
  refine ⟨(u n).val, (u n).2, ?_, ?_⟩
  · exact fun i hi => (hui i hi).antitone (Nat.zero_le n)
  · intro v hv i hi heq
    apply hn
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, v, hv, heq.symm⟩⟩

private def mass (A : Finset ℕ) (x : X) : ℝ := ∑ i ∈ A, x i

private lemma mass_mono {A : Finset ℕ} {x y : X} (h : leA A x y) : mass A x ≤ mass A y :=
  Finset.sum_le_sum h

private lemma eqA_of_mass {A : Finset ℕ} {x y : X} (h : leA A x y)
    (hm : mass A y ≤ mass A x) : eqA A x y := by
  intro i hi
  by_contra he
  have hh : mass A x < mass A y :=
    Finset.sum_lt_sum h ⟨i, hi, lt_of_le_of_ne (h i hi) he⟩
  exact hh.not_ge hm

private lemma approx_min (A : Finset ℕ) (Q : Set X) (hQ : Q ⊆ crown A Q)
    (L : ℝ) (hL : ∀ q ∈ Q, L ≤ mass A q) (p : X) (hp : p ∈ Q)
    (e : ℝ) (he : 0 < e) (H : Finset X) :
    ∃ q ∈ Q, ltA A q p ∧ (∀ v ∈ H, ∀ i ∈ A, q i ≠ v i) ∧
      ∀ s ∈ Q, ltA A s q → mass A q - mass A s < e := by
  let M : Set ℝ := mass A '' {s ∈ Q | ltA A s p}
  have hM : M.Nonempty := by
    obtain ⟨t, ht, htp⟩ := hQ hp
    exact ⟨mass A t, t, ⟨ht, htp⟩, rfl⟩
  have hMb : BddBelow M := ⟨L, fun _ ⟨s, hs, heq⟩ => heq ▸ hL s hs.1⟩
  obtain ⟨z, hz, hzlt⟩ := exists_lt_of_csInf_lt hM (lt_add_of_pos_right (sInf M) he)
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨q, hq, hqt, havoid⟩ := descend_avoid A Q hQ t ht.1 H
  refine ⟨q, hq, leA_ltA hqt ht.2, havoid, ?_⟩
  intro s hs hsq
  have hsp := ltA_le hsq hqt
  have hm : sInf M ≤ mass A s := csInf_le hMb ⟨s, ⟨hs, ltA_le hsp (ltA_leA ht.2)⟩, rfl⟩
  have hqt' := mass_mono hqt
  linarith

private lemma upper_mass (A : Finset ℕ) (Q : Set X) {q y : X} {e : ℝ}
    (hmin : ∀ s ∈ Q, ltA A s q → mass A q - mass A s < e)
    (hy : y ∈ upper A Q) (hyq : ltA A y q) : mass A q - mass A y ≤ e := by
  apply le_of_forall_pos_le_add
  intro d hd
  obtain ⟨n, _, hn⟩ := finite_small A
    (fun i => min (q i - y i) (d / (A.card + 1 : ℝ)))
    (fun i hi => lt_min (sub_pos.mpr (hyq i hi)) (by positivity)) 0
  obtain ⟨s, hs, hsy⟩ := hy (rad n) (rad_pos n)
  have hsq : ltA A s q := by
    intro i hi
    have := hsy i hi
    have := (hn i hi).2.trans_le (min_le_left _ _)
    linarith
  have hms : mass A s ≤ mass A y + (A.card : ℝ) * (d / (A.card + 1 : ℝ)) := by
    calc
      mass A s ≤ ∑ i ∈ A, (y i + d / (A.card + 1 : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact ((hsy i hi).trans_le
          (add_le_add_right ((hn i hi).2.trans_le (min_le_right _ _)).le _)).le
      _ = mass A y + (A.card : ℝ) * (d / (A.card + 1 : ℝ)) := by
        simp [mass, Finset.sum_add_distrib, nsmul_eq_mul]
  have hd' : (A.card : ℝ) * (d / (A.card + 1 : ℝ)) ≤ d := by
    have hpos : (0 : ℝ) < A.card + 1 := by positivity
    have hh : 0 ≤ d / (A.card + 1 : ℝ) := by positivity
    have heq : (A.card + 1 : ℝ) * (d / (A.card + 1 : ℝ)) = d := by
      exact mul_div_cancel₀ d (ne_of_gt hpos)
    nlinarith
  have h := hmin s hs hsq
  linarith

private lemma countable_cones (A : Finset ℕ) (Q : Set X) (hne : Q.Nonempty) :
    ∃ p : ℕ → X, (∀ n, p n ∈ Q) ∧ crown A Q ⊆ {x | ∃ n, ltA A (p n) x} := by
  classical
  let C : Q → Set (A → ℝ) := fun q => {y | ∀ i : A, (q : X) i < y i}
  have hC (q : Q) : IsOpen (C q) := by
    have heq : C q = ⋂ i : A, {y | (q : X) i < y i} := by ext y; simp [C]
    rw [heq]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  obtain ⟨S, hSc, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable C hC
  obtain ⟨q₀, hq₀⟩ := hne
  have hSn : (insert (⟨q₀, hq₀⟩ : Q) S).Nonempty := ⟨_, mem_insert _ _⟩
  obtain ⟨p, hp⟩ := (hSc.insert (⟨q₀, hq₀⟩ : Q)).exists_eq_range hSn
  refine ⟨fun n => p n, fun n => (p n).2, ?_⟩
  rintro x ⟨t, ht, htx⟩
  have hx : (fun i : A => x i) ∈ ⋃ q, C q := mem_iUnion.mpr ⟨⟨t, ht⟩, fun i => htx i i.2⟩
  rw [← hSU] at hx
  obtain ⟨q, hq⟩ := mem_iUnion.mp hx
  obtain ⟨hqS, hqx⟩ := mem_iUnion.mp hq
  have hqp : q ∈ range p := hp ▸ mem_insert_of_mem _ hqS
  obtain ⟨n, rfl⟩ := hqp
  exact ⟨n, fun i hi => hqx ⟨i, hi⟩⟩

private def historySeq {α : Type*} (step : (n : ℕ) → (Fin n → α) → α) (n : ℕ) : α :=
  step n (fun i => historySeq step i)
termination_by n


private lemma crown_discrete (A : Finset ℕ) (hA : A.Nonempty) (Q : Set X)
    (hQ : Q ⊆ crown A Q) (hbottom : Disjoint (closure Q) (bottom A Q))
    (L : ℝ) (hL : ∀ q ∈ Q, L ≤ mass A q) :
    ∃ E, CD E ∧ E ⊆ Q ∧ Q ⊆ {x | ∃ e ∈ E, ltA A e x} := by
  classical
  by_cases hne : Q.Nonempty
  swap
  · have hQe : Q = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact ⟨∅, cd_empty, empty_subset _, by simp [hQe]⟩
  obtain ⟨p, hpQ, hp⟩ := countable_cones A Q hne
  have hstep (n : ℕ) (f : Fin n → X) :
      ∃ q ∈ Q, ltA A q (p n) ∧ (∀ j : Fin n, ∀ i ∈ A, q i ≠ f j i) ∧
        ∀ s ∈ Q, ltA A s q → mass A q - mass A s < rad n := by
    obtain ⟨q, hq, hqp, havoid, hmin⟩ :=
      approx_min A Q hQ L hL (p n) (hpQ n) (rad n) (rad_pos n) (Finset.univ.image f)
    exact ⟨q, hq, hqp, fun j i hi => havoid (f j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) i hi, hmin⟩
  choose step hsQ hsp hsn hsmin using hstep
  let q := historySeq step
  have hq (n : ℕ) : q n = step n (fun i => q i) := by
    exact historySeq.eq_def step n
  have hqQ (n : ℕ) : q n ∈ Q := by rw [hq]; exact hsQ _ _
  have hqp (n : ℕ) : ltA A (q n) (p n) := by rw [hq]; exact hsp _ _
  have hqn (j n : ℕ) (hjn : j < n) (i : ℕ) (hi : i ∈ A) : q n i ≠ q j i := by
    rw [hq n]
    exact hsn _ _ ⟨j, hjn⟩ i hi
  have hqm (n : ℕ) : ∀ s ∈ Q, ltA A s (q n) → mass A (q n) - mass A s < rad n := by
    rw [hq n]
    exact hsmin _ _
  refine ⟨range q, ?_, range_subset_iff.mpr hqQ, ?_⟩
  · apply cd_of_seq
    intro f x hf hmem hneq
    choose a ha using hmem
    obtain ⟨g, hg, heq | hstrict⟩ := wellorder_subseq a
    · have hconst : ∀ j, f (g j) = q (a (g 0)) := fun j => (ha (g j)).symm.trans (congrArg q (heq j))
      have he : x = q (a (g 0)) := by
        funext i
        exact tendsto_nhds_unique (coordinate_tendsto (hf.comp hg.tendsto_atTop) i)
          (by simpa only [Function.comp_def, hconst] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => q (a (g 0)) i) atTop (𝓝 (q (a (g 0)) i))))
      exact hneq (g 0) ((hconst 0).trans he.symm)
    · obtain ⟨k, hk, hkA⟩ := descending_subseq A (hf.comp hg.tendsto_atTop)
      let v := g ∘ k
      have hv := hg.comp hk
      have hvn : StrictMono (a ∘ v) := hstrict.comp hk
      have hvt := hf.comp hv.tendsto_atTop
      have hxQ : x ∈ closure Q := isClosed_closure.mem_of_tendsto hvt
        (Eventually.of_forall (fun j => subset_closure (show f (v j) ∈ Q from
          (ha (v j)) ▸ hqQ (a (v j)))))
      have hxl (j : ℕ) : ltA A x (f (v j)) := by
        intro i hi
        have hl := (hkA i hi).le_of_tendsto (coordinate_tendsto hvt i) (j + 1)
        have hh : f (v (j + 1)) i < f (v j) i := by
          apply lt_of_le_of_ne (hkA i hi (Nat.le_succ j))
          change f (v (j + 1)) i ≠ f (v j) i
          rw [← ha (v (j + 1)), ← ha (v j)]
          exact hqn _ _ (hvn (Nat.lt_succ_self _)) i hi
        exact hl.trans_lt hh
      have hminimal (y : X) (hy : y ∈ upper A Q) (hyx : leA A y x) : eqA A y x := by
        apply eqA_of_mass hyx
        by_contra! hm
        obtain ⟨N, _, hN⟩ := rad_small (sub_pos.mpr hm) 0
        have hbound := upper_mass A Q (hqm (a (v N))) hy
          (by rw [ha]; exact leA_ltA hyx (hxl N))
        have hmass : mass A x ≤ mass A (q (a (v N))) := by
          rw [ha]
          exact mass_mono (ltA_leA (hxl N))
        have hr := (rad_anti (hvn.id_le N)).trans_lt hN
        change rad (a (v N)) < mass A x - mass A y at hr
        linarith
      have hxedge : x ∈ edge A Q := by
        refine ⟨closure_upper hxQ, ?_⟩
        rintro ⟨s, hs, hsx⟩
        have he := hminimal s (mem_upper hs) (ltA_leA hsx)
        obtain ⟨i, hi⟩ := hA
        exact (hsx i hi).ne (he i hi)
      have hxb : x ∈ bottom A Q :=
        ⟨hxedge, fun y hy hyx => hminimal y hy.1 hyx⟩
      exact Set.disjoint_left.mp hbottom hxQ hxb
  · intro x hx
    obtain ⟨n, hn⟩ := hp (hQ hx)
    exact ⟨q n, mem_range_self _, ltA_le (hqp n) (ltA_leA hn)⟩

private def label (A : Finset ℕ) (m : ℕ) (x : X) : A → ℤ := fun i => ⌊x i / rad m⌋

private def cell (A : Finset ℕ) (m : ℕ) (w : A → ℤ) : Set X := {x | label A m x = w}

private lemma floor_bounds (m : ℕ) (x : ℝ) :
    (⌊x / rad m⌋ : ℝ) * rad m ≤ x ∧ x < ((⌊x / rad m⌋ : ℝ) + 1) * rad m := by
  constructor
  · exact (le_div_iff₀ (rad_pos m)).mp (Int.floor_le _)
  · exact (div_lt_iff₀ (rad_pos m)).mp (Int.lt_floor_add_one _)

private lemma label_box (A : Finset ℕ) (m : ℕ) (x : X) :
    ∃ n, ∀ y ∈ box x n, label A m y = label A m x := by
  obtain ⟨n, _, hn⟩ := finite_small A
    (fun i => ((⌊x i / rad m⌋ : ℝ) + 1) * rad m - x i)
    (fun i _ => sub_pos.mpr (floor_bounds m (x i)).2) 0
  refine ⟨n, fun y hy => ?_⟩
  funext i
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ (rad_pos m)).mpr
    exact (floor_bounds m (x i)).1.trans (hy i (hn i i.2).1).1
  · apply (div_lt_iff₀ (rad_pos m)).mpr
    change y i < ((⌊x i / rad m⌋ : ℝ) + 1) * rad m
    have := (hy i (hn i i.2).1).2
    have := (hn i i.2).2
    linarith

private lemma cell_open (A : Finset ℕ) (m : ℕ) (w : A → ℤ) : IsOpen (cell A m w) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨n, hn⟩ := label_box A m x
  exact mem_of_superset ((box_open x n).mem_nhds (self_box _ _))
    (fun y hy => (hn y hy).trans hx)

private lemma cell_closed (A : Finset ℕ) (m : ℕ) (w : A → ℤ) : IsClosed (cell A m w) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨n, hn⟩ := label_box A m x
  exact mem_of_superset ((box_open x n).mem_nhds (self_box _ _))
    (fun y hy heq => hx ((hn y hy).symm.trans heq))

private lemma cell_lt {A : Finset ℕ} {m : ℕ} {w : A → ℤ} {x y : X}
    (hx : x ∈ cell A m w) (hy : y ∈ cell A m w) {i : ℕ} (hi : i ∈ A) :
    y i < x i + rad m := by
  have heq : ⌊x i / rad m⌋ = ⌊y i / rad m⌋ := congrFun (hx.trans hy.symm) ⟨i, hi⟩
  have h1 := (floor_bounds m (x i)).1
  have h2 := (floor_bounds m (y i)).2
  rw [← heq] at h2
  nlinarith

private lemma cell_bounded (A : Finset ℕ) (m : ℕ) (w : A → ℤ) :
    ∃ L : ℝ, ∀ x ∈ cell A m w, L ≤ mass A x := by
  classical
  let z : X := fun i => if hi : i ∈ A then (w ⟨i, hi⟩ : ℝ) * rad m else 0
  refine ⟨mass A z, fun x hx => mass_mono (fun i hi => ?_)⟩
  have hh : ⌊x i / rad m⌋ = w ⟨i, hi⟩ := congrFun hx ⟨i, hi⟩
  simpa [z, hi, hh] using (floor_bounds m (x i)).1

private lemma cell_union_cd (A : Finset ℕ) (m : ℕ) (D : (A → ℤ) → Set X)
    (hD : ∀ w, CD (D w)) (hsub : ∀ w, D w ⊆ cell A m w) : CD (⋃ w, D w) := by
  apply cd_of_seq
  intro f x hf hmem hne
  have hx : x ∈ cell A m (label A m x) := rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually ((cell_open _ _ _).mem_nhds hx))
  apply cd_no_seq (hD (label A m x)) (hf.comp (strictMono_id.const_add N).tendsto_atTop)
    (fun j => ?_) (fun j => hne (N + j))
  obtain ⟨w, hw⟩ := mem_iUnion.mp (hmem (N + j))
  have heq : w = label A m x := (hsub w hw).symm.trans (hN _ (Nat.le_add_right N j))
  exact heq ▸ hw

private lemma rank_covers (U : X → Set X) (r : X → ℕ)
    (hUr : ∀ x, box x (r x) ⊆ U x) (m : ℕ) (A : Finset ℕ) (_hAm : A ⊆ Finset.range m)
    (R : Set X) (hR : broom (Finset.range m \ A) R) (w : A → ℤ)
    {q x : X} (hq : q ∈ R) (hx : x ∈ R) (hqm : r q = m)
    (hqcell : q ∈ cell A m w) (hxcell : x ∈ cell A m w) (hqx : leA A q x) : x ∈ U q := by
  apply hUr q
  rw [hqm]
  intro i hi
  by_cases hiA : i ∈ A
  · exact ⟨hqx i hiA, cell_lt hqcell hxcell hiA⟩
  · have heq := hR q hq x hx i (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi, hiA⟩)
    exact ⟨heq.le, by rw [← heq]; exact lt_add_of_pos_right _ (rad_pos m)⟩

private lemma facet_kernel (U : X → Set X) (r : X → ℕ) (P : Set X) (hP : IsClosed P)
    (m : ℕ) (A : Finset ℕ) (S : Set X) (hSP : S ⊆ P)
    (hSb : broom (Finset.range m \ A) S) (hSr : ∀ x ∈ S, r x = m)
    (hIH : ∀ B ⊆ A, B.Nonempty → ∀ R, IsClosed R → R ⊆ P →
      broom (Finset.range m \ (A \ B)) R → kernel U R {x ∈ R | r x = m}) :
    kernel U (closure (S ∩ edge A S)) (S ∩ edge A S) := by
  classical
  let Bs := {B : Finset ℕ // B ⊆ A}
  have : Finite Bs := Finite.of_injective
    (fun B : Bs => (⟨B.val, Finset.mem_powerset.mpr B.property⟩ : A.powerset))
    (by intro B C h; exact Subtype.ext (congrArg (fun d : A.powerset => d.val) h))
  have hchoice (B : Bs) (w : B.val → ℝ) : ∃ D, CD D ∧
      D ⊆ closure (S ∩ facet A B.val S ∩ {x | ∀ i : B.val, x i = w i}) ∧
      (B.val.Nonempty → S ∩ facet A B.val S ∩ {x | ∀ i : B.val, x i = w i} ⊆ covers U D) := by
    by_cases hB : B.val.Nonempty
    · let R := closure (S ∩ facet A B.val S ∩ {x | ∀ i : B.val, x i = w i})
      have hRP : R ⊆ P := closure_minimal (fun x hx => hSP hx.1.1) hP
      have hRS : R ⊆ closure S := closure_mono (fun x hx => hx.1.1)
      have hRf : R ⊆ {x | ∀ i : B.val, x i = w i} :=
        closure_minimal inter_subset_right (fiber_closed B.val w)
      have hRb : broom (Finset.range m \ (A \ B.val)) R := by
        intro x hx y hy i hi
        obtain ⟨hiM, hiC⟩ := Finset.mem_sdiff.mp hi
        by_cases hiB : i ∈ B.val
        · exact (hRf hx ⟨i, hiB⟩).trans (hRf hy ⟨i, hiB⟩).symm
        · have hiA : i ∉ A := fun hiA => hiC (Finset.mem_sdiff.mpr ⟨hiA, hiB⟩)
          exact broom_closure hSb x (hRS hx) y (hRS hy) i (Finset.mem_sdiff.mpr ⟨hiM, hiA⟩)
      obtain ⟨D, hDc, hDR, hcov⟩ := hIH B.val B.property hB R isClosed_closure hRP hRb
      exact ⟨D, hDc, hDR, fun _ x hx => hcov ⟨subset_closure hx, hSr x hx.1.1⟩⟩
    · exact ⟨∅, cd_empty, empty_subset _, fun hb => (hB hb).elim⟩
  choose D hDc hDs hDcov using hchoice
  let F := ⋃ B : Bs, ⋃ w, D B w
  refine ⟨F, ?_, ?_, ?_⟩
  · apply cd_iUnion_finite
    intro B
    exact facet_union_cd A B.val B.property S (D B) (hDc B) (hDs B)
  · intro x hx
    obtain ⟨B, hx⟩ := mem_iUnion.mp hx
    obtain ⟨w, hx⟩ := mem_iUnion.mp hx
    exact closure_mono (show S ∩ facet A B.val S ∩ {x | ∀ i : B.val, x i = w i} ⊆ S ∩ edge A S from
      fun y hy => ⟨hy.1.1, hy.1.2.1.1⟩) (hDs B w hx)
  · intro x hx
    obtain ⟨B, hBA, hB, hBfacet⟩ := facet_cover A S hx.2
    let b : Bs := ⟨B, hBA⟩
    let w : B → ℝ := fun i => x i
    have hc := hDcov b w hB (show x ∈ S ∩ facet A B S ∩ {x | ∀ i : B, x i = w i} from
      ⟨⟨hx.1, hBfacet⟩, fun _ => rfl⟩)
    exact covers_mono (fun y hy => mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨w, hy⟩⟩) hc

private lemma bottom_kernel (U : X → Set X) (P : Set X) (hP : IsClosed P)
    (m : ℕ) (A : Finset ℕ) (S : Set X) (hSP : S ⊆ P)
    (hSb : broom (Finset.range m \ A) S)
    (hRIH : ∀ R, IsClosed R → R ⊆ P → broom (Finset.range m) R → kernel U R R) :
    kernel U (closure S ∩ bottom A S) (closure S ∩ bottom A S) := by
  classical
  have hchoice (w : A → ℝ) : ∃ D, CD D ∧ D ⊆ closure S ∩ bottom A S ∧
      D ⊆ {x | ∀ i : A, x i = w i} ∧
      closure S ∩ bottom A S ∩ {x | ∀ i : A, x i = w i} ⊆ covers U D := by
    by_cases hw : ∃ x ∈ bottom A S, ∀ i : A, x i = w i
    · obtain ⟨z, hz, hzw⟩ := hw
      let R := closure S ∩ {x | ∀ i : A, x i = w i}
      have hRb : broom (Finset.range m) R := by
        intro x hx y hy i hi
        by_cases hiA : i ∈ A
        · exact (hx.2 ⟨i, hiA⟩).trans (hy.2 ⟨i, hiA⟩).symm
        · exact broom_closure hSb x hx.1 y hy.1 i (Finset.mem_sdiff.mpr ⟨hi, hiA⟩)
      have hRP : R ⊆ P := fun x hx => closure_minimal hSP hP hx.1
      have hRbot : R ⊆ bottom A S := fun x hx =>
        bottom_congr (fun i hi => (hzw ⟨i, hi⟩).trans (hx.2 ⟨i, hi⟩).symm) hz
      obtain ⟨D, hDc, hDR, hcov⟩ := hRIH R (isClosed_closure.inter (fiber_closed A w)) hRP hRb
      exact ⟨D, hDc, fun x hx => ⟨(hDR hx).1, hRbot (hDR hx)⟩,
        fun x hx => (hDR hx).2, fun x hx => hcov ⟨hx.1.1, hx.2⟩⟩
    · refine ⟨∅, cd_empty, empty_subset _, empty_subset _, ?_⟩
      intro x hx
      exact (hw ⟨x, hx.1.2, hx.2⟩).elim
  choose D hDc hDs hDf hcov using hchoice
  refine ⟨⋃ w, D w, ?_, iUnion_subset hDs, ?_⟩
  · exact bottom_union_cd A S D hDc (fun w x hx => ⟨(hDs w hx).2, hDf w hx⟩)
  · intro x hx
    let w : A → ℝ := fun i => x i
    exact covers_mono (subset_iUnion D w) (hcov w ⟨hx, fun _ => rfl⟩)

private lemma local_rank_kernel (U : X → Set X) (hU : ∀ x, IsOpen (U x))
    (r : X → ℕ) (hUr : ∀ x, box x (r x) ⊆ U x)
    (P : Set X) (hP : IsClosed P) (m : ℕ) (A : Finset ℕ) (hA : A.Nonempty)
    (hAm : A ⊆ Finset.range m) (R : Set X) (hRc : IsClosed R) (hRP : R ⊆ P)
    (hRb : broom (Finset.range m \ A) R) (w : A → ℤ)
    (T : Set X) (hTR : T ⊆ R) (hTc : T ⊆ cell A m w) (hTr : ∀ x ∈ T, r x = m)
    (hIH : ∀ B ⊆ A, B.Nonempty → ∀ S, IsClosed S → S ⊆ P →
      broom (Finset.range m \ (A \ B)) S → kernel U S {x ∈ S | r x = m})
    (hRIH : ∀ S, IsClosed S → S ⊆ P → broom (Finset.range m) S → kernel U S S) :
    kernel U (R ∩ cell A m w) T := by
  have hF (S : Set X) (hST : S ⊆ T) := facet_kernel U r P hP m A S
    (hST.trans (hTR.trans hRP)) (broom_subset hRb (hST.trans hTR))
    (fun x hx => hTr x (hST hx)) hIH
  have hG (S : Set X) (hST : S ⊆ T) := bottom_kernel U P hP m A S
    (hST.trans (hTR.trans hRP)) (broom_subset hRb (hST.trans hTR)) hRIH
  obtain ⟨Q, hQT, D, hDc, hDT, hDcov, hQc, hQb⟩ := prune_kernel A U hU T hF hG
  obtain ⟨L, hL⟩ := cell_bounded A m w
  obtain ⟨E, hEc, hEQ, hEcov⟩ := crown_discrete A hA Q hQc hQb L
    (fun q hq => hL q (hTc (hQT hq)))
  refine ⟨D ∪ E, cd_union hDc hEc, ?_, ?_⟩
  · intro x hx
    rcases hx with hx | hx
    · exact ⟨closure_minimal hTR hRc (hDT hx), closure_minimal hTc (cell_closed A m w) (hDT hx)⟩
    · exact ⟨hTR (hQT (hEQ hx)), hTc (hQT (hEQ hx))⟩
  · intro x hx
    by_cases hxQ : x ∈ Q
    · obtain ⟨e, he, hex⟩ := hEcov hxQ
      have heT := hQT (hEQ he)
      exact ⟨e, Or.inr he, rank_covers U r hUr m A hAm R hRb w
        (hTR heT) (hTR hx) (hTr e heT) (hTc heT) (hTc hx) (ltA_leA hex)⟩
    · exact covers_mono subset_union_left (hDcov ⟨hx, hxQ⟩)

private lemma rank_kernel (U : X → Set X) (hU : ∀ x, IsOpen (U x))
    (r : X → ℕ) (hUr : ∀ x, box x (r x) ⊆ U x)
    (n : ℕ) (P : Set X) (hP : IsClosed P)
    (hRIH : ∀ k, n < k → ∀ S, IsClosed S → S ⊆ P →
      broom (Finset.range k) S → kernel U S S)
    (m : ℕ) (A : Finset ℕ) (hAm : A ⊆ Finset.range m) (hAn : Disjoint A (Finset.range n))
    (R : Set X) (hRc : IsClosed R) (hRP : R ⊆ P) (hRb : broom (Finset.range m \ A) R) :
    kernel U R {x ∈ R | r x = m} := by
  classical
  induction A using Finset.strongInductionOn generalizing R with
  | _ A ih =>
    by_cases hA : A.Nonempty
    swap
    · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      by_cases ht : ({x ∈ R | r x = m} : Set X).Nonempty
      · obtain ⟨t, htR, htm⟩ := ht
        refine ⟨{t}, cd_singleton t, singleton_subset_iff.mpr htR, ?_⟩
        intro x hx
        refine ⟨t, rfl, hUr t ?_⟩
        rw [htm]
        intro i hi
        have heq := hRb t htR x hx.1 i (by simpa [hAe] using hi)
        exact ⟨heq.le, by rw [← heq]; exact lt_add_of_pos_right _ (rad_pos m)⟩
      · simpa only [Set.not_nonempty_iff_eq_empty.mp ht] using kernel_empty U R
    · have hnm : n < m := by
        obtain ⟨i, hi⟩ := hA
        have him := Finset.mem_range.mp (hAm hi)
        have hin : ¬ i < n := fun hin => Finset.disjoint_left.mp hAn hi (Finset.mem_range.mpr hin)
        omega
      have hIH : ∀ B ⊆ A, B.Nonempty → ∀ S, IsClosed S → S ⊆ P →
          broom (Finset.range m \ (A \ B)) S → kernel U S {x ∈ S | r x = m} := by
        intro B hBA hB S hSc hSP hSb
        have hproper : A \ B ⊂ A := by
          apply Finset.ssubset_def.mpr
          refine ⟨Finset.sdiff_subset, ?_⟩
          obtain ⟨i, hi⟩ := hB
          intro h
          exact (Finset.mem_sdiff.mp (h (hBA hi))).2 hi
        exact ih (A \ B) hproper (Finset.sdiff_subset.trans hAm)
          (hAn.mono_left Finset.sdiff_subset) S hSc hSP hSb
      have hw (w : A → ℤ) : kernel U (R ∩ cell A m w) {x ∈ R ∩ cell A m w | r x = m} := by
        apply local_rank_kernel U hU r hUr P hP m A hA hAm R hRc hRP hRb w
          {x ∈ R ∩ cell A m w | r x = m}
        · exact fun x hx => hx.1.1
        · exact fun x hx => hx.1.2
        · exact fun x hx => hx.2
        · exact hIH
        · exact hRIH m hnm
      choose D hDc hDs hDcov using hw
      refine ⟨⋃ w, D w, cell_union_cd A m D hDc (fun w x hx => (hDs w hx).2), ?_, ?_⟩
      · exact iUnion_subset (fun w x hx => (hDs w hx).1)
      · intro x hx
        exact covers_mono (subset_iUnion D (label A m x))
          (hDcov (label A m x) ⟨⟨hx.1, rfl⟩, hx.2⟩)

private lemma reverse_step (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x)
    (n : ℕ) (P : Set X) (hP : IsClosed P) (hPb : broom (Finset.range n) P)
    (hRIH : ∀ k, n < k → ∀ S, IsClosed S → S ⊆ P →
      broom (Finset.range k) S → kernel U S S) : kernel U P P := by
  classical
  choose r hr using fun x => open_box (hU x) (hxU x)
  have hchoice (m : ℕ) (d : Fin m → Set X) : ∃ D, CD D ∧
      D ⊆ P \ ⋃ i : Fin m, covers U (d i) ∧
      {x ∈ P \ ⋃ i : Fin m, covers U (d i) | r x = m} ⊆ covers U D := by
    let R := P \ ⋃ i : Fin m, covers U (d i)
    let A := Finset.range m \ Finset.range n
    have hRc : IsClosed R := hP.sdiff (isOpen_iUnion (fun i => covers_open hU (d i)))
    have hRb : broom (Finset.range m \ A) R := by
      intro x hx y hy i hi
      obtain ⟨him, hiA⟩ := Finset.mem_sdiff.mp hi
      have hin : i ∈ Finset.range n := by
        by_contra h
        exact hiA (Finset.mem_sdiff.mpr ⟨him, h⟩)
      exact hPb x hx.1 y hy.1 i hin
    exact rank_kernel U hU r hr n P hP hRIH m A Finset.sdiff_subset
      Finset.sdiff_disjoint R hRc sdiff_subset hRb
  choose step hsc hss hscov using hchoice
  let D := historySeq step
  have hD (m : ℕ) : D m = step m (fun i => D i) := historySeq.eq_def step m
  have hDc (m : ℕ) : CD (D m) := by rw [hD]; exact hsc _ _
  have hDs (m : ℕ) : D m ⊆ P \ ⋃ i : Fin m, covers U (D i) := by
    rw [hD m]; exact hss _ _
  have hDcov (m : ℕ) : {x ∈ P \ ⋃ i : Fin m, covers U (D i) | r x = m} ⊆ covers U (D m) := by
    rw [hD m]; exact hscov _ _
  let E := ⋃ m, D m
  have hEP : E ⊆ P := iUnion_subset (fun m x hx => (hDs m hx).1)
  have hEc : P ⊆ covers U E := by
    intro x hx
    by_cases hxold : x ∈ ⋃ i : Fin (r x), covers U (D i)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxold
      exact covers_mono (subset_iUnion D i) hi
    · exact covers_mono (subset_iUnion D (r x)) (hDcov (r x) ⟨⟨hx, hxold⟩, rfl⟩)
  refine ⟨E, ?_, hEP, hEc⟩
  apply cd_of_seq
  intro f x hf hfE hfne
  have hxP : x ∈ P := hP.mem_of_tendsto hf (Eventually.of_forall (fun j => hEP (hfE j)))
  obtain ⟨d, hdE, hxd⟩ := hEc hxP
  obtain ⟨m, hdm⟩ := mem_iUnion.mp hdE
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually ((hU d).mem_nhds hxd))
  let F := ⋃ i : Fin (m + 1), D i
  have hFc : CD F := cd_iUnion_finite _ (fun i => hDc i)
  apply cd_no_seq hFc (hf.comp (strictMono_id.const_add N).tendsto_atTop)
    (fun j => ?_) (fun j => hfne (N + j))
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hfE (N + j))
  have hkm : k ≤ m := by
    by_contra! hmk
    exact (hDs k hk).2 (mem_iUnion.mpr ⟨⟨m, hmk⟩, d, hdm, hN _ (Nat.le_add_right N j)⟩)
  exact mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hkm⟩, hk⟩

private lemma reverse_induction (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) :
    kernel U univ univ := by
  classical
  by_contra hbad
  let Bad := {b : ℕ × Set X // IsClosed b.2 ∧ broom (Finset.range b.1) b.2 ∧ ¬kernel U b.2 b.2}
  have hex (b : Bad) : ∃ c : Bad, b.val.1 < c.val.1 ∧ c.val.2 ⊆ b.val.2 := by
    by_contra! hn
    apply b.property.2.2
    apply reverse_step U hU hxU b.val.1 b.val.2 b.property.1 b.property.2.1
    intro m hbm R hRc hRP hRb
    by_contra hR
    let c : Bad := ⟨(m, R), hRc, hRb, hR⟩
    exact hn c hbm hRP
  choose next hnlt hnsub using hex
  let b₀ : Bad := ⟨(0, univ), isClosed_univ, by simp [broom, eqA], hbad⟩
  let b : ℕ → Bad := fun j => next^[j] b₀
  have hbs (j : ℕ) : b (j + 1) = next (b j) := Function.iterate_succ_apply' _ _ _
  let n : ℕ → ℕ := fun j => (b j).val.1
  let P : ℕ → Set X := fun j => (b j).val.2
  have hn : StrictMono n := by
    apply strictMono_nat_of_lt_succ
    intro j
    change (b j).val.1 < (b (j + 1)).val.1
    rw [hbs]
    exact hnlt (b j)
  have hP : Antitone P := by
    apply antitone_nat_of_succ_le
    intro j
    change (b (j + 1)).val.2 ⊆ (b j).val.2
    rw [hbs]
    exact hnsub (b j)
  have hPn (j : ℕ) : (P j).Nonempty := by
    by_contra he
    have heq : P j = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    apply (b j).property.2.2
    change kernel U (P j) (P j)
    rw [heq]
    exact kernel_empty U ∅
  choose p hp using hPn
  let x : X := fun i => p (i + 1) i
  have hcoord (j : ℕ) (y : X) (hy : y ∈ P j) (i : ℕ) (hij : i < n j) : y i = x i := by
    let k := max j (i + 1)
    have hkPj := hP (le_max_left j (i + 1)) (hp k)
    have hkPi := hP (le_max_right j (i + 1)) (hp k)
    have hi : i < n (i + 1) := (Nat.lt_succ_self i).trans_le (hn.id_le (i + 1))
    exact ((b j).property.2.1 y hy (p k) hkPj i (Finset.mem_range.mpr hij)).trans
      ((b (i + 1)).property.2.1 (p k) hkPi (p (i + 1)) (hp _) i (Finset.mem_range.mpr hi))
  have hxt (j : ℕ) : Tendsto (fun k => p (j + k)) atTop (𝓝 x) := by
    apply (box_basis x).tendsto_right_iff.mpr
    intro m _
    refine eventually_atTop.mpr ⟨m, fun k hk i hi => ?_⟩
    have him : i < n (j + k) := hi.trans_le (hk.trans ((Nat.le_add_left k j).trans (hn.id_le _)))
    rw [hcoord _ _ (hp _) i him]
    exact ⟨le_rfl, lt_add_of_pos_right _ (rad_pos m)⟩
  have hxP (j : ℕ) : x ∈ P j := (b j).property.1.mem_of_tendsto (hxt j)
    (Eventually.of_forall (fun k => hP (Nat.le_add_right j k) (hp (j + k))))
  obtain ⟨m, hm⟩ := open_box (hU x) (hxU x)
  apply (b m).property.2.2
  refine ⟨{x}, cd_singleton x, singleton_subset_iff.mpr (hxP m), ?_⟩
  intro y hy
  refine ⟨x, rfl, hm (fun i hi => ?_)⟩
  rw [hcoord m y hy i (hi.trans_le (hn.id_le m))]
  exact ⟨le_rfl, lt_add_of_pos_right _ (rad_pos m)⟩

/-- The countable product of the real lower-limit topology is a D-space
(Patrakeev's Theorem 2.4). -/
public theorem isDSpace_nat_fun_lower_inf_upperSet :
    (@Pi.topologicalSpace ℕ (fun _ => ℝ) (fun _ => Topology.lower ℝ ⊓ Topology.upperSet ℝ)).IsDSpace := by
  intro U hU
  obtain ⟨D, hD, _, hcover⟩ :=
    reverse_induction U (fun x => (hU x).1) (fun x => (hU x).2)
  exact ⟨D, hD.1, hD.2, fun x => hcover (Set.mem_univ x)⟩

end

end TopologicalSpace
