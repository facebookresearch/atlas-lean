/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-!
# Sets that capture the ranges of periodic functions

A periodic function factors through the circle of residues modulo its period. Sampling every
residue therefore captures every value. Sampling a dense set of residues captures every value
up to closure, provided the function is continuous. Distance to a single residue detects the
necessity of each condition.
-/

public section

open Set Function Topology

namespace Real

private abbrev phase (P : ℝ) (x : ℝ) : AddCircle P := x

private lemma distance_test (P : ℝ) (q : AddCircle P) :
    Continuous (fun x : ℝ ↦ dist q (phase P x)) ∧ Periodic (fun x : ℝ ↦ dist q (phase P x)) P :=
  ⟨continuous_const.dist (AddCircle.continuous_mk' P), fun x ↦ congrArg (dist q)
    (AddCircle.coe_add_period P x)⟩

/-- **Sampling the entire range of every continuous periodic function.**
Fix a period $P>0$ and a set $S\subseteq\mathbb R$. The image $f(S)$ equals the full range of
$f$ for every continuous real-valued $P$-periodic function exactly when the image of $S$
modulo $P$ is the entire circle $\mathbb R/P\mathbb Z$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.3, Exercise 3.3.8, p. 136,
https://www.jirka.org/ra/, poses attainment of extrema for a continuous periodic function.
The universal sampling criterion is derived here. -/
theorem periodic_image_eq_range_iff {P : ℝ} (hP : 0 < P) (S : Set ℝ) :
    (∀ f : ℝ → ℝ, Continuous f → Periodic f P → f '' S = range f) ↔
      (fun x : ℝ ↦ (x : AddCircle P)) '' S = univ := by
  have : Fact (0 < P) := ⟨hP⟩
  constructor
  · intro h
    apply eq_univ_of_forall
    intro q
    let f (x : ℝ) := dist q (phase P x)
    obtain ⟨t, ht⟩ := (QuotientAddGroup.mk_surjective : Surjective (phase P)) q
    have hz : 0 ∈ range f := ⟨t, by simp [f, ht]⟩
    obtain ⟨s, hs, he⟩ := (h f (distance_test P q).1 (distance_test P q).2) ▸ hz
    exact ⟨s, hs, (dist_eq_zero.mp he).symm⟩
  · intro h f _ hf
    apply Subset.antisymm (image_subset_range ..)
    rintro _ ⟨x, rfl⟩
    obtain ⟨s, hs, he⟩ := eq_univ_iff_forall.mp h (phase P x)
    exact ⟨s, hs, (hf.lift_coe s).symm.trans ((congrArg hf.lift he).trans (hf.lift_coe x))⟩

/-- **Approximating the range of every continuous periodic function.**
Let $P>0$ and $S\subseteq\mathbb R$. The equality $\overline{f(S)}=f(\mathbb R)$ holds
for every continuous real-valued $P$-periodic function $f$ if and only if the residues of $S$
are dense in the circle $\mathbb R/P\mathbb Z$.

Source: The compact range used in the proof concerns the periodic extrema exercise in Jiří
Lebl, *Basic Analysis I*, v6.3, §3.3, Exercise 3.3.8, p. 136, https://www.jirka.org/ra/.
The dense sampling equivalence is derived here. -/
theorem periodic_image_closure_eq_range_iff {P : ℝ} (hP : 0 < P) (S : Set ℝ) :
    (∀ f : ℝ → ℝ, Continuous f → Periodic f P → closure (f '' S) = range f) ↔
      Dense ((fun x : ℝ ↦ (x : AddCircle P)) '' S) := by
  have : Fact (0 < P) := ⟨hP⟩
  constructor
  · intro h q
    let f (x : ℝ) := dist q (phase P x)
    obtain ⟨t, ht⟩ := (QuotientAddGroup.mk_surjective : Surjective (phase P)) q
    have hz : 0 ∈ closure (f '' S) := by
      rw [h f (distance_test P q).1 (distance_test P q).2]
      exact ⟨t, by simp [f, ht]⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := Metric.mem_closure_iff.mp hz ε hε
    exact ⟨_, ⟨x, hx, rfl⟩, by simpa [Real.dist_eq, f, abs_of_nonneg dist_nonneg] using he⟩
  · intro hd f hcont hf
    have hF : Continuous hf.lift := continuous_coinduced_dom.mpr hcont
    refine Subset.antisymm (closure_minimal (image_subset_range ..)
      (hf.compact_of_continuous hP.ne' hcont).isClosed) ?_
    rintro _ ⟨x, rfl⟩
    have he := hF.continuousOn.image_closure (mem_image_of_mem hf.lift (hd (phase P x)))
    simpa only [image_image, hf.lift_coe] using he

private theorem full_closed_window {P a b : ℝ} (hP : 0 < P) :
    (phase P '' Icc a b = univ) ↔ a + P ≤ b := by
  have : Fact (0 < P) := ⟨hP⟩
  constructor
  · intro h
    by_contra! hshort
    obtain ⟨y, hy, hy'⟩ := exists_between (max_lt (show a < a + P by linarith) hshort)
    obtain ⟨x, hx, he⟩ := eq_univ_iff_forall.mp h (phase P y)
    have hxy := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := P) (a := a)
      (show x ∈ Ico a (a + P) from ⟨hx.1, hx.2.trans_lt hshort⟩)
      (show y ∈ Ico a (a + P) from ⟨(le_max_left a b).trans hy.le, hy'⟩)).mp he
    linarith [(le_max_right a b).trans_lt hy, hx.2]
  · intro h
    exact eq_top_mono (image_mono (Icc_subset_Icc_right h)) (AddCircle.coe_image_Icc_eq P a)

/-- **Sharp window lengths for sampling periodic ranges.**
Let $P>0$ and $a,b\in\mathbb R$. Sampling on $[a,b]$ captures the full range of every
continuous real-valued $P$-periodic function if and only if $b-a\ge P$. Sampling on $(a,b)$
captures all the ranges exactly if and only if $b-a>P$, and captures them up to closure if
and only if $b-a\ge P$. Thus a window of exactly one period distinguishes the two tests.

Source: Derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §3.3, Exercise 3.3.8, p. 136,
https://www.jirka.org/ra/, asks for the extrema on the whole line, not for sampling thresholds. -/
theorem periodic_sampling_window_iff {P : ℝ} (hP : 0 < P) (a b : ℝ) :
    ((∀ f : ℝ → ℝ, Continuous f → Periodic f P → f '' Icc a b = range f) ↔ P ≤ b - a) ∧
    ((∀ f : ℝ → ℝ, Continuous f → Periodic f P → f '' Ioo a b = range f) ↔ P < b - a) ∧
    ((∀ f : ℝ → ℝ, Continuous f → Periodic f P → closure (f '' Ioo a b) = range f) ↔
      P ≤ b - a) := by
  have : Fact (0 < P) := ⟨hP⟩
  rw [periodic_image_eq_range_iff hP, periodic_image_eq_range_iff hP,
    periodic_image_closure_eq_range_iff hP]
  change (phase P '' Icc a b = univ ↔ _) ∧ (phase P '' Ioo a b = univ ↔ _) ∧
    (Dense (phase P '' Ioo a b) ↔ _)
  have hclosed := full_closed_window (a := a) (b := b) hP
  have hπ : Continuous (phase P) := AddCircle.continuous_mk' P
  constructor
  · rw [hclosed]; constructor <;> intro h <;> linarith
  constructor
  · constructor
    · intro h
      by_contra! hs
      obtain ⟨x, hx, he⟩ := eq_univ_iff_forall.mp h (phase P a)
      have hxa := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := P) (a := a)
        (show x ∈ Ico a (a + P) from ⟨hx.1.le, by linarith [hx.2]⟩)
        (left_mem_Ico.mpr (show a < a + P by linarith))).mp he
      exact hx.1.ne' hxa
    · intro h
      obtain ⟨t, hat, htb⟩ := exists_between (show a < b - P by linarith)
      have hs : Ico t (t + P) ⊆ Ioo a b := fun x hx ↦ ⟨hat.trans_le hx.1, by linarith [hx.2]⟩
      exact eq_top_mono (image_mono hs) (AddCircle.coe_image_Ico_eq P t)
  · constructor
    · intro hd
      have hclosed' := (isCompact_Icc.image hπ (s := Icc a b)).isClosed
      have hsub := closure_minimal (image_mono (Ioo_subset_Icc_self (a := a) (b := b))
        (f := phase P)) hclosed'
      rw [hd.closure_eq] at hsub
      have he := hclosed.mp (eq_top_iff.mpr hsub)
      linarith
    · intro h
      have hab : a < b := by linarith
      have he := hclosed.mpr (show a + P ≤ b by linarith)
      have hs := hπ.continuousOn.image_closure (s := Ioo a b)
      rw [closure_Ioo hab.ne, he] at hs
      exact fun y ↦ hs (mem_univ y)

end Real
