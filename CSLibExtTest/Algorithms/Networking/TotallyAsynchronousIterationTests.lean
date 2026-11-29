/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Networking.TotallyAsynchronousIteration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tests for the totally asynchronous iteration model

In a two-node example, node 0 starts computing at times 1, 7, … and sends at 3, 9, …;
node 1 computes at 3, 9, … and sends at 1, 7, …. Both nodes receive while computing.
One computation must use the old remote estimate, and one transmission must use a local
estimate just committed at its start. We also check a missing link and an unscheduled write.
-/

namespace Cslib.Algorithms.Networking.AsynchronousIteration.Tests

open Filter Set
open scoped NNReal Topology

private def periodic (a b : ℕ) : Set (ℝ≥0 × ℝ≥0) :=
  {p | ∃ k : ℕ, p = (↑(6 * k + a : ℕ), ↑(6 * k + b : ℕ))}

private def writes (j m : Fin 2) : Set (ℝ≥0 × ℝ≥0) :=
  if j = m then (if j = 0 then periodic 1 3 else periodic 3 5)
  else (if m = 0 then periodic 3 4 else periodic 1 2)

private noncomputable def trace (t : ℝ≥0) (j i : Fin 2) : EReal :=
  if j = 0 then
    (if i = 0 then (if 9 ≤ t then ⊤ else ⊥) else (if 2 ≤ t then ⊤ else ⊥))
  else (if i = 0 then (if 4 ≤ t ∧ t < 10 then ⊥ else ⊤) else ⊤)

private noncomputable def update : (↑(univ : Set (Fin 2 → EReal))) → ↑(univ : Set (Fin 2 → EReal)) :=
  fun v ↦ ⟨fun i ↦ if i = 0 then v.val 1 else ⊤, mem_univ _⟩

private theorem periodic_pos {a b : ℕ} (hab : a < b) {p : ℝ≥0 × ℝ≥0}
    (hp : p ∈ periodic a b) : p.1 < p.2 := by
  obtain ⟨k, rfl⟩ := hp
  change (↑(6 * k + a : ℕ) : ℝ≥0) < ↑(6 * k + b : ℕ)
  exact_mod_cast Nat.add_lt_add_left hab (6 * k)

private theorem separated {a b c d k l : ℕ} (hbc : b ≤ 6 + c) (hda : d ≤ 6 + a)
    (hsame : k = l → b ≤ c ∨ d ≤ a) :
    (↑(6 * k + b : ℕ) : ℝ≥0) ≤ ↑(6 * l + c : ℕ) ∨
      (↑(6 * l + d : ℕ) : ℝ≥0) ≤ ↑(6 * k + a : ℕ) := by
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · left
    exact_mod_cast (show 6 * k + b ≤ 6 * l + c by omega)
  · rcases hsame rfl with h | h
    · left
      exact_mod_cast Nat.add_le_add_left h (6 * k)
    · right
      exact_mod_cast Nat.add_le_add_left h (6 * k)
  · right
    exact_mod_cast (show 6 * l + d ≤ 6 * k + a by omega)

private theorem periodic_pairwise {a b : ℕ} (hba : b ≤ 6 + a) :
    (periodic a b).Pairwise fun p q ↦ p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
  rintro p ⟨k, rfl⟩ q ⟨l, rfl⟩ hne
  exact separated hba hba fun h ↦ (hne (h ▸ rfl)).elim

private theorem cutoff_iff {S : Set (ℝ≥0 × ℝ≥0)} {s t u v : ℝ≥0} (hst : s ≤ t)
    (h : Disjoint (Ioc s t) (Prod.snd '' S)) (huv : (u, v) ∈ S) : v ≤ t ↔ v ≤ s := by
  refine ⟨fun ht ↦ le_of_not_gt fun hs ↦ ?_, fun hs ↦ hs.trans hst⟩
  exact Set.disjoint_left.mp h ⟨hs, ht⟩ (mem_image_of_mem Prod.snd huv)

-- A threshold test is locally stable unless we approach its exact boundary from below.
private theorem eventually_cutoff {S : Set ℝ≥0} {v t : ℝ≥0} (h : v = t → S ⊆ Ici t) :
    ∀ᶠ u in 𝓝[S] t, v ≤ u ↔ v ≤ t := by
  rcases lt_trichotomy v t with hlt | rfl | hgt
  · filter_upwards [(eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds] with u hu
    exact iff_of_true hu.le hlt.le
  · filter_upwards [self_mem_nhdsWithin (s := S)] with u hu
    exact iff_of_true (h rfl hu) le_rfl
  · filter_upwards [(eventually_lt_nhds hgt).filter_mono nhdsWithin_le_nhds] with u hu
    exact iff_of_false hu.not_ge hgt.not_ge

private def changingWrites (j i : Fin 2) : Set (ℝ≥0 × ℝ≥0) :=
  {p ∈ writes j i | trace p.1 j i ≠ trace p.2 j i}

private theorem change₉ : (7, 9) ∈ changingWrites 0 0 :=
  ⟨⟨1, by norm_num⟩, by norm_num [trace]⟩

private theorem change₂ : (1, 2) ∈ changingWrites 0 1 :=
  ⟨⟨0, by norm_num⟩, by norm_num [trace]⟩

private theorem change₄ : (3, 4) ∈ changingWrites 1 0 :=
  ⟨⟨0, by norm_num⟩, by norm_num [trace]⟩

private theorem change₁₀ : (9, 10) ∈ changingWrites 1 0 :=
  ⟨⟨1, by norm_num⟩, by norm_num [trace]⟩

private theorem trace_continuousWithinAt {S : Set ℝ≥0} {t : ℝ≥0} {j i : Fin 2}
    (h : t ∈ Prod.snd '' changingWrites j i → S ⊆ Ici t) :
    ContinuousWithinAt (fun u ↦ trace u j i) S t := by
  refine (continuousWithinAt_const (b := trace t j i)).congr_of_eventuallyEq ?_ rfl
  fin_cases j <;> fin_cases i
  · filter_upwards [eventually_cutoff (v := 9) (fun hv ↦ h (hv ▸ mem_image_of_mem Prod.snd change₉))]
      with u hu
    simp [trace, hu]
  · filter_upwards [eventually_cutoff (v := 2) (fun hv ↦ h (hv ▸ mem_image_of_mem Prod.snd change₂))]
      with u hu
    simp [trace, hu]
  · filter_upwards [eventually_cutoff (v := 4) (fun hv ↦ h (hv ▸ mem_image_of_mem Prod.snd change₄)),
      eventually_cutoff (v := 10) (fun hv ↦ h (hv ▸ mem_image_of_mem Prod.snd change₁₀))] with u h₄ h₁₀
    simp [trace, h₄, ← not_le, h₁₀]
  · simp [trace]

private theorem writes_pos (j i : Fin 2) (p : ℝ≥0 × ℝ≥0) (hp : p ∈ writes j i) :
    p.1 < p.2 := by
  fin_cases j <;> fin_cases i <;> exact periodic_pos (by decide) hp

private theorem writes_separated (j i : Fin 2) :
    (writes j i).Pairwise fun p q ↦ p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
  fin_cases j <;> fin_cases i <;> exact periodic_pairwise (by decide)

private noncomputable def stepAt (c u : ℝ≥0) : ℝ := if c ≤ u then 1 else 0

-- A single scheduled threshold contributes exactly its scalar step across a window.
private theorem hasSum_stepAt {W : Set (ℝ≥0 × ℝ≥0)} {q : ℝ≥0 × ℝ≥0} (hq : q ∈ W)
    (hpos : ∀ p ∈ W, p.1 < p.2)
    (hsep : W.Pairwise fun p r ↦ p.2 ≤ r.1 ∨ r.2 ≤ p.1)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasSum (fun p : {p // p ∈ W ∧ p.2 ∈ Ioc s t} ↦
      stepAt q.2 p.val.2 - stepAt q.2 p.val.1) (stepAt q.2 t - stepAt q.2 s) := by
  have hzero (p : ℝ≥0 × ℝ≥0) (hp : p ∈ W) (hne : p ≠ q) :
      stepAt q.2 p.2 - stepAt q.2 p.1 = 0 := by
    rcases hsep hp hq hne with hpq | hqp
    · have hlt := hpq.trans_lt (hpos _ hq)
      simp [stepAt, hlt.not_ge, ((hpos _ hp).trans hlt).not_ge]
    · simp [stepAt, hqp, hqp.trans (hpos _ hp).le]
  by_cases hw : q.2 ∈ Ioc s t
  · let k : {p // p ∈ W ∧ p.2 ∈ Ioc s t} := ⟨q, hq, hw⟩
    have h := hasSum_single (f := fun p : {p // p ∈ W ∧ p.2 ∈ Ioc s t} ↦
      stepAt q.2 p.val.2 - stepAt q.2 p.val.1) k
      (fun p hp ↦ hzero _ p.prop.1 (fun eq ↦ hp (Subtype.ext eq)))
    simpa [k, stepAt, hw.1.not_ge, hw.2, (hpos _ hq).not_ge] using h
  · have heq : q.2 ≤ t ↔ q.2 ≤ s :=
      ⟨fun ht ↦ le_of_not_gt fun hs ↦ hw ⟨hs, ht⟩, fun hs ↦ hs.trans hst⟩
    have hz (p : {p // p ∈ W ∧ p.2 ∈ Ioc s t}) :
        stepAt q.2 p.val.2 - stepAt q.2 p.val.1 = 0 :=
      hzero _ p.prop.1 (fun e ↦ hw (e ▸ p.prop.2))
    have hvalue : stepAt q.2 t - stepAt q.2 s = 0 := by simp [stepAt, heq]
    have hz' : (fun p : {p // p ∈ W ∧ p.2 ∈ Ioc s t} ↦
        stepAt q.2 p.val.2 - stepAt q.2 p.val.1) = fun _ ↦ 0 := funext hz
    rw [hz', hvalue]
    exact hasSum_zero

private noncomputable def clip (lo hi : ℝ) (v : EReal) : ℝ :=
  (max (lo : EReal) (min (hi : EReal) v)).toReal

private theorem trace_hasSum (lo hi : ℝ) {s t : ℝ≥0} (hst : s ≤ t) (j i : Fin 2) :
    HasSum (fun p : {p // p ∈ writes j i ∧ p.2 ∈ Ioc s t} ↦
      clip lo hi (trace p.val.2 j i) - clip lo hi (trace p.val.1 j i))
      (clip lo hi (trace t j i) - clip lo hi (trace s j i)) := by
  let low := clip lo hi ⊥
  let high := clip lo hi ⊤
  let d := high - low
  fin_cases j <;> fin_cases i
  · have hexp (u : ℝ≥0) : clip lo hi (trace u 0 0) = low + d * stepAt 9 u := by
      by_cases hu : 9 ≤ u <;> simp [trace, stepAt, hu, d, low, high]
    have h := (hasSum_stepAt change₉.1 (writes_pos 0 0) (writes_separated 0 0) hst).mul_left d
    change HasSum (fun p : {p // p ∈ writes 0 0 ∧ p.2 ∈ Ioc s t} ↦
      clip lo hi (trace p.val.2 0 0) - clip lo hi (trace p.val.1 0 0))
      (clip lo hi (trace t 0 0) - clip lo hi (trace s 0 0))
    simpa only [hexp, add_sub_add_left_eq_sub, ← mul_sub] using h
  · have hexp (u : ℝ≥0) : clip lo hi (trace u 0 1) = low + d * stepAt 2 u := by
      by_cases hu : 2 ≤ u <;> simp [trace, stepAt, hu, d, low, high]
    have h := (hasSum_stepAt change₂.1 (writes_pos 0 1) (writes_separated 0 1) hst).mul_left d
    change HasSum (fun p : {p // p ∈ writes 0 1 ∧ p.2 ∈ Ioc s t} ↦
      clip lo hi (trace p.val.2 0 1) - clip lo hi (trace p.val.1 0 1))
      (clip lo hi (trace t 0 1) - clip lo hi (trace s 0 1))
    simpa only [hexp, add_sub_add_left_eq_sub, ← mul_sub] using h
  · have hexp (u : ℝ≥0) : clip lo hi (trace u 1 0) = high - d * stepAt 4 u + d * stepAt 10 u := by
      by_cases h₄ : 4 ≤ u <;> by_cases h₁₀ : 10 ≤ u
      · simp [trace, stepAt, h₄, h₁₀, not_lt.mpr h₁₀, high]
      · simp [trace, stepAt, h₄, h₁₀, lt_of_not_ge h₁₀, d, low, high]
      · exact (h₄ ((by norm_num : (4 : ℝ≥0) ≤ 10).trans h₁₀)).elim
      · simp [trace, stepAt, h₄, h₁₀, high]
    have h₄ := (hasSum_stepAt change₄.1 (writes_pos 1 0) (writes_separated 1 0) hst).mul_left d
    have h₁₀ := (hasSum_stepAt change₁₀.1 (writes_pos 1 0) (writes_separated 1 0) hst).mul_left d
    have heq (a b : ℝ≥0) :
        clip lo hi (trace a 1 0) - clip lo hi (trace b 1 0) =
          d * (stepAt 10 a - stepAt 10 b) - d * (stepAt 4 a - stepAt 4 b) := by
      simp only [hexp]
      ring
    change HasSum (fun p : {p // p ∈ writes 1 0 ∧ p.2 ∈ Ioc s t} ↦
      clip lo hi (trace p.val.2 1 0) - clip lo hi (trace p.val.1 1 0))
      (clip lo hi (trace t 1 0) - clip lo hi (trace s 1 0))
    simpa only [heq] using h₁₀.sub h₄
  · simp [trace]

private theorem validTrace : IsAbsolutelySummableAsynchronousRun id univ update trace writes := by
  apply isAbsolutelySummableAsynchronousRun_iff.mpr
  refine ⟨writes_pos, writes_separated, ?_, ?_, ?_, ?_, ?_⟩
  · intro j m h p hp q hq
    fin_cases j <;> fin_cases m
    · exact (h rfl).elim
    · obtain ⟨k, rfl⟩ := hp
      obtain ⟨l, rfl⟩ := hq
      exact separated (by decide) (by decide) (fun _ ↦ Or.inl (by decide))
    · obtain ⟨k, rfl⟩ := hp
      obtain ⟨l, rfl⟩ := hq
      exact separated (by decide) (by decide) (fun _ ↦ Or.inr (by decide))
    · exact (h rfl).elim
  · intro j s t h
    refine ⟨mem_univ _, fun i hi ↦ ?_⟩
    change i = j at hi
    subst i
    fin_cases j
    · obtain ⟨k, hk⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      have hcut : 9 ≤ (↑(6 * k + 3 : ℕ) : ℝ≥0) ↔ 2 ≤ (↑(6 * k + 1 : ℕ) : ℝ≥0) := by
        norm_cast
        omega
      push_cast at hcut
      simp [trace, update, hcut]
    · simp [trace, update]
  · intro j m s t hne h i hi
    change i = m at hi
    subst i
    fin_cases j <;> fin_cases m
    · exact (hne rfl).elim
    · obtain ⟨k, hk⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      simp [trace]
    · obtain ⟨k, hk⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      have hcut : (↑(6 * k + 4 : ℕ) : ℝ≥0) < 10 ↔ ¬ (9 : ℝ≥0) ≤ ↑(6 * k + 3 : ℕ) := by
        norm_cast
        omega
      push_cast at hcut
      by_cases hk' : (9 : ℝ≥0) ≤ 6 * (k : ℝ≥0) + 3 <;> simp [trace, hcut, hk']
    · exact (hne rfl).elim
  · intro j i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s t hst h
      fin_cases j <;> fin_cases i
      · have h9 := cutoff_iff hst h change₉
        simp [trace, h9]
      · have h2 := cutoff_iff hst h change₂
        simp [trace, h2]
      · have h4 := cutoff_iff hst h change₄
        have h10 := cutoff_iff hst h change₁₀
        simp [trace, h4, ← not_le, h10]
      · simp [trace]
    · intro t
      exact trace_continuousWithinAt (fun _ ↦ subset_rfl)
    · intro t ht
      exact trace_continuousWithinAt (fun hw ↦ (ht hw).elim)
    · intro lo hi _ s t hst
      exact trace_hasSum lo hi hst j i
  · intro m a
    obtain ⟨k, hk⟩ := exists_nat_gt a
    have hstart (c : ℕ) : a ≤ ↑(6 * k + c : ℕ) :=
      hk.le.trans (by exact_mod_cast (show k ≤ 6 * k + c by omega))
    have hend {d : ℕ} (hd : d ≤ 5) : (↑(6 * k + d : ℕ) : ℝ≥0) ≤ ↑(6 * k + 5 : ℕ) := by
      exact_mod_cast Nat.add_le_add_left hd (6 * k)
    refine ⟨↑(6 * k + 5 : ℕ), hk.trans_le ?_, fun j ↦ ?_⟩
    · exact_mod_cast (show k ≤ 6 * k + 5 by omega)
    · fin_cases j <;> fin_cases m
      · exact ⟨_, ⟨k, rfl⟩, hstart 1, hend (by decide : 3 ≤ 5)⟩
      · exact ⟨_, ⟨k, rfl⟩, hstart 1, hend (by decide : 2 ≤ 5)⟩
      · exact ⟨_, ⟨k, rfl⟩, hstart 3, hend (by decide : 4 ≤ 5)⟩
      · exact ⟨_, ⟨k, rfl⟩, hstart 3, hend (by decide : 5 ≤ 5)⟩

-- Independent values: the message arriving at time 2 changes the input, but the
-- computation finishing at 3 still uses the input from time 1.
example : trace 1 0 1 = ⊥ ∧ trace 2 0 1 = ⊤ ∧ trace 3 0 0 = ⊥ ∧ trace 9 0 0 = ⊤ := by
  norm_num [trace]

-- The remote estimate is stale at time 9. The send starting at 9 reads the new
-- value at that endpoint and does not install it remotely until time 10.
example : trace 9 1 0 = ⊥ ∧ trace 9 0 0 = ⊤ ∧ trace 10 1 0 = ⊤ := by
  norm_num [trace]

-- No-dropout requires activity on every link, not just perpetual local computation.
example : ¬ IsAbsolutelySummableAsynchronousRun id univ update trace
    (fun j m ↦ if j = 1 ∧ m = 0 then ∅ else writes j m) := by
  intro h
  obtain ⟨t, ht, _⟩ := h.update_times_unbounded 1 0 0
  simp at ht

-- Moving the change at time 2 earlier would write a remote buffer without any arrival.
example : ¬ IsAbsolutelySummableAsynchronousRun id univ update
    (fun t j i ↦ if t = 1 ∧ j = 0 ∧ i = 1 then ⊤ else trace t j i) writes := by
  intro h
  obtain ⟨_, _, _, _, _, hstable, _⟩ := isAbsolutelySummableAsynchronousRun_iff.mp h
  have hgap : Disjoint (Ioc (0 : ℝ≥0) 1) (Prod.snd '' writes 0 1) := by
    rw [Set.disjoint_left]
    rintro _ hu ⟨p, ⟨k, rfl⟩, rfl⟩
    have hnot : ¬ (↑(6 * k + 2 : ℕ) : ℝ≥0) ≤ 1 := by
      exact_mod_cast (show ¬ 6 * k + 2 ≤ 1 by omega)
    exact hnot hu.2
  have heq := (hstable 0 1).1 0 1 (by norm_num) (hgap.mono_right (image_mono fun _ hp ↦ hp.1))
  norm_num [trace] at heq

-- A different mapping cannot declare the first computation's output to be the new remote
-- estimate. The computation takes its snapshot at time 1, not at time 3.
example : ¬ IsAbsolutelySummableAsynchronousRun id univ
    (fun _ ↦ ⟨fun _ ↦ (⊤ : EReal), mem_univ _⟩) trace writes := by
  intro h
  obtain ⟨_, _, _, hcompute, _, _, _⟩ := isAbsolutelySummableAsynchronousRun_iff.mp h
  obtain ⟨_, heq⟩ := hcompute 0 1 3 (show (1, 3) ∈ writes 0 0 from ⟨0, by norm_num⟩)
  have hbad := heq 0 rfl
  norm_num [trace] at hbad

-- A receiver cannot keep its initial value when a completed transmission delivers another.
example : ¬ IsAbsolutelySummableAsynchronousRun id univ update
    (fun t j i ↦ if j = 1 ∧ i = 0 then ⊤ else trace t j i) writes := by
  intro h
  obtain ⟨_, _, _, _, hreceive, _, _⟩ := isAbsolutelySummableAsynchronousRun_iff.mp h
  have hbad := hreceive 1 0 3 4 (by decide) (show (3, 4) ∈ writes 1 0 from ⟨0, by norm_num⟩) 0 rfl
  norm_num [trace] at hbad

-- A direct cutoff calculation for the periodic link: all arrivals at or after 10
-- sample at or after 9.
example : ∀ p ∈ writes 1 0, 10 ≤ p.2 → 9 ≤ p.1 := by
  rintro _ ⟨k, rfl⟩ hk
  simp only at hk ⊢
  norm_cast at hk ⊢
  omega

-- Client: there is exactly one sample for the arrival at 10.
example : ∃! s, (s, 10) ∈ writes 1 0 :=
  validTrace.existsUnique_input_time (mem_image_of_mem Prod.snd (show (9, 10) ∈ writes 1 0 from
    ⟨1, by norm_num⟩))

-- Computations at [k/(k+1), (k+1)/(k+2)] accumulate below 1. The tail starts
-- at 1 and computes at [1, 2], [2, 3], ...; none of these writes finishes at 1.
private noncomputable def preTime (k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (k + 1)

private def accumulatingWrites (_ _ : Fin 1) : Set (ℝ≥0 × ℝ≥0) :=
  {p | (∃ k, p = (preTime k, preTime (k + 1))) ∨
    ∃ k : ℕ, p = (↑(k + 1 : ℕ), ↑(k + 2 : ℕ))}

private theorem preTime_lt_one (k : ℕ) : preTime k < 1 := by
  apply (div_lt_iff₀ (by positivity : 0 < (k : ℝ≥0) + 1)).2
  simp

private theorem preTime_strictMono : StrictMono preTime := by
  intro k l h
  have h' : (k : ℝ≥0) < l := by exact_mod_cast h
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  simpa [mul_add, mul_comm] using add_lt_add_left h' ((k : ℝ≥0) * l)

private theorem exists_lt_preTime {s : ℝ≥0} (hs : s < 1) : ∃ k, s < preTime (k + 1) := by
  have hs' : (s : ℝ) < 1 := by exact_mod_cast hs
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - (s : ℝ)))
  have hk' := (div_lt_iff₀ (sub_pos.mpr hs')).1 hk
  have hdiv : (s : ℝ) < (k : ℝ) / (k + 1) := by
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith
  have hpre : s < preTime k := by
    exact NNReal.coe_lt_coe.mp (by simpa [preTime] using hdiv)
  exact ⟨k, hpre.trans (preTime_strictMono (Nat.lt_succ_self k))⟩

private theorem accumulatingWrites_no_one : (1 : ℝ≥0) ∉ Prod.snd '' accumulatingWrites 0 0 := by
  rintro ⟨p, (⟨k, rfl⟩ | ⟨k, rfl⟩), hp⟩
  · exact (preTime_lt_one (k + 1)).ne hp
  · have hk : (1 : ℝ≥0) < ↑(k + 2 : ℕ) := by exact_mod_cast (show 1 < k + 2 by omega)
    exact hk.ne' hp

private noncomputable def jumpTrace (t : ℝ≥0) (_ _ : Fin 1) : EReal :=
  if 1 ≤ t then ⊤ else ⊥

-- The old hold condition sees no violation: every interval crossing 1 contains an
-- earlier completion, even though the buffer is still unchanged at that completion.
example (s t : ℝ≥0) (hst : s ≤ t)
    (h : Disjoint (Ioc s t) (Prod.snd '' accumulatingWrites 0 0)) :
    jumpTrace t 0 0 = jumpTrace s 0 0 := by
  have heq : 1 ≤ t ↔ 1 ≤ s := by
    refine ⟨fun ht ↦ le_of_not_gt fun hs ↦ ?_, fun hs ↦ hs.trans hst⟩
    obtain ⟨k, hk⟩ := exists_lt_preTime hs
    exact Set.disjoint_left.mp h ⟨hk, (preTime_lt_one (k + 1)).le.trans ht⟩
      (mem_image_of_mem Prod.snd (show (preTime k, preTime (k + 1)) ∈ accumulatingWrites 0 0 from
        Or.inl ⟨k, rfl⟩))
  simp [jumpTrace, heq]

-- The identity map agrees with the jump trace at both endpoints of every computation.
example (p : ℝ≥0 × ℝ≥0) (hp : p ∈ accumulatingWrites 0 0) :
    jumpTrace p.2 0 0 = jumpTrace p.1 0 0 := by
  rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [jumpTrace, (preTime_lt_one k).not_ge, (preTime_lt_one (k + 1)).not_ge]
  · have hs : (1 : ℝ≥0) ≤ ↑(k + 1 : ℕ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
    have ht : (1 : ℝ≥0) ≤ ↑(k + 2 : ℕ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
    simp only [jumpTrace, ite_eq_left hs, ite_eq_left ht]

-- Accumulation by itself is allowed: this schedule works with an unchanged buffer.
example : IsAbsolutelySummableAsynchronousRun id univ id (fun _ _ _ ↦ (⊥ : EReal)) accumulatingWrites := by
  apply isAbsolutelySummableAsynchronousRun_iff.mpr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j m p hp
    rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact preTime_strictMono (Nat.lt_succ_self k)
    · change (↑(k + 1 : ℕ) : ℝ≥0) < ↑(k + 2 : ℕ)
      exact_mod_cast (show k + 1 < k + 2 by omega)
  · intro j m p hp q hq hpq
    rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases hq with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rcases lt_trichotomy k l with hkl | rfl | hlk
      · exact Or.inl (preTime_strictMono.monotone hkl)
      · exact (hpq rfl).elim
      · exact Or.inr (preTime_strictMono.monotone hlk)
    · left
      change preTime (k + 1) ≤ (↑(l + 1 : ℕ) : ℝ≥0)
      exact (preTime_lt_one (k + 1)).le.trans (by exact_mod_cast (show 1 ≤ l + 1 by omega))
    · right
      change preTime (l + 1) ≤ (↑(k + 1 : ℕ) : ℝ≥0)
      exact (preTime_lt_one (l + 1)).le.trans (by exact_mod_cast (show 1 ≤ k + 1 by omega))
    · rcases lt_trichotomy k l with hkl | rfl | hlk
      · left
        change (↑(k + 2 : ℕ) : ℝ≥0) ≤ ↑(l + 1 : ℕ)
        exact_mod_cast (show k + 2 ≤ l + 1 by omega)
      · exact (hpq rfl).elim
      · right
        change (↑(l + 2 : ℕ) : ℝ≥0) ≤ ↑(k + 1 : ℕ)
        exact_mod_cast (show l + 2 ≤ k + 1 by omega)
  · intro j m hne
    exact (hne (Subsingleton.elim _ _)).elim
  · exact fun _ _ _ _ ↦ ⟨mem_univ _, fun _ _ ↦ rfl⟩
  · exact fun _ _ _ _ _ _ _ _ ↦ rfl
  · exact fun _ _ ↦ ⟨fun _ _ _ _ ↦ rfl, fun _ ↦ continuousWithinAt_const,
      fun _ _ ↦ continuousWithinAt_const, fun _ _ _ _ _ _ ↦ by simp⟩
  · intro m a
    obtain ⟨k, hk⟩ := exists_nat_gt a
    have hs : (k : ℝ≥0) ≤ ↑(k + 1 : ℕ) := by exact_mod_cast (show k ≤ k + 1 by omega)
    have ht : (k : ℝ≥0) ≤ ↑(k + 2 : ℕ) := by exact_mod_cast (show k ≤ k + 2 by omega)
    exact ⟨_, hk.trans_le ht, fun j ↦ ⟨_, Or.inr ⟨k, rfl⟩, hk.le.trans hs, le_rfl⟩⟩

-- At 1 the preceding values tend to ⊥, but the proposed buffer contains ⊤.
example : ¬ IsAbsolutelySummableAsynchronousRun id univ id jumpTrace accumulatingWrites := by
  intro h
  obtain ⟨_, _, _, _, _, hhold, _⟩ := isAbsolutelySummableAsynchronousRun_iff.mp h
  have hnot : (1 : ℝ≥0) ∉ Prod.snd '' {p ∈ accumulatingWrites 0 0 |
      jumpTrace p.1 0 0 ≠ jumpTrace p.2 0 0} := by
    rintro ⟨p, ⟨hp, _⟩, hfinish⟩
    exact accumulatingWrites_no_one ⟨p, hp, hfinish⟩
  have htop : Tendsto (fun t ↦ jumpTrace t 0 0) (𝓝[Iio 1] (1 : ℝ≥0)) (𝓝 ⊤) := by
    simpa [ContinuousWithinAt, jumpTrace] using (hhold 0 0).2.2.1 1 hnot
  have hbot : Tendsto (fun t ↦ jumpTrace t 0 0) (𝓝[Iio 1] (1 : ℝ≥0)) (𝓝 ⊥) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ≥0))] with t ht
    change t < 1 at ht
    simp [jumpTrace, ht.not_ge]
  have : NeBot (𝓝[Iio 1] (1 : ℝ≥0)) := nhdsLT_neBot_of_exists_lt ⟨0, by norm_num⟩
  exact bot_ne_top (tendsto_nhds_unique hbot htop)

end Cslib.Algorithms.Networking.AsynchronousIteration.Tests
