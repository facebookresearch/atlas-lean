/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ObservedPrevalencePooling

/-!
# Tests for observed prevalence after pooling two site-visits

Three rows over `Fin 5` pooling the first two rows, covering every case of the pooling
identity: the label `1` is recorded by both pooled rows, `0` only by the first, `2` only
by the second (and by the retained third row), `3` only by the retained row, and `4` by no
row.
-/

namespace DomainsTest.Biology.ObservedPrevalencePooling

open WantedExt.Biology.ObservedPrevalencePoolingWanted
open Domains.Biology.Omics.PanGenomeCurves

/-- Three rows over `Fin 5`: `{0, 1}`, `{1, 2}` and `{2, 3}`. -/
private def S₀ : Fin 3 → Finset (Fin 5) := fun i =>
  if i = 0 then {0, 1} else if i = 1 then {1, 2} else {2, 3}

/-- Both pooled rows record `1`, so pooling drops its incidence frequency from two to one. -/
example : sizeCurves.frequency (fun i f => f ∈ pooledRows S₀ 0 1 i) 1 = 1 := by
  have h := ((observedPrevalence_pooling S₀ 0 1 (by decide) (by decide)).2.1 1).1
  have hfreq : sizeCurves.frequency (fun i f => f ∈ S₀ i) 1 = 2 := by decide
  have hinter : (1 : Fin 5) ∈ S₀ 0 ∩ S₀ 1 := by decide
  rw [hfreq, ite_eq_left hinter] at h
  exact h

/-- Only the first pooled row records `0`, so its incidence frequency stays at one. -/
example : sizeCurves.frequency (fun i f => f ∈ pooledRows S₀ 0 1 i) 0 = 1 := by
  have h := ((observedPrevalence_pooling S₀ 0 1 (by decide) (by decide)).2.1 0).1
  have hfreq : sizeCurves.frequency (fun i f => f ∈ S₀ i) 0 = 1 := by decide
  have hinter : (0 : Fin 5) ∉ S₀ 0 ∩ S₀ 1 := by decide
  rw [hfreq, ite_eq_right hinter, Nat.sub_zero] at h
  exact h

/-- Only the second pooled row records `2`, and the retained row records it too, so its
incidence frequency stays at two. -/
example : sizeCurves.frequency (fun i f => f ∈ pooledRows S₀ 0 1 i) 2 = 2 := by
  have h := ((observedPrevalence_pooling S₀ 0 1 (by decide) (by decide)).2.1 2).1
  have hfreq : sizeCurves.frequency (fun i f => f ∈ S₀ i) 2 = 2 := by decide
  have hinter : (2 : Fin 5) ∉ S₀ 0 ∩ S₀ 1 := by decide
  rw [hfreq, ite_eq_right hinter, Nat.sub_zero] at h
  exact h

/-- Neither pooled row records `3`, but the retained row does, so its incidence frequency
stays at one. -/
example : sizeCurves.frequency (fun i f => f ∈ pooledRows S₀ 0 1 i) 3 = 1 := by
  have h := ((observedPrevalence_pooling S₀ 0 1 (by decide) (by decide)).2.1 3).1
  have hfreq : sizeCurves.frequency (fun i f => f ∈ S₀ i) 3 = 1 := by decide
  have hinter : (3 : Fin 5) ∉ S₀ 0 ∩ S₀ 1 := by decide
  rw [hfreq, ite_eq_right hinter, Nat.sub_zero] at h
  exact h

/-- No row records `4`, so its pooled incidence frequency is zero. -/
example : sizeCurves.frequency (fun i f => f ∈ pooledRows S₀ 0 1 i) 4 = 0 := by
  have h := ((observedPrevalence_pooling S₀ 0 1 (by decide) (by decide)).2.1 4).1
  have hfreq : sizeCurves.frequency (fun i f => f ∈ S₀ i) 4 = 0 := by decide
  have hinter : (4 : Fin 5) ∉ S₀ 0 ∩ S₀ 1 := by decide
  rw [hfreq, ite_eq_right hinter, Nat.sub_zero] at h
  exact h

/-- Pooling leaves two rows. -/
example : Fintype.card {i : Fin 3 // i ≠ 1} = 2 := by
  have h := (observedPrevalence_pooling S₀ 0 1 (by decide) (by decide)).1
  exact h

/-- The pooled prevalence of `1` is `1 / 2` while its original prevalence is `2 / 3`. -/
example : observedPrevalence (pooledRows S₀ 0 1) 1 = 1 / 2 ∧
    observedPrevalence S₀ 1 = 2 / 3 := by
  have h := ((observedPrevalence_pooling S₀ 0 1 (by decide) (by decide)).2.1 1).2
  have hfreq : sizeCurves.frequency (fun i f => f ∈ S₀ i) 1 = 2 := by decide
  have hinter : (1 : Fin 5) ∈ S₀ 0 ∩ S₀ 1 := by decide
  rw [hfreq, ite_eq_left hinter] at h
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  refine ⟨?_, ?_⟩
  · rw [h]
    norm_num
  · unfold observedPrevalence
    rw [hfreq, hcard]
    norm_num

/-- Pooling does not change the union of all rows, here `{0, 1, 2, 3}`. -/
example : Finset.univ.biUnion (pooledRows S₀ 0 1) = {0, 1, 2, 3} := by
  have h := (observedPrevalence_pooling S₀ 0 1 (by decide) (by decide)).2.2.1
  rw [h]
  decide

end DomainsTest.Biology.ObservedPrevalencePooling
