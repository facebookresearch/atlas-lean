/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Stable powers of a finite transformation

The powers are functions, with the zeroth power the identity. Their eventual period need not
be the period of any point: disjoint cycles of lengths three and five give period fifteen on
eight states. It is the first repeating index, not the common period, that is bounded here by
the state count.

The Boolean application follows the synchronous model in J. Kim, W. Lee and K.-H. Cho,
*Recursive Self-Composite Approach Towards Structural Understanding of Boolean Network*,
arXiv:2312.17344v1, §II.B, Definitions 1–2 and Theorems 1–3. The common-period statement
below distinguishes a multiple of all cycle lengths from the length of a longest cycle.
-/

public section

namespace Function

open Set

variable {α : Type*} [Fintype α] (f : α → α)

/-- The least common multiple of the least periods on the recurrent set. Transient points,
whose minimal period is zero, contribute no factor. -/
@[expose] noncomputable def recurrentPeriod : ℕ :=
  (periodicPts f).toFinite.toFinset.lcm (minimalPeriod f)

private theorem recurrentPeriod_dvd_iff {q : ℕ} :
    recurrentPeriod f ∣ q ↔ ∀ x ∈ periodicPts f, IsPeriodicPt f q x := by
  simp [recurrentPeriod, Finset.lcm_dvd_iff, isPeriodicPt_iff_minimalPeriod_dvd]

private theorem at_card_mem (x : α) : f^[Fintype.card α] x ∈ periodicPts f := by
  let N := Fintype.card α
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (N + 1) ↦ f^[i.val] x) (by simp [N])
  have enter (a b : Fin (N + 1)) (hlt : a < b) (h : f^[a.val] x = f^[b.val] x) :
      f^[N] x ∈ periodicPts f := by
    have hba : a.val < b.val := hlt
    have ha : a.val ≤ N := Nat.le_of_lt_succ a.isLt
    have hp : IsPeriodicPt f (b.val - a.val) (f^[a.val] x) := by
      change f^[b.val - a.val] (f^[a.val] x) = f^[a.val] x
      rw [← iterate_add_apply, Nat.sub_add_cancel hba.le, h]
    have hx := hp.apply_iterate (N - a.val)
    rw [← iterate_add_apply, Nat.sub_add_cancel ha] at hx
    exact mk_mem_periodicPts (Nat.sub_pos_of_lt hba) hx
  rcases lt_or_gt_of_ne hij with h | h
  · exact enter i j h he
  · exact enter j i h he.symm

omit [Fintype α] in
private theorem range_repeat_iff (k q : ℕ) :
    f^[k] = f^[k + q] ↔ ∀ y ∈ range f^[k], IsPeriodicPt f q y := by
  rw [Nat.add_comm k q, iterate_add, funext_iff]
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact (h x).symm
  · intro h x
    exact (h _ ⟨x, rfl⟩).symm

/-- The first repetition of the powers of a finite map begins by the cardinality of its domain.
At each later phase the image is precisely the periodic points, and the repeating offsets are
exactly the multiples of their common period. -/
theorem exists_stable_powers :
    ∃ p ≤ Fintype.card α, let L := recurrentPeriod f
      IsLeast {k | ∃ q > 0, f^[k] = f^[k + q]} p ∧
      0 < L ∧
      (∀ r, f^[p + r] = f^[p + r + L] ∧ range f^[p + r] = periodicPts f) ∧
      (∀ k ≥ p, ∀ q, f^[k] = f^[k + q] ↔ L ∣ q) ∧
      (∀ k ≥ p, IsLeast {q | 0 < q ∧ f^[k] = f^[k + q]} L) ∧
      (∀ x ∈ periodicPts f, minimalPeriod f x ∣ L ∧ minimalPeriod f x ≤ L) ∧
      (L = 1 ↔ f^[p] = f^[p + 1]) := by
  classical
  have someEntry : ∃ k, ∀ x, f^[k] x ∈ periodicPts f := ⟨_, at_card_mem f⟩
  let p := Nat.find someEntry
  let L := recurrentPeriod f
  have pos : 0 < L := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun x hx ↦
    (minimalPeriod_pos_of_mem_periodicPts (by simpa only [Set.Finite.mem_toFinset] using hx)).ne')
  have image (k : ℕ) (hk : p ≤ k) : range f^[k] = periodicPts f := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm, iterate_add_apply]
      exact ((bijOn_periodicPts f).mapsTo.iterate r) (Nat.find_spec someEntry x)
    · intro y hy
      obtain ⟨x, _, h⟩ := (bijOn_periodicPts f).surjOn.iterate k hy
      exact ⟨x, h⟩
  have offsets (k : ℕ) (hk : p ≤ k) (q : ℕ) : f^[k] = f^[k + q] ↔ L ∣ q := by
    rw [range_repeat_iff, image k hk, recurrentPeriod_dvd_iff]
  refine ⟨p, Nat.find_min' someEntry (at_card_mem f), ⟨⟨L, pos, (offsets p le_rfl L).2 dvd_rfl⟩,
    ?_⟩, pos, ?_, offsets, ?_, ?_, ?_⟩
  · rintro k ⟨q, hq, h⟩
    exact Nat.find_min' someEntry fun x ↦ mk_mem_periodicPts hq
      ((range_repeat_iff f k q).mp h _ ⟨x, rfl⟩)
  · intro r
    exact ⟨(offsets _ (Nat.le_add_right p r) L).2 dvd_rfl, image _ (Nat.le_add_right p r)⟩
  · intro k hk
    exact ⟨⟨pos, (offsets k hk L).2 dvd_rfl⟩, fun q hq ↦ Nat.le_of_dvd hq.1
      ((offsets k hk q).1 hq.2)⟩
  · intro x hx
    have h := ((recurrentPeriod_dvd_iff f).mp (dvd_refl L) x hx).minimalPeriod_dvd
    exact ⟨h, Nat.le_of_dvd pos h⟩
  · rw [offsets p le_rfl, Nat.dvd_one]

/-- **Convergence of synchronous Boolean update rules.** On the `n`-bit cube, the powers of the
whole update first repeat at an index at most `2 ^ n`. At every subsequent phase their image is
exactly the fixed and cycling states. The least positive period is the LCM of those states'
least periods; a steady logic has period one, but need not be constant. -/
theorem boolean_stable_powers {n : ℕ} (update : (Fin n → Bool) → (Fin n → Bool)) :
    ∃ p ≤ 2 ^ n, let L := recurrentPeriod update
      IsLeast {k | ∃ q > 0, update^[k] = update^[k + q]} p ∧
      0 < L ∧
      (∀ r, update^[p + r] = update^[p + r + L] ∧ range update^[p + r] = periodicPts update) ∧
      (∀ k ≥ p, ∀ q, update^[k] = update^[k + q] ↔ L ∣ q) ∧
      (∀ k ≥ p, IsLeast {q | 0 < q ∧ update^[k] = update^[k + q]} L) ∧
      (∀ x ∈ periodicPts update, minimalPeriod update x ∣ L ∧ minimalPeriod update x ≤ L) ∧
      (L = 1 ↔ update^[p] = update^[p + 1]) := by
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    exists_stable_powers update

end Function
