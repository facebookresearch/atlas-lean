/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import MathlibExt.Combinatorics.Enumerative.MeteredParkingFunctions
import MathlibExt.Combinatorics.Enumerative.LongMeteredParkingFunctions
import MathlibExt.Combinatorics.Enumerative.MeteredParkingOutcome
import MathlibExt.Combinatorics.Enumerative.MeteredParkingShuffleCount
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

/-!
# Metered parking with one spot fewer than cars

The last car can use exactly the spot vacated by the first car. Counting extensions of each
classical parking function and then grouping by its first preference gives Corollary 7 of
Daugherty, Harris, Klein and McClinton, *Metered Parking Functions*, INTEGERS 25 (2025), A73.
-/

namespace MetaMathlibExt

open Finset

-- Later arrivals append outcomes and never change the spot taken by the first car.
private theorem first_spot_prefix (t n a : ℕ) (ha : a < n) (rest : List ℕ) :
    [some a] <+: meteredOutcome t n (a :: rest) := by
  induction rest using List.reverseRecOn with
  | nil => simp [meteredOutcome_singleton, ha]
  | append_singleton rest b ih =>
    rw [← List.cons_append, meteredOutcome_append_singleton]
    exact ih.trans (List.prefix_append ..)

-- Immediately before the last car arrives, all spots except the first preference are occupied.
private theorem last_car_iff (k : ℕ) (f : Fin (k + 1) → Fin (k + 1)) (a : Fin (k + 1)) :
    IsMeteredParkingFunction k (Fin.snoc f a) ↔ IsParkingFunction (k + 1) f ∧ a ≤ f 0 := by
  let prefs := List.ofFn fun i => (f i : ℕ)
  let out := meteredOutcome k (k + 1) prefs
  have hwords : (List.ofFn fun i : Fin (k + 2) =>
      (Fin.snoc (α := fun _ => Fin (k + 1)) f a i).val) = prefs ++ [a.val] := by
    rw [List.ofFn_succ']
    simp [prefs, List.concat_eq_append]
  have hpf : IsParkingFunction (k + 1) f ↔ none ∉ out := by
    unfold IsParkingFunction
    rw [← isMeteredParkingFunction_iff_of_le (t := k) (m := k + 1) (n := k + 1) (by omega) le_rfl f]
    exact ⟨fun h => fun hm => h none hm rfl, fun h o ho e => h (e ▸ ho)⟩
  unfold IsMeteredParkingFunction
  rw [hwords, meteredOutcome_append_singleton]
  change (∀ o ∈ out ++ [((List.range' a.val (k + 1 - a.val)).find? fun s =>
    decide (s ∉ (out.drop (out.length - k)).filterMap id))], o ≠ none) ↔ _
  rw [hpf]
  by_cases hs : none ∈ out
  · simp [hs]
  obtain ⟨spots, hout, hlen, hnd, hsub⟩ := meteredOutcome_distinct_of_length_le prefs
    (by simp [prefs]) hs
  change out = spots.map some at hout
  have hfirst : [some (f 0).val] <+: out := by
    dsimp [out, prefs]
    rw [List.ofFn_succ]
    exact first_spot_prefix _ _ _ (f 0).isLt _
  have heq : spots.toFinset = range (k + 1) := by
    apply eq_of_subset_of_card_le
    · intro s h
      exact mem_range.mpr (List.mem_range.mp (hsub (List.mem_toFinset.mp h)))
    · simp [List.toFinset_card_of_nodup hnd, hlen, prefs]
  cases spots with
  | nil => simp [prefs] at hlen
  | cons b rest =>
    have hb : (f 0).val = b := by simpa [hout] using hfirst
    subst b
    have hrlen : rest.length = k := by simpa [prefs] using hlen
    have hfree (s : ℕ) (hsn : s < k + 1) : s ∉ rest ↔ s = (f 0).val := by
      have hmem : s ∈ ((f 0).val :: rest).toFinset := heq ▸ mem_range.mpr hsn
      simp only [List.mem_toFinset, List.mem_cons] at hmem
      exact ⟨fun hn => hmem.resolve_right hn, fun h => h ▸ (List.nodup_cons.mp hnd).1⟩
    have hdrop : out.length - k = 1 := by simp [hout, hrlen]
    have hactive : (out.drop (out.length - k)).filterMap id = rest := by
      rw [hdrop, hout]
      simp [List.filterMap_map]
    rw [hactive]
    let next := (List.range' a.val (k + 1 - a.val)).find? fun s => decide (s ∉ rest)
    have hfind : next ≠ none ↔ a ≤ f 0 := by
      dsimp only [next]
      rw [ne_eq, List.find?_eq_none]
      simp only [not_forall, not_not, decide_eq_true_eq]
      constructor
      · rintro ⟨s, hsr, hsfree⟩
        have hbounds := List.mem_range'_1.mp hsr
        have he := (hfree s (by have := a.isLt; omega)).mp hsfree
        exact Fin.le_def.mpr (hbounds.1.trans_eq he)
      · intro h
        exact ⟨_, List.mem_range'_1.mpr ⟨h, by have := (f 0).isLt; have := a.isLt; omega⟩,
          (hfree _ (f 0).isLt).mpr rfl⟩
    change (∀ o ∈ out ++ [next], o ≠ none) ↔ _
    exact ⟨fun h => ⟨hs, hfind.mp (h next (by simp))⟩, fun h o ho he => by
      subst o
      rcases List.mem_append.mp ho with ho | ho
      · exact hs ho
      · exact hfind.mpr h.2 (List.mem_singleton.mp ho).symm⟩

private theorem count_extensions (k : ℕ) :
    meteredParkingCount k (k + 2) (k + 1) =
      ∑ f ∈ univ.filter (fun f => IsParkingFunction (k + 1) f), ((f 0 : ℕ) + 1) := by
  classical
  let S := univ.filter (fun f => IsMeteredParkingFunction (m := k + 2) (n := k + 1) k f)
  let P := univ.filter (fun f => IsParkingFunction (k + 1) f)
  change S.card = ∑ f ∈ P, _
  have hmap : (S : Set _).MapsTo (fun g : Fin (k + 2) → Fin (k + 1) =>
    Fin.init (α := fun _ => Fin (k + 1)) g) P := by
    intro g hg
    have h := (mem_filter.mp hg).2
    rw [← Fin.snoc_init_self g] at h
    exact mem_filter.mpr ⟨mem_univ _, ((last_car_iff k _ _).mp h).1⟩
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun f hf => ?_
  have hp := (mem_filter.mp hf).2
  rw [← Fin.card_Iic (f 0)]
  refine card_bij (fun g _ => g (Fin.last (k + 1))) ?_ ?_ ?_
  · intro g hg
    obtain ⟨hgs, rfl⟩ := mem_filter.mp hg
    have h := (mem_filter.mp hgs).2
    rw [← Fin.snoc_init_self g] at h
    exact mem_Iic.mpr ((last_car_iff k _ _).mp h).2
  · intro g hg u hu he
    have hgu := (mem_filter.mp hg).2.trans (mem_filter.mp hu).2.symm
    rw [← Fin.snoc_init_self g, ← Fin.snoc_init_self u, hgu, he]
  · intro a ha
    exact ⟨Fin.snoc f a, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (last_car_iff k f a).mpr ⟨hp, mem_Iic.mp ha⟩⟩, Fin.init_snoc ..⟩, Fin.snoc_last ..⟩

private theorem first_entry_sum (k i : ℕ) (hi : i ∈ Icc 1 (k + 1)) :
    (univ.filter fun f : Fin (k + 1) → Fin (k + 1) =>
      IsParkingFunction (k + 1) f ∧ (f 0 : ℕ) + 1 = i).card =
      ∑ s ∈ range (k + 2 - i), k.choose s * (s + 1) ^ (s - 1) * (k + 1 - s) ^ (k - 1 - s) := by
  -- Corollary 6 writes the j = 1 endpoint separately; restore it before reversing the interval.
  let T (j : ℕ) := k.choose (k + 1 - j) * j ^ (j - 2) * (k + 1 - j + 1) ^ (k + 1 - j - 1)
  have h := parkingFunction_first_entry_card (m := k + 1) (by omega) le_rfl hi
  simp only [Nat.sub_self, Nat.zero_add, Nat.add_sub_cancel,
    mul_one, Nat.succ_sub_one] at h
  change (univ.filter fun f : Fin (k + 1) → Fin (k + 1) =>
      IsPartialParkingFunction (k + 1) (k + 1) f ∧ (f 0 : ℕ) + 1 = i).card = _
  calc
    _ = ∑ j ∈ Icc i (k + 1), T j := by
      have hzero : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
      rw [hzero] at h
      exact h.trans (by
        by_cases hlt : 1 < i
        · rw [ite_eq_left hlt]
        · obtain rfl : i = 1 := by have := (mem_Icc.mp hi).1; omega
          rw [ite_eq_right hlt]
          have hs : Icc 1 (k + 1) = insert 1 (Icc 2 (k + 1)) := by ext j; simp; omega
          rw [hs, sum_insert (by simp)]
          simp [T])
    _ = _ := by
      -- Reflection j ↦ k + 1 − j sends [i, k + 1] onto [0, k + 2 − i).
      refine sum_bij (fun j _ => k + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨_, _⟩ := mem_Icc.mp hj
        apply mem_range.mpr
        omega
      · intro j hj l hl he
        have := (mem_Icc.mp hj).2
        have := (mem_Icc.mp hl).2
        omega
      · intro s hs
        have := mem_range.mp hs
        exact ⟨k + 1 - s, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        obtain ⟨_, _⟩ := mem_Icc.mp hj
        dsimp [T]
        rw [show k + 1 - (k + 1 - j) = j by omega,
          show k - 1 - (k + 1 - j) = j - 2 by omega]
        ac_rfl

/-- **Metered parking functions with one spot fewer than cars.** Let $m \ge 2$ be a natural
number. The number $\mathrm{mpf}_{m,m-1}(m-2)$ of $(m-2)$-metered $(m, m-1)$-parking functions
equals the sum, over all parking functions $f$ of length $m - 1$, of $f(0) + 1$ (the preferred
spot of the first car, with spots numbered from $1$), and it also equals
$$\sum_{i=1}^{m-1} \sum_{s=0}^{m-1-i} \binom{m-2}{s}\, i\, (s+1)^{s-1} (m-s-1)^{m-s-3}.$$
The only negative exponents occur at $s = 0$ and $s = m - 2$, where the base is $1$, so the
formula is the same with exponents truncated at $0$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Corollary 7 (p. 5) (`integers-2025-A73-cor-7`). -/
public theorem meteredParkingCount_sub_two_pred (k : ℕ) :
    meteredParkingCount k (k + 2) (k + 1) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin (k + 1) → Fin (k + 1) => IsParkingFunction (k + 1) f),
          ((f 0 : ℕ) + 1) ∧
      meteredParkingCount k (k + 2) (k + 1) =
        ∑ i ∈ Finset.Icc 1 (k + 1), ∑ s ∈ Finset.range (k + 2 - i),
          k.choose s * i * (s + 1) ^ (s - 1) * (k + 1 - s) ^ (k - 1 - s) := by
  classical
  refine ⟨count_extensions k, (count_extensions k).trans ?_⟩
  let P := univ.filter (fun f => IsParkingFunction (k + 1) f)
  let head (f : Fin (k + 1) → Fin (k + 1)) := (f 0 : ℕ) + 1
  have hmap (f) (_ : f ∈ P) : head f ∈ Icc 1 (k + 1) :=
    mem_Icc.mpr ⟨Nat.succ_pos _, (f 0).isLt⟩
  change (∑ f ∈ P, id (head f)) = _
  refine (sum_fiberwise_of_maps_to' hmap id).symm.trans ?_
  apply sum_congr rfl
  intro i hi
  rw [sum_const, Nat.nsmul_eq_mul, id_eq, show P.filter (fun f => head f = i) =
    univ.filter (fun f => IsParkingFunction (k + 1) f ∧ (f 0 : ℕ) + 1 = i) by
      simp [P, head, filter_filter], first_entry_sum k i hi, sum_mul]
  exact sum_congr rfl fun s _ => by ac_rfl

end MetaMathlibExt
