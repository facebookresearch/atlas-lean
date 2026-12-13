/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.BinPacking
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.CookLevin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# MULTIPROCESSOR SCHEDULING belongs to NP

This module proves `multiprocessorScheduling_mem_NP`: the decision problem
`multiprocessorSchedulingDec` belongs to NP.

Tasks of lengths `l₁, …, lₙ` have an `m`-processor schedule that meets the deadline `D`, for
`m ≥ 1`, exactly when the lengths fit into `m` bins of capacity `D`:
* the tasks of one bin run back to back from time `0`;
* conversely, intervals with at most `m` of them containing any time split into `m` classes of
  pairwise disjoint intervals (add the intervals by increasing start time, each to a class that
  no interval meeting it uses yet), and pairwise disjoint intervals that end by `D` have total
  length at most `D`.

So membership follows from `BinPacking.binPacking_mem_NP` along a polynomial-time map on bit
strings (`mem_NP_of_polyManyOneRed`). The map copies the frame of the lengths and writes `D`
framed, then `m`: the encoding of the BIN PACKING instance with the lengths as item sizes,
capacity `D` and `m` bins. When the input is not a well-formed instance (a frame is missing, or
a length, `m` or `D` is `0`, that is, its payload is empty), the map appends `true` to the
payload of the frame of the lengths, and a payload that ends in `true` does not decode. The map
is built from the finite-state scans of `StreamScan`.

Source: derived here, for MULTIPROCESSOR SCHEDULING, problem [SS8] of M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979) (not read).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling

open MetaMathlibExt.Complexity.NPComplete.BinPacking (BinPackingFeasible)

/-! ### Schedules and assignments of the tasks to the processors -/

-- The load of processor `k` under an assignment `c` of the tasks to the processors.
private def load (i : MultiprocessorSchedulingInstance) (c : Task i → Fin i.2.1) (k : Fin i.2.1) :
    ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t => c t = k), taskLength i t

-- The tasks of each processor run back to back from time `0`, in the order of the tasks.
private def startOf (i : MultiprocessorSchedulingInstance) (c : Task i → Fin i.2.1) (t : Task i) :
    ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s => c s = c t ∧ s < t), taskLength i s

private theorem startOf_add_le (i : MultiprocessorSchedulingInstance) (c : Task i → Fin i.2.1)
    {s t : Task i} (hc : c s = c t) (hst : s < t) :
    startOf i c s + taskLength i s ≤ startOf i c t := by
  unfold startOf
  rw [add_comm, ← Finset.sum_insert (s := Finset.univ.filter _) (a := s) (by simp)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with rfl | ⟨hxc, hxs⟩
  · exact ⟨hc, hst⟩
  · exact ⟨hxc.trans hc, hxs.trans hst⟩

private theorem startOf_add_le_load (i : MultiprocessorSchedulingInstance)
    (c : Task i → Fin i.2.1) (t : Task i) :
    startOf i c t + taskLength i t ≤ load i c (c t) := by
  unfold startOf load
  rw [add_comm, ← Finset.sum_insert (s := Finset.univ.filter _) (a := t) (by simp)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with rfl | ⟨hxc, -⟩
  · rfl
  · exact hxc

-- An assignment whose loads are at most `D` gives a schedule that meets the deadline.
private theorem feasible_of_load_le (i : MultiprocessorSchedulingInstance)
    (c : Task i → Fin i.2.1) (hc : ∀ k, load i c k ≤ i.2.2) :
    MultiprocessorSchedulingFeasible i := by
  refine ⟨startOf i c, fun u => ?_, fun t => (startOf_add_le_load i c t).trans (hc _)⟩
  calc (running i (startOf i c) u).card ≤ (Finset.univ : Finset (Fin i.2.1)).card := by
        refine Finset.card_le_card_of_injOn c (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
          fun s hs t ht hst => ?_
        simp only [running, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hs ht
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := startOf_add_le i c hst h
          omega
        · have := startOf_add_le i c hst.symm h
          omega
    _ = i.2.1 := by simp

-- Intervals with at most `m` of them containing any point split into `m` classes of pairwise
-- disjoint intervals: add the intervals by increasing left end, each to a class that no
-- interval meeting it uses yet.
private theorem exists_coloring {n m : ℕ} (σ e : Fin n → ℕ) (hm : 0 < m) (S : Finset (Fin n))
    (hS : ∀ u, (S.filter fun t => u ∈ Finset.Ico (σ t) (e t)).card ≤ m) :
    ∃ c : Fin n → Fin m, ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c s = c t →
      Disjoint (Finset.Ico (σ s) (e s)) (Finset.Ico (σ t) (e t)) := by
  classical
  induction S using Finset.induction_on_max_value σ with
  | empty => exact ⟨fun _ => ⟨0, hm⟩, by simp⟩
  | insert a S ha hmax ih =>
    obtain ⟨c, hc⟩ := ih fun u => (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_insert a S))).trans (hS u)
    -- the intervals of `S` that meet the interval of `a`
    let C := S.filter fun x => ¬Disjoint (Finset.Ico (σ x) (e x)) (Finset.Ico (σ a) (e a))
    have hfree : ∃ k : Fin m, k ∉ C.image c := by
      by_cases hne : (Finset.Ico (σ a) (e a)).Nonempty
      · have hσa : σ a ∈ Finset.Ico (σ a) (e a) := by
          obtain ⟨u, hu⟩ := hne
          simp only [Finset.mem_Ico] at hu ⊢
          omega
        have hsub : C ⊆ S.filter fun t => σ a ∈ Finset.Ico (σ t) (e t) := by
          intro x hx
          simp only [C, Finset.mem_filter, Finset.not_disjoint_iff, Finset.mem_Ico] at hx ⊢
          obtain ⟨hxS, u, hu, hu'⟩ := hx
          exact ⟨hxS, (hmax x hxS), by omega⟩
        have hcard := hS (σ a)
        rw [Finset.filter_insert, ite_eq_left hσa, Finset.card_insert_of_notMem
          (fun h => ha (Finset.mem_filter.mp h).1)] at hcard
        have hlt : (C.image c).card < (Finset.univ : Finset (Fin m)).card := by
          calc (C.image c).card ≤ C.card := Finset.card_image_le
            _ ≤ _ := Finset.card_le_card hsub
            _ < m := by omega
            _ = _ := by simp
        obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨k, hk⟩
      · refine ⟨⟨0, hm⟩, fun h => ?_⟩
        obtain ⟨x, hx, -⟩ := Finset.mem_image.mp h
        simp only [C, Finset.mem_filter, Finset.not_nonempty_iff_eq_empty.mp hne,
          Finset.disjoint_empty_right, not_true_eq_false, and_false] at hx
    obtain ⟨k, hk⟩ := hfree
    refine ⟨Function.update c a k, fun s hs t ht hst hcst => ?_⟩
    have key : ∀ x ∈ S, Function.update c a k x = k →
        Disjoint (Finset.Ico (σ x) (e x)) (Finset.Ico (σ a) (e a)) := by
      intro x hx hxk
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hx ha)] at hxk
      by_contra hd
      exact hk (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hd⟩, hxk⟩)
    by_cases hsa : s = a
    · subst hsa
      have htS : t ∈ S := (Finset.mem_insert.mp ht).resolve_left (Ne.symm hst)
      rw [Function.update_self] at hcst
      exact (key t htS hcst.symm).symm
    · have hsS : s ∈ S := (Finset.mem_insert.mp hs).resolve_left hsa
      by_cases hta : t = a
      · subst hta
        rw [Function.update_self] at hcst
        exact key s hsS hcst
      · have htS : t ∈ S := (Finset.mem_insert.mp ht).resolve_left hta
        rw [Function.update_of_ne hsa, Function.update_of_ne hta] at hcst
        exact hc s hsS t htS hst hcst

-- Pairwise disjoint intervals that end by `D` have total length at most `D`.
private theorem sum_le_of_disjoint {n D : ℕ} (σ l : Fin n → ℕ) (A : Finset (Fin n))
    (hD : ∀ t ∈ A, σ t + l t ≤ D)
    (hdis : ∀ s ∈ A, ∀ t ∈ A, s ≠ t →
      Disjoint (Finset.Ico (σ s) (σ s + l s)) (Finset.Ico (σ t) (σ t + l t))) :
    ∑ t ∈ A, l t ≤ D := by
  classical
  calc ∑ t ∈ A, l t = ∑ t ∈ A, (Finset.Ico (σ t) (σ t + l t)).card := by simp
    _ = (A.biUnion fun t => Finset.Ico (σ t) (σ t + l t)).card :=
        (Finset.card_biUnion fun s hs t ht hst => hdis s hs t ht hst).symm
    _ ≤ (Finset.range D).card := by
        refine Finset.card_le_card fun u hu => ?_
        obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
        simp only [Finset.mem_Ico, Finset.mem_range] at hu ⊢
        have := hD t ht
        omega
    _ = D := Finset.card_range D

-- A schedule that meets the deadline gives an assignment whose loads are at most `D`.
private theorem exists_load_le_of_feasible (i : MultiprocessorSchedulingInstance) (hm : 0 < i.2.1)
    (h : MultiprocessorSchedulingFeasible i) :
    ∃ c : Task i → Fin i.2.1, ∀ k, load i c k ≤ i.2.2 := by
  classical
  obtain ⟨σ, hrun, hend⟩ := h
  obtain ⟨c, hc⟩ := exists_coloring σ (fun t => σ t + taskLength i t) hm Finset.univ fun u => by
    have := hrun u
    simp only [running, Finset.mem_Ico] at this ⊢
    exact this
  refine ⟨c, fun k => sum_le_of_disjoint σ (taskLength i) _ (fun t _ => hend t) ?_⟩
  intro s hs t ht hst
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
  exact hc s (Finset.mem_univ _) t (Finset.mem_univ _) hst (hs.trans ht.symm)

/-! ### Assignments and bin packings -/

-- The items of a list, as the sum of their singletons.
private theorem sum_singleton_get (ls : List ℕ) :
    ∑ t : Fin ls.length, ({ls.get t} : Multiset ℕ) = (ls : Multiset ℕ) := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    change ∑ t : Fin (ls.length + 1), ({(a :: ls).get t} : Multiset ℕ) = _
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ] at ih ⊢
    rw [ih, Multiset.singleton_add, Multiset.cons_coe]

-- The items of finitely many lists, as the sum of the lists.
private theorem coe_flatten_ofFn {m : ℕ} (g : Fin m → List ℕ) :
    ((List.ofFn g).flatten : Multiset ℕ) = ∑ k, (g k : Multiset ℕ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, ← Multiset.coe_add, ih, Fin.sum_univ_succ]

private theorem coe_flatten_get (bins : List (List ℕ)) :
    (bins.flatten : Multiset ℕ) = ∑ k : Fin bins.length, (bins.get k : Multiset ℕ) := by
  conv_lhs => rw [← List.ofFn_get bins]
  exact coe_flatten_ofFn _

-- A packing into `m` bins, given as multisets, assigns the items to the bins.
private theorem exists_assign_of_sum_eq :
    ∀ (ls : List ℕ) {m : ℕ} (B : Fin m → Multiset ℕ), ∑ k, B k = (ls : Multiset ℕ) →
      ∃ c : Fin ls.length → Fin m, ∀ k,
        ∑ t ∈ Finset.univ.filter (fun t => c t = k), ls.get t = (B k).sum
  | [], m, B, h => by
    refine ⟨Fin.elim0, fun k => ?_⟩
    have hk : B k = 0 := (Finset.sum_eq_zero_iff.mp h) k (Finset.mem_univ k)
    simp [hk]
  | a :: ls, m, B, h => by
    classical
    have ha : a ∈ ∑ k, B k := by rw [h]; simp
    obtain ⟨k₀, -, hk₀⟩ := Multiset.mem_sum.mp ha
    let B' := Function.update B k₀ ((B k₀).erase a)
    have h' : ∑ k, B' k = (ls : Multiset ℕ) := by
      have hsplit := Finset.add_sum_erase Finset.univ B (Finset.mem_univ k₀)
      have hsplit' := Finset.add_sum_erase Finset.univ B' (Finset.mem_univ k₀)
      have hrest : ∑ k ∈ Finset.univ.erase k₀, B' k = ∑ k ∈ Finset.univ.erase k₀, B k :=
        Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
      rw [← hsplit', hrest]
      simp only [B', Function.update_self]
      apply (Multiset.cons_inj_right a).mp
      rw [← Multiset.cons_add, Multiset.cons_erase hk₀, hsplit, h, Multiset.cons_coe]
    obtain ⟨c', hc'⟩ := exists_assign_of_sum_eq ls B' h'
    refine ⟨(Fin.cons k₀ c' : Fin (ls.length + 1) → Fin m), fun k => ?_⟩
    rw [Finset.sum_filter]
    change (∑ t : Fin (ls.length + 1),
      if (Fin.cons k₀ c' : Fin (ls.length + 1) → Fin m) t = k then (a :: ls).get t else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, List.length_cons,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    have hc'k := hc' k
    rw [Finset.sum_filter] at hc'k
    simp only [List.get_eq_getElem] at hc'k
    rw [hc'k]
    by_cases hk : k₀ = k
    · subst hk
      rw [ite_eq_left rfl]
      simp only [B', Function.update_self]
      exact Multiset.sum_erase hk₀
    · rw [ite_eq_right hk, zero_add]
      simp only [B', Function.update_of_ne (Ne.symm hk)]

-- An assignment whose loads are at most `D` and a packing into `m` bins of capacity `D` give
-- each other.
private theorem exists_load_le_iff (ls : List ℕ) {m : ℕ} (D : ℕ) :
    (∃ c : Fin ls.length → Fin m, ∀ k,
        ∑ t ∈ Finset.univ.filter (fun t => c t = k), ls.get t ≤ D) ↔
      BinPackingFeasible (ls, D, m) := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    let B : Fin m → Multiset ℕ := fun k =>
      ∑ t ∈ Finset.univ.filter (fun t => c t = k), ({ls.get t} : Multiset ℕ)
    have hB : ∑ k, B k = (ls : Multiset ℕ) := by
      rw [← sum_singleton_get]
      exact Finset.sum_fiberwise Finset.univ c fun t => ({ls.get t} : Multiset ℕ)
    have hsum : ∀ k, (B k).sum = ∑ t ∈ Finset.univ.filter (fun t => c t = k), ls.get t :=
      fun k => by simp [B, Multiset.sum_sum]
    refine ⟨List.ofFn fun k => (B k).toList, List.length_ofFn, ?_, ?_⟩
    · rw [← Multiset.coe_eq_coe, coe_flatten_ofFn]
      simpa only [Multiset.coe_toList] using hB
    · intro bin hbin
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hbin
      rw [Multiset.sum_toList, hsum]
      exact hc k
  · rintro ⟨bins, hlen, hperm, hcap⟩
    subst hlen
    obtain ⟨c, hc⟩ := exists_assign_of_sum_eq ls (fun k => (bins.get k : Multiset ℕ))
      (by rw [← coe_flatten_get]; exact Multiset.coe_eq_coe.mpr hperm)
    refine ⟨c, fun k => ?_⟩
    rw [hc k, Multiset.sum_coe]
    exact hcap _ (List.get_mem _ _)

-- For `m ≥ 1`, tasks of lengths `l₁, …, lₙ` have an `m`-processor schedule that meets the
-- deadline `D` exactly when the lengths fit into `m` bins of capacity `D`.
private theorem feasible_iff_binPackingFeasible (ls : List ℕ) {m : ℕ} (D : ℕ) (hm : 0 < m) :
    MultiprocessorSchedulingFeasible (ls, m, D) ↔ BinPackingFeasible (ls, D, m) := by
  rw [← exists_load_le_iff]
  constructor
  · exact exists_load_le_of_feasible (ls, m, D) hm
  · rintro ⟨c, hc⟩
    exact feasible_of_load_le (ls, m, D) c hc

/-! ### The bit-level map -/

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

-- The fields of an encoded instance: the payload of the frame of the lengths, the rest, the
-- payload of the frame of `m`, and the bits of `D`.
private def lsOf (x : List Bool) : List Bool := field true false x

private def restOf (x : List Bool) : List Bool := field false true x

private def mOf (x : List Bool) : List Bool := field true false (restOf x)

private def dOf (x : List Bool) : List Bool := field false true (restOf x)

-- Whether the input begins with two complete frames.
private def twoFrames (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimit (restOf x)).isSome

-- `true` at the end when the input has a bit.
private def flagNonempty : List Bool → List Bool :=
  scan (fun (_ : Bool) _ => (true, [])) (fun seen => if seen then [true] else []) false

-- `true` at the end when the input has no bit.
private def flagEmpty : List Bool → List Bool :=
  scan (fun (_ : Bool) _ => (true, [])) (fun seen => if seen then [] else [true]) false

-- `true` for every `false` bit.
private def flagFalse : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), if b then [] else [true])) (fun _ => []) ()

-- Marks for what keeps the input from being a well-formed instance: a missing frame, a
-- length frame with an empty payload (the public `blocks` scan marks such frames), and an
-- empty payload for `m` or `D`.
private def badMarks (x : List Bool) : List Bool :=
  flagFalse [twoFrames x] ++
    (blocks [] (fun _ => []) (fun last => if last.isNone then [true] else []) (lsOf x) ++
      (flagEmpty (mOf x) ++ flagEmpty (dOf x)))

-- The BIN PACKING instance with the lengths as item sizes, capacity `D` and `m` bins. When the
-- input is not a well-formed instance, the payload of the lengths frame ends in `true`, so it
-- does not decode.
private def toBinPacking (x : List Bool) : List Bool :=
  delimit (lsOf x ++ flagNonempty (badMarks x)) ++ (delimit (dOf x) ++ mOf x)

private theorem isPolyTime_toBinPacking : IsPolyTime toBinPacking := by
  have hm : IsPolyTime mOf := (polyField false true).comp (polyField true false)
  have hd : IsPolyTime dOf := (polyField false true).comp (polyField false true)
  have htwo : IsPolyTime twoFrames :=
    IsPolyTime.combine (· && ·) polyUndelimitIsSome
      ((polyField false true).comp polyUndelimitIsSome)
  have hbad : IsPolyTime badMarks :=
    polyAppend ((htwo.comp isPolyTime_singleton).comp (polyScan _ _ _))
      (polyAppend ((polyField true false).comp (polyBlocks _ _ _))
        (polyAppend (hm.comp (polyScan _ _ _)) (hd.comp (polyScan _ _ _))))
  exact polyAppend ((polyAppend (polyField true false) (hbad.comp (polyScan _ _ _))).comp
    polyDelimit) (polyAppend (hd.comp polyDelimit) hm)

private theorem scan_seen (fin : Bool → List Bool) :
    ∀ l : List Bool, scan (fun (_ : Bool) _ => (true, [])) fin true l = fin true
  | [] => rfl
  | _ :: l => by simpa [scan] using scan_seen fin l

private theorem flagNonempty_eq (l : List Bool) :
    flagNonempty l = if l = [] then [] else [true] := by
  cases l with
  | nil => rfl
  | cons b l =>
    rw [ite_eq_right (List.cons_ne_nil b l)]
    exact scan_seen _ l

private theorem flagEmpty_eq (l : List Bool) : flagEmpty l = if l = [] then [true] else [] := by
  cases l with
  | nil => rfl
  | cons b l =>
    rw [ite_eq_right (List.cons_ne_nil b l)]
    exact scan_seen _ l

private theorem marks_eq_nil_iff (ps : List (List Bool)) :
    blocks [] (fun _ => []) (fun last => if last.isNone then [true] else [])
        (ps.map delimit).flatten = [] ↔ ∀ p ∈ ps, p ≠ [] := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.flatten_cons, blocks_frame]
    cases p <;> simp_all

-- A frame list is empty or ends with `false`, so a payload ending in `true` is not one.
private theorem bitDecode_append_true (y : List Bool) :
    bitDecode (α := List ℕ) (y ++ [true]) = none := by
  have hend : ∀ qs : List (List Bool),
      (qs.map delimit).flatten = [] ∨ ∃ z, (qs.map delimit).flatten = z ++ [false] := by
    have hdel : ∀ p : List Bool, ∃ w, delimit p = w ++ [false] := by
      intro p
      induction p with
      | nil => exact ⟨[], rfl⟩
      | cons b p ih =>
        obtain ⟨w, hw⟩ := ih
        exact ⟨true :: b :: w, by simp [delimit, hw]⟩
    intro qs
    induction qs with
    | nil => exact Or.inl rfl
    | cons q qs ih =>
      obtain ⟨w, hw⟩ := hdel q
      refine Or.inr ?_
      rcases ih with h | ⟨z, hz⟩
      · exact ⟨w, by simp [hw, h]⟩
      · exact ⟨delimit q ++ z, by simp [hz]⟩
  change (undelimitBlocks (y ++ [true])).bind (·.mapM (bitDecode (α := ℕ))) = none
  cases h : undelimitBlocks (y ++ [true]) with
  | none => rfl
  | some qs =>
    exfalso
    have hq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound h
    rcases hend qs with h0 | ⟨z, hz⟩
    · rw [h0] at hq
      simp at hq
    · rw [hz] at hq
      simpa using (List.append_inj' hq rfl).2

-- A decoded list of numbers is the list of the numbers of its frames.
private theorem eq_frames_of_bitDecode {A : List Bool} {ls : List ℕ}
    (h : bitDecode (α := List ℕ) A = some ls) :
    ∃ ps : List (List Bool), A = (ps.map delimit).flatten ∧ ls = ps.map decodeNat := by
  change (undelimitBlocks A).bind (·.mapM (bitDecode (α := ℕ))) = some ls at h
  obtain ⟨ps, hps, has⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps, ?_⟩
  have hmap : ∀ qs : List (List Bool),
      qs.mapM (bitDecode (α := ℕ)) = some (qs.map decodeNat) := by
    intro qs
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.mapM_cons, ih, List.map_cons]
      rfl
  rw [hmap] at has
  exact (Option.some.inj has).symm

-- The decoder of instances `(lengths, a, b)`, on three frames.
private theorem bitDecode_triple (A B C : List Bool) :
    bitDecode (α := List ℕ × ℕ × ℕ) (delimit A ++ (delimit B ++ C)) =
      (bitDecode (α := List ℕ) A).map fun ls => (ls, decodeNat B, decodeNat C) := by
  rw [bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some]
  rw [bitDecode_prod_eq, undelimit_delimit]
  cases bitDecode (α := List ℕ) A <;> rfl

-- An input that decodes is three frames.
private theorem eq_triple_of_bitDecode {x : List Bool} {i : List ℕ × ℕ × ℕ}
    (h : bitDecode (α := List ℕ × ℕ × ℕ) x = some i) :
    ∃ A B C, x = delimit A ++ (delimit B ++ C) := by
  rw [bitDecode_prod_eq] at h
  obtain ⟨⟨A, R⟩, hu, hR⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ls, hls, hR⟩ := Option.bind_eq_some_iff.mp hR
  obtain ⟨⟨m, D⟩, hmD, hi⟩ := Option.map_eq_some_iff.mp hR
  rw [bitDecode_prod_eq] at hmD
  obtain ⟨⟨B, C⟩, hu', -⟩ := Option.bind_eq_some_iff.mp hmD
  refine ⟨A, B, C, ?_⟩
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu]
  exact congrArg (delimit A ++ ·) ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu')

private theorem fields_triple (A B C : List Bool) :
    lsOf (delimit A ++ (delimit B ++ C)) = A ∧ mOf (delimit A ++ (delimit B ++ C)) = B ∧
      dOf (delimit A ++ (delimit B ++ C)) = C ∧ twoFrames (delimit A ++ (delimit B ++ C)) := by
  simp [lsOf, mOf, dOf, restOf, twoFrames, field_delimit]

private theorem lengths_pos_iff (ps : List (List Bool)) :
    (∀ l ∈ ps.map decodeNat, 0 < l) ↔ ∀ p ∈ ps, p ≠ [] := by
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Nat.pos_iff_ne_zero, ne_eq, FlowShopScheduling.decodeNat_eq_zero_iff]

private theorem multiprocessorSchedulingDec_eq (x : List Bool) :
    multiprocessorSchedulingDec x = BinPacking.binPackingDec (toBinPacking x) := by
  classical
  -- a poisoned lengths frame does not decode
  have hpois : badMarks x ≠ [] → BinPacking.binPackingDec (toBinPacking x) = false := by
    intro hne
    rw [toBinPacking, flagNonempty_eq, ite_eq_right hne]
    simp [BinPacking.binPackingDec, bitDecode_triple, bitDecode_append_true]
  by_cases hbad : badMarks x = []
  · simp only [badMarks, List.append_eq_nil_iff, flagEmpty_eq] at hbad
    obtain ⟨htwo, hmarks, hm, hd⟩ := hbad
    have htwo' : twoFrames x = true := by
      cases h : twoFrames x
      · rw [h] at htwo
        exact absurd htwo (by decide)
      · rfl
    simp only [twoFrames, Bool.and_eq_true, Option.isSome_iff_exists] at htwo'
    obtain ⟨⟨⟨A, R⟩, hu⟩, ⟨⟨B, C⟩, hu'⟩⟩ := htwo'
    have hx : x = delimit A ++ R := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu
    have hR : restOf x = R := by simp [restOf, hx, field_delimit]
    rw [hR] at hu'
    have hR' : R = delimit B ++ C := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hu'
    subst hx hR'
    obtain ⟨hA, hB, hC, -⟩ := fields_triple A B C
    rw [hA] at hmarks
    rw [hB] at hm
    rw [hC] at hd
    have hB0 : B ≠ [] := fun h => by simp [h] at hm
    have hC0 : C ≠ [] := fun h => by simp [h] at hd
    have hflag : flagNonempty (badMarks (delimit A ++ (delimit B ++ C))) = [] := by
      rw [flagNonempty_eq, ite_eq_left]
      simp only [badMarks, fields_triple, flagEmpty_eq, ite_eq_right hB0, ite_eq_right hC0, hmarks]
      rfl
    delta multiprocessorSchedulingDec
    rw [toBinPacking, hflag, List.append_nil, hA, hB, hC]
    simp only [BinPacking.binPackingDec, bitDecode_triple]
    cases hdec : bitDecode (α := List ℕ) A with
    | none => rfl
    | some ls =>
      obtain ⟨ps, rfl, rfl⟩ := eq_frames_of_bitDecode hdec
      have hwf : WellFormed (ps.map decodeNat, decodeNat B, decodeNat C) := by
        refine ⟨(lengths_pos_iff ps).2 ((marks_eq_nil_iff ps).1 hmarks), ?_, ?_⟩
        · exact Nat.pos_of_ne_zero fun h => hB0 ((FlowShopScheduling.decodeNat_eq_zero_iff B).1 h)
        · exact Nat.pos_of_ne_zero fun h => hC0 ((FlowShopScheduling.decodeNat_eq_zero_iff C).1 h)
      simp only [Option.map_some]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, and_iff_right hwf]
      exact feasible_iff_binPackingFeasible _ _ hwf.2.1
  · rw [hpois hbad]
    delta multiprocessorSchedulingDec
    cases hdec : bitDecode (α := MultiprocessorSchedulingInstance) x with
    | none => rfl
    | some i =>
      obtain ⟨A, B, C, rfl⟩ := eq_triple_of_bitDecode hdec
      rw [bitDecode_triple] at hdec
      obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp hdec
      obtain ⟨ps, rfl, rfl⟩ := eq_frames_of_bitDecode hls
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨hpos, hm, hd⟩, -⟩
      apply hbad
      obtain ⟨hA, hB, hC, htwo⟩ := fields_triple ((ps.map delimit).flatten) B C
      simp only [badMarks, hA, hB, hC, htwo, flagEmpty_eq]
      rw [(marks_eq_nil_iff ps).2 ((lengths_pos_iff ps).1 hpos)]
      have hB0 : B ≠ [] := fun h =>
        absurd ((FlowShopScheduling.decodeNat_eq_zero_iff B).2 h) (Nat.pos_iff_ne_zero.mp hm)
      have hC0 : C ≠ [] := fun h =>
        absurd ((FlowShopScheduling.decodeNat_eq_zero_iff C).2 h) (Nat.pos_iff_ne_zero.mp hd)
      simp [hB0, hC0]
      rfl

/-- **MULTIPROCESSOR SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorScheduling_mem_NP :
    multiprocessorSchedulingDec ∈ Cslib.Complexity.NP :=
  mem_NP_of_polyManyOneRed BinPacking.binPacking_mem_NP
    ⟨toBinPacking, isPolyTime_toBinPacking, multiprocessorSchedulingDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling
