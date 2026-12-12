/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.MeteredParkingFunctions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import MathlibExt.Combinatorics.Enumerative.LongMeteredParkingFunctions
import MathlibExt.Combinatorics.Enumerative.MeteredParkingOutcome
import MathlibExt.Combinatorics.Enumerative.MeteredParkingShuffleCount
import MathlibExt.Combinatorics.Enumerative.PollakPartialParkingFunctions

/-!
# Characterization and enumeration of `(m - 2)`-metered parking functions

For `2 < m ≤ n + 1`, a preference word `f : Fin m → Fin n` succeeds under the `(m - 2)`-metered
parking scheme precisely when its middle subword `w = (f 1, ..., f (m - 2))` admits a parking
shuffle parameter `k`, a nested parameter `j` is chosen by cases (`j = 0` when `m = n + 1`, and a
nested shuffle parameter `j` for the low subword below `k` when `m ≤ n`), and the endpoints `f 0`
and `f (m - 1)` satisfy the two-regime condition of Daugherty, Harris, Klein, and McClinton
(Theorem 4). Summing the valid endpoint pairs over these shuffle decompositions yields the closed
formula for `meteredParkingCount (m - 2) m n` (Theorem 5).

## References

* Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking Functions*,
  INTEGERS 25 (2025), Article A73, pp. 1–37, Theorems 4 and 5,
  <https://math.colgate.edu/~integers/z73/z73.pdf>.
-/

namespace MetaMathlibExt

namespace MeteredParkingSubTwo

open Finset

private theorem list_filter_filter {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter p).filter q = l.filter (fun a => p a && q a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih]

private theorem length_filter_ofFn {n : ℕ} (f : Fin n → ℕ) (p : ℕ → Bool) :
    ((List.ofFn f).filter p).length =
      (Finset.univ.filter fun j => p (f j) = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ', ← ih]
    cases p (f 0) <;> simp
    omega

private theorem card_filter_le_of_filter_ofFn {s m' n k t : ℕ} (σ : Fin s → Fin (k - 1))
    (w : Fin m' → Fin n)
    (hσ : List.ofFn (fun i => (σ i : ℕ)) =
      (List.ofFn fun i => (w i : ℕ)).filter (fun x => x + 1 < k)) :
    (Finset.univ.filter fun i : Fin s => t ≤ (σ i : ℕ)).card =
      (Finset.univ.filter fun i : Fin m' => (w i : ℕ) + 1 < k ∧ t ≤ (w i : ℕ)).card := by
  have hlen :
      ((List.ofFn fun i => (σ i : ℕ)).filter (fun x => decide (t ≤ x))).length =
        (((List.ofFn fun i => (w i : ℕ)).filter (fun x => x + 1 < k)).filter
          (fun x => decide (t ≤ x))).length :=
    congrArg (fun l => (l.filter (fun x => decide (t ≤ x))).length) hσ
  rw [list_filter_filter, length_filter_ofFn, length_filter_ofFn] at hlen
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hlen

private theorem ofFn_snoc_nat {m n : ℕ} (g : Fin m → Fin n) (a : Fin n) :
    (List.ofFn fun i => ((Fin.snoc g a : Fin (m + 1) → Fin n) i : ℕ)) =
      (List.ofFn fun i => (g i : ℕ)) ++ [(a : ℕ)] := by
  rw [List.ofFn_succ_last]
  simp

private theorem filterMap_id_map_some (l : List ℕ) : (l.map some).filterMap id = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

private theorem meteredOutcome_prefix_spots {t n len : ℕ} (ht : len ≤ t + 1) (prefs : List ℕ)
    (hlen : prefs.length = len) (hs : none ∉ meteredOutcome t n prefs) :
    ∃ spots : List ℕ, meteredOutcome t n prefs = spots.map some ∧
      spots.length = len ∧ spots.Nodup ∧ spots ⊆ List.range n ∧
      ∀ p (hp : p < len) (hsp : p < spots.length),
        prefs[p]'(hlen ▸ hp) ≤ spots[p]'hsp ∧
          ∀ x, prefs[p]'(hlen ▸ hp) ≤ x → x < spots[p]'hsp → x ∈ spots := by
  obtain ⟨spots, hout, hslen, hnd, hsub⟩ :=
    meteredOutcome_distinct_of_length_le prefs (hlen ▸ ht) hs
  have hslen' : spots.length = len := hslen.trans hlen
  refine ⟨spots, hout, hslen', hnd, hsub, fun p hp hsp => ?_⟩
  have hpp : p < prefs.length := hlen ▸ hp
  have hmap_len : p < (spots.map some).length := by simp [hslen', hp]
  have htake_p : meteredOutcome t n (prefs.take p) = (spots.take p).map some := by
    rw [meteredOutcome_take t n p prefs hpp.le, hout, List.map_take]
  have htake_succ :
      meteredOutcome t n (prefs.take (p + 1)) =
        (spots.take p).map some ++ [some (spots[p]'hsp)] := by
    rw [meteredOutcome_take t n (p + 1) prefs hpp, hout,
      List.take_succ_eq_append_getElem hmap_len, List.map_take, List.getElem_map]
  have hstep :
      meteredOutcome t n (prefs.take (p + 1)) =
        (spots.take p).map some ++
          [(List.range' prefs[p] (n - prefs[p])).find? (fun s => decide (s ∉ spots.take p))] := by
    rw [List.take_succ_eq_append_getElem hpp, meteredOutcome_append_singleton, htake_p]
    have hdrop : ((spots.take p).map some).length - t = 0 := by
      simp only [List.length_map, List.length_take]
      omega
    simp only [hdrop, List.drop_zero, filterMap_id_map_some]
  have hfind :
      (List.range' prefs[p] (n - prefs[p])).find? (fun s => decide (s ∉ spots.take p)) =
        some (spots[p]'hsp) := by
    have heq := List.append_cancel_left (htake_succ.symm.trans hstep)
    exact (List.cons.inj heq).1.symm
  obtain ⟨_, hrange, hbefore⟩ := List.find?_range'_eq_some.mp hfind
  refine ⟨(List.mem_range'_1.mp hrange).1, fun x hlo hhi => ?_⟩
  have hmem_take : x ∈ spots.take p := by
    by_contra hx
    have hf := hbefore x hlo hhi
    simp [hx] at hf
  exact List.mem_of_mem_take hmem_take

-- High preferences `≥ k` occupy all spots in `[k, n)`.
private theorem sub_two_high_occupied {r n k : ℕ} {w : Fin (r + 1) → Fin n}
    (hsh : IsParkingShuffle (r + 1) n k w) (spot : Fin (r + 2) → ℕ)
    (hspot_inj : Function.Injective spot) (hspot_lt : ∀ i, spot i < n)
    (hspot_ge : ∀ i : Fin (r + 1), (w i : ℕ) ≤ spot i.succ) :
    ∀ s, k ≤ s → s < n → ∃ i : Fin (r + 1), spot i.succ = s := by
  let Shi := Finset.univ.filter fun i : Fin (r + 1) => k ≤ (w i : ℕ)
  have hShi_card : Shi.card = n - k := by
    have hShi_eq : Shi = Finset.univ.filter fun i => k < (w i : ℕ) + 1 := by
      ext i
      simp only [Shi, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hShi_eq]
    exact hsh.2.2.1
  have himg_sub : Shi.image (fun i => spot i.succ) ⊆ Finset.Ico k n := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    have hki : k ≤ (w i : ℕ) := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Ico.mpr ⟨hki.trans (hspot_ge i), hspot_lt i.succ⟩
  have himg_eq : Shi.image (fun i => spot i.succ) = Finset.Ico k n := by
    refine Finset.eq_of_subset_of_card_le himg_sub ?_
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => Fin.succ_injective _ (hspot_inj h)),
      hShi_card, Nat.card_Ico]
  intro s hks hsn
  have hs : s ∈ Shi.image (fun i => spot i.succ) := himg_eq ▸ Finset.mem_Ico.mpr ⟨hks, hsn⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
  exact ⟨i, hi⟩

-- In the `f 0 < j` regime with `m ≤ n`, none of the first `m - 1` cars parks in spot `k - 1`.
private theorem sub_two_k_sub_one_not_mem {r n k j : ℕ} (hmn : r + 3 ≤ n)
    (hjIcc : j ∈ Finset.Icc 1 (k - 1)) (g : Fin (r + 2) → Fin n) (w : Fin (r + 1) → Fin n)
    (hw : ∀ i, (g i.succ : ℕ) = (w i : ℕ)) (hsh : IsParkingShuffle (r + 1) n k w)
    (σ : Fin (r + 3 + k - n - 2) → Fin (k - 1))
    (hσ_count : ∀ u, (Finset.univ.filter fun q : Fin (r + 3 + k - n - 2) => u ≤ (σ q : ℕ)).card =
      (Finset.univ.filter fun i : Fin (r + 1) => (w i : ℕ) + 1 < k ∧ u ≤ (w i : ℕ)).card)
    (hsh_σ : IsParkingShuffle (r + 3 + k - n - 2) (k - 1) j σ)
    (h0j : (g 0 : ℕ) + 1 ≤ j) (spots : List ℕ) (hslen : spots.length = r + 2)
    (spot : Fin (r + 2) → ℕ) (hspot_def : ∀ i : Fin (r + 2), spot i = spots[i.val]'(by omega))
    (_hspot_inj : Function.Injective spot) (hspot_ge : ∀ i, (g i : ℕ) ≤ spot i)
    (hspot_barrier : ∀ i {x : ℕ}, x ∉ spots → x < spot i → x < (g i : ℕ)) :
    k - 1 ∉ spots := by
  intro hk1s
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
  have hjk : j ≤ k - 1 := (Finset.mem_Icc.mp hjIcc).2
  have h0k_1 : (g 0 : ℕ) < k - 1 := by omega
  have hlen_le : r + 3 + k - n - 2 + 1 ≤ k - 1 := by omega
  have hlow_pf : IsPartialParkingFunction (r + 3 + k - n - 2 + 1) (k - 1)
      (Fin.cons ⟨(g 0 : ℕ), h0k_1⟩ σ) := by
    have heq := (firstEntrySet_eq_iff_isParkingShuffle hlen_le hjIcc σ).mpr hsh_σ
    have hmem := Finset.ext_iff.mp heq ⟨(g 0 : ℕ), h0k_1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.mpr (Nat.lt_of_succ_le h0j)
  let E := (Finset.range (k - 1)).filter fun u => u ∉ spots
  by_cases hE : E.Nonempty
  · let u := E.max' hE
    have hu_mem := E.max'_mem hE
    have hu_lt : u < k - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hu_mem).1
    have hu_ns : u ∉ spots := (Finset.mem_filter.mp hu_mem).2
    have hIcc_sub : ∀ x ∈ Finset.Icc (u + 1) (k - 1), x ∈ spots := by
      intro x hx
      obtain ⟨_, hx2⟩ := Finset.mem_Icc.mp hx
      rcases eq_or_lt_of_le hx2 with rfl | hxl
      · exact hk1s
      · by_contra hxn
        have hle := E.le_max' x (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxl, hxn⟩)
        change x ≤ u at hle
        omega
    have hcard_ge :
        k - 1 - u ≤
          (if u + 1 ≤ (g 0 : ℕ) then 1 else 0) +
            (Finset.univ.filter fun q : Fin (r + 3 + k - n - 2) =>
              u + 1 ≤ (σ q : ℕ)).card := by
      rw [hσ_count (u + 1)]
      let S0 : Finset (Fin (r + 2)) :=
        Finset.univ.filter fun i => (g i : ℕ) + 1 ≤ k ∧ u + 1 ≤ (g i : ℕ)
      have himg_sup : Finset.Icc (u + 1) (k - 1) ⊆ S0.image spot := by
        intro x hx
        have hxs := hIcc_sub x hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hxs
        let i : Fin (r + 2) := ⟨idx, by omega⟩
        have hsp_eq : spot i = spots[idx]'hidx := hspot_def i
        have hx1 := (Finset.mem_Icc.mp hx).1
        have hx2 := (Finset.mem_Icc.mp hx).2
        refine Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hsp_eq⟩
        · have := hspot_ge i
          omega
        · have := hspot_barrier i hu_ns (by omega)
          omega
      have hS0_le : S0.card ≤ (if u + 1 ≤ (g 0 : ℕ) then 1 else 0) +
          (Finset.univ.filter fun i : Fin (r + 1) =>
            (w i : ℕ) + 1 < k ∧ u + 1 ≤ (w i : ℕ)).card := by
        have hS0' : S0.card =
            (if (g 0 : ℕ) + 1 ≤ k ∧ u + 1 ≤ (g 0 : ℕ) then 1 else 0) +
              (Finset.univ.filter fun i : Fin (r + 1) =>
                (g i.succ : ℕ) + 1 ≤ k ∧ u + 1 ≤ (g i.succ : ℕ)).card := by
          simp only [S0, Finset.card_filter, Fin.sum_univ_succ]
        rw [hS0']
        refine Nat.add_le_add ?_ ?_
        · by_cases h0u : u + 1 ≤ (g 0 : ℕ)
          · simp [h0u, show (g 0 : ℕ) + 1 ≤ k by omega]
          · simp [h0u]
        · refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hne := hsh.1 i
          have hwi := hw i
          exact ⟨by omega, by omega⟩
      have hIcc_card := (Finset.card_le_card himg_sup).trans Finset.card_image_le
      rw [Nat.card_Icc] at hIcc_card
      omega
    by_cases hu1 : u + 1 < k - 1
    · have hbound := (isPartialParkingFunction_cons_iff ⟨(g 0 : ℕ), h0k_1⟩ σ).mp
        hlow_pf ⟨u + 1, hu1⟩
      change (if u + 1 ≤ (g 0 : ℕ) then 1 else 0) +
        (Finset.univ.filter fun q => u + 1 ≤ (σ q : ℕ)).card ≤ k - 1 - (u + 1) at hbound
      omega
    · have hu_eq : u + 1 = k - 1 := by omega
      have h0_lt : ¬ u + 1 ≤ (g 0 : ℕ) := by omega
      have hσ_empty : (Finset.univ.filter fun q : Fin (r + 3 + k - n - 2) =>
          u + 1 ≤ (σ q : ℕ)) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun q _ => ?_
        have := (σ q).isLt
        omega
      rw [ite_eq_right h0_lt, hσ_empty, Finset.card_empty] at hcard_ge
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hk_sub : ∀ x ∈ Finset.range k, x ∈ spots := by
      intro x hx
      rw [Finset.mem_range] at hx
      rcases eq_or_lt_of_le (Nat.le_pred_of_lt hx) with rfl | hxl
      · exact hk1s
      · by_contra hxn
        have hmem : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxl, hxn⟩
        rw [hE] at hmem
        exact Finset.notMem_empty x hmem
    let S0 : Finset (Fin (r + 2)) := Finset.univ.filter fun i => (g i : ℕ) < k
    have hw_card : (Finset.univ.filter fun i : Fin (r + 1) => (w i : ℕ) < k).card =
        r + 1 + k - n := by
      have hw_eq : (Finset.univ.filter fun i : Fin (r + 1) => (w i : ℕ) < k) =
          Finset.univ.filter fun i : Fin (r + 1) => (w i : ℕ) + 1 < k := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hsh.1 i
        exact ⟨fun h => by omega, fun h => by omega⟩
      rw [hw_eq, hsh.2.1]
      omega
    have hS0' : S0.card = (if (g 0 : ℕ) < k then 1 else 0) +
        (Finset.univ.filter fun i : Fin (r + 1) => (w i : ℕ) < k).card := by
      dsimp only [S0]
      rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw i]
    have hS0_card : S0.card ≤ 1 + (r + 1 + k - n) := by
      rw [hS0', hw_card]
      split_ifs <;> omega
    have hrk : Finset.range k ⊆ S0.image spot := by
      intro x hx
      have hxs := hk_sub x hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hxs
      let i : Fin (r + 2) := ⟨idx, by omega⟩
      have hsp_eq : spot i = spots[idx]'hidx := hspot_def i
      have hgi : (g i : ℕ) < k := (hspot_ge i).trans_lt (hsp_eq ▸ Finset.mem_range.mp hx)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩, hsp_eq⟩
    have hcard := (Finset.card_le_card hrk).trans Finset.card_image_le
    rw [Finset.card_range] at hcard
    omega

-- In the `j ≤ f 0 < k` regime with `m ≤ n`, every spot in `(g 0, k)` is occupied.
private theorem sub_two_mid_no_gap {r n k j s : ℕ} (hmn : r + 3 ≤ n)
    (hjIcc : j ∈ Finset.Icc 1 (k - 1)) (g : Fin (r + 2) → Fin n) (w : Fin (r + 1) → Fin n)
    (hw : ∀ i, (g i.succ : ℕ) = (w i : ℕ)) (hsh : IsParkingShuffle (r + 1) n k w)
    (σ : Fin (r + 3 + k - n - 2) → Fin (k - 1))
    (hσ_count : ∀ u, (Finset.univ.filter fun q : Fin (r + 3 + k - n - 2) => u ≤ (σ q : ℕ)).card =
      (Finset.univ.filter fun i : Fin (r + 1) => (w i : ℕ) + 1 < k ∧ u ≤ (w i : ℕ)).card)
    (hsh_σ : IsParkingShuffle (r + 3 + k - n - 2) (k - 1) j σ)
    (hjlt : j < (g 0 : ℕ) + 1) (h0k : (g 0 : ℕ) + 1 ≤ k) (h0s : (g 0 : ℕ) < s) (hsk : s < k)
    (spots : List ℕ) (hslen : spots.length = r + 2) (spot : Fin (r + 2) → ℕ)
    (hspot_def : ∀ i : Fin (r + 2), spot i = spots[i.val]'(by omega))
    (hspot_inj : Function.Injective spot) (hspot_zero : spot 0 = (g 0 : ℕ))
    (hspot_ge : ∀ i, (g i : ℕ) ≤ spot i)
    (hspot_barrier : ∀ i {x : ℕ}, x ∉ spots → x < spot i → x < (g i : ℕ))
    (hspot_jump : ∀ i {x : ℕ}, (g i : ℕ) ≤ x → x < spot i → x ∈ spots) :
    s ∈ spots := by
  by_contra hsns
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
  have hjk : j ≤ k - 1 := (Finset.mem_Icc.mp hjIcc).2
  let E := (Finset.Icc ((g 0 : ℕ) + 1) (k - 1)).filter fun u => u ∉ spots
  have hE : E.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsns⟩⟩
  let u := E.max' hE
  have hu_mem := E.max'_mem hE
  have hu_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hu_mem).1
  have hu_ns : u ∉ spots := (Finset.mem_filter.mp hu_mem).2
  rcases eq_or_lt_of_le hu_Icc.2 with hu_eq | hu_lt
  · have hk1_ns : k - 1 ∉ spots := hu_eq ▸ hu_ns
    have h0k_1 : (g 0 : ℕ) < k - 1 := by omega
    have hlow_pf : IsPartialParkingFunction (r + 3 + k - n - 2 + 1) (k - 1)
        (Fin.cons ⟨(g 0 : ℕ), h0k_1⟩ σ) := by
      rw [isPartialParkingFunction_cons_iff]
      intro t
      change (if (t : ℕ) ≤ (g 0 : ℕ) then 1 else 0) +
        (Finset.univ.filter fun q => (t : ℕ) ≤ (σ q : ℕ)).card ≤ k - 1 - (t : ℕ)
      rw [hσ_count (t : ℕ)]
      let S_t : Finset (Fin (r + 2)) :=
        Finset.univ.filter fun i => (t : ℕ) ≤ (g i : ℕ) ∧ (g i : ℕ) < k - 1
      have hS_t_eq : S_t.card = (if (t : ℕ) ≤ (g 0 : ℕ) then 1 else 0) +
          (Finset.univ.filter fun i : Fin (r + 1) =>
            (w i : ℕ) + 1 < k ∧ (t : ℕ) ≤ (w i : ℕ)).card := by
        have hsplit : S_t.card =
            (if (t : ℕ) ≤ (g 0 : ℕ) ∧ (g 0 : ℕ) < k - 1 then 1 else 0) +
              (Finset.univ.filter fun i : Fin (r + 1) =>
                (t : ℕ) ≤ (g i.succ : ℕ) ∧ (g i.succ : ℕ) < k - 1).card := by
          simp only [S_t, Finset.card_filter, Fin.sum_univ_succ]
        rw [hsplit]
        congr 1
        · by_cases htg : (t : ℕ) ≤ (g 0 : ℕ)
          · simp [htg, h0k_1]
          · simp [htg]
        · congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hwi := hw i
          have hne := hsh.1 i
          exact ⟨fun h => ⟨by omega, by omega⟩, fun h => ⟨by omega, by omega⟩⟩
      have himg_sub : S_t.image spot ⊆ Finset.Ico (t : ℕ) (k - 1) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hti, hik⟩ := (Finset.mem_filter.mp hi).2
        have hle : spot i ≤ k - 1 := by
          by_contra! hgt
          exact hk1_ns (hspot_jump i (by omega) hgt)
        have hne : spot i ≠ k - 1 := fun h => by
          have hmem : spot i ∈ spots := by rw [hspot_def i]; exact List.getElem_mem (by omega)
          exact hk1_ns (h ▸ hmem)
        exact Finset.mem_Ico.mpr ⟨hti.trans (hspot_ge i), lt_of_le_of_ne hle hne⟩
      have hcard := (Finset.card_le_card himg_sub).trans (by rw [Nat.card_Ico])
      rw [Finset.card_image_of_injective _ hspot_inj, hS_t_eq] at hcard
      exact hcard
    have heq := (firstEntrySet_eq_iff_isParkingShuffle (by omega) hjIcc σ).mpr hsh_σ
    have hmem := Finset.ext_iff.mp heq ⟨(g 0 : ℕ), h0k_1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have h0_lt_j : (g 0 : ℕ) < j := hmem.mp hlow_pf
    omega
  · have hIcc_sub : ∀ x ∈ Finset.Icc (u + 1) (k - 1), x ∈ spots := by
      intro x hx
      obtain ⟨_, hx2⟩ := Finset.mem_Icc.mp hx
      by_contra hxn
      have hle := E.le_max' x (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hx2⟩, hxn⟩)
      change x ≤ u at hle
      omega
    have hcard_ge :
        k - 1 - u ≤
          (Finset.univ.filter fun q : Fin (r + 3 + k - n - 2) =>
            u + 1 ≤ (σ q : ℕ)).card := by
      rw [hσ_count (u + 1)]
      let Sw : Finset (Fin (r + 1)) :=
        Finset.univ.filter fun i => (w i : ℕ) + 1 < k ∧ u + 1 ≤ (w i : ℕ)
      have himg_sup :
          Finset.Icc (u + 1) (k - 1) ⊆ Sw.image (fun i => spot i.succ) := by
        intro x hx
        have hxs := hIcc_sub x hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hxs
        have hx1 := (Finset.mem_Icc.mp hx).1
        have hx2 := (Finset.mem_Icc.mp hx).2
        have hidx0 : idx ≠ 0 := by
          intro hz
          subst hz
          have hsp0 : spot 0 = spots[0]'(by omega) := hspot_def 0
          rw [← hsp0, hspot_zero] at hx1
          omega
        obtain ⟨idx', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hidx0
        let i : Fin (r + 1) := ⟨idx', by omega⟩
        have hsp_eq : spot i.succ = spots[idx' + 1]'hidx := hspot_def i.succ
        have hx1' : u + 1 ≤ spot i.succ := by
          have : u + 1 ≤ spots[idx' + 1]'hidx := hx1
          rwa [← hsp_eq] at this
        have hx2' : spot i.succ ≤ k - 1 := by
          have : spots[idx' + 1]'hidx ≤ k - 1 := hx2
          rwa [← hsp_eq] at this
        have hk1 : 1 ≤ k := by
          have := (Finset.mem_Icc.mp hjIcc).1
          have := (Finset.mem_Icc.mp hjIcc).2
          omega
        refine Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hsp_eq⟩
        · have hge := hspot_ge i.succ
          have hne := hsh.1 i
          have hwi := hw i
          omega
        · have hbar := hspot_barrier i.succ hu_ns (by omega)
          have hwi := hw i
          omega
      have hcard := (Finset.card_le_card himg_sup).trans Finset.card_image_le
      rw [Nat.card_Icc] at hcard
      dsimp only [Sw] at hcard
      omega
    by_cases hu1 : u + 1 < k - 1
    · have hsh_bound := hsh_σ.2.2.2.2 (u + 1) (Finset.mem_Ico.mpr ⟨by omega, hu1⟩)
      omega
    · have hu_eq : u + 1 = k - 1 := by omega
      have hσ_empty : (Finset.univ.filter fun q : Fin (r + 3 + k - n - 2) =>
          u + 1 ≤ (σ q : ℕ)) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun q _ => ?_
        have := (σ q).isLt
        omega
      rw [hσ_empty, Finset.card_empty] at hcard_ge
      omega

-- Characterization for `m = r + 3` cars on `n` spots.
private theorem sub_two_iff_aux {r n k j : ℕ} (hmn : r + 3 ≤ n + 1) (f : Fin (r + 3) → Fin n)
    (hk : k ∈ Finset.Icc 1 n)
    (hsh : IsParkingShuffle (r + 1) n k (Fin.tail (Fin.init f)))
    (hj : (r + 3 = n + 1 ∧ j = 0) ∨
      (r + 3 ≤ n ∧ j ∈ Finset.Icc 1 (k - 1) ∧
        ∃ σ : Fin (r + 3 + k - n - 2) → Fin (k - 1),
          List.ofFn (fun i => (σ i : ℕ)) =
            (List.ofFn fun i : Fin (r + 1) =>
              (Fin.tail (Fin.init f) i : ℕ)).filter (fun x => x + 1 < k) ∧
            IsParkingShuffle (r + 3 + k - n - 2) (k - 1) j σ)) :
    IsMeteredParkingFunction (r + 1) f ↔
      ((f 0 : ℕ) + 1 ≤ j ∧ (f (Fin.last (r + 2)) : ℕ) + 1 ≤ k) ∨
        (j < (f 0 : ℕ) + 1 ∧ (f 0 : ℕ) + 1 ≤ k ∧
          (f (Fin.last (r + 2)) : ℕ) ≤ f 0) := by
  let g : Fin (r + 2) → Fin n := Fin.init f
  let w : Fin (r + 1) → Fin n := Fin.tail g
  let a : Fin n := f (Fin.last (r + 2))
  let prefs : List ℕ := List.ofFn fun i => (g i : ℕ)
  have hg0 : (g 0 : ℕ) = (f 0 : ℕ) := rfl
  have hw_def : ∀ i : Fin (r + 1), (g i.succ : ℕ) = (w i : ℕ) := fun _ => rfl
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hf_eq : f = Fin.snoc g a := (Fin.snoc_init_self f).symm
  have hwords : (List.ofFn fun i => (f i : ℕ)) = prefs ++ [(a : ℕ)] := by
    conv_lhs => rw [hf_eq]
    exact ofFn_snoc_nat g a
  have hg_cons : Fin.cons (g 0) w = g := Fin.cons_self_tail g
  have hshuffle_head : IsPartialParkingFunction (r + 2) n g ↔ (g 0 : ℕ) < k := by
    have heq := (firstEntrySet_eq_iff_isParkingShuffle (m' := r + 1) (n := n) (k := k)
      (by omega) hk w).mpr hsh
    have hmem := Finset.ext_iff.mp heq (g 0)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg_cons] at hmem
    exact hmem
  have hg_iff : IsMeteredParkingFunction (r + 1) g ↔ (g 0 : ℕ) < k :=
    (isMeteredParkingFunction_iff_of_le (t := r + 1) (m := r + 2) (n := n)
      (by omega) (by omega) g).trans hshuffle_head
  have hprefix_fail :
      ¬ IsMeteredParkingFunction (r + 1) g → ¬ IsMeteredParkingFunction (r + 1) f := by
    intro hfail hfok
    apply hfail
    rw [isMeteredParkingFunction_iff_none_notMem_meteredOutcome]
    rw [isMeteredParkingFunction_iff_none_notMem_meteredOutcome, hwords,
      meteredOutcome_append_singleton] at hfok
    exact fun h => hfok (List.mem_append_left _ h)
  have hrhs_le_k :
      (((f 0 : ℕ) + 1 ≤ j ∧ (a : ℕ) + 1 ≤ k) ∨
        (j < (f 0 : ℕ) + 1 ∧ (f 0 : ℕ) + 1 ≤ k ∧ (a : ℕ) ≤ f 0)) → (g 0 : ℕ) < k := by
    intro h
    rw [hg0]
    rcases h with ⟨h0, _⟩ | ⟨_, h0, _⟩
    · rcases hj with ⟨_, rfl⟩ | ⟨_, hjIcc, _⟩
      · omega
      · have := (Finset.mem_Icc.mp hjIcc).2
        omega
    · omega
  by_cases h0k : (g 0 : ℕ) < k
  · have hg_ok : none ∉ meteredOutcome (r + 1) n prefs :=
      (isMeteredParkingFunction_iff_none_notMem_meteredOutcome g).mp (hg_iff.mpr h0k)
    obtain ⟨spots, hout, hslen, hnd, hsub, hspec⟩ :=
      meteredOutcome_prefix_spots (t := r + 1) (n := n) (len := r + 2) le_rfl prefs
        (by simp [prefs]) hg_ok
    let spot (i : Fin (r + 2)) : ℕ := spots[i.val]'(by omega)
    have hspot_def : ∀ i : Fin (r + 2), spot i = spots[i.val]'(by omega) := fun _ => rfl
    have hprefs_len : prefs.length = r + 2 := List.length_ofFn
    have hpref_i (i : Fin (r + 2)) : prefs[i.val]'(hprefs_len.symm ▸ i.isLt) = (g i : ℕ) := by
      dsimp only [prefs]
      rw [List.getElem_ofFn]
    have hspot_inj : Function.Injective spot := by
      intro i₁ i₂ heq
      have h12 : (⟨i₁.val, by omega⟩ : Fin spots.length) = ⟨i₂.val, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) heq
      have hval : i₁.val = i₂.val := congrArg (Fin.val (n := spots.length)) h12
      exact Fin.ext hval
    have hspot_lt (i : Fin (r + 2)) : spot i < n :=
      List.mem_range.mp (hsub (List.getElem_mem (by omega)))
    have hspot_ge (i : Fin (r + 2)) : (g i : ℕ) ≤ spot i := by
      have hsp := (hspec i.val i.isLt (by omega)).1
      change prefs[i.val]'(hprefs_len.symm ▸ i.isLt) ≤ spot i at hsp
      rw [hpref_i i] at hsp
      exact hsp
    have hspot_jump (i : Fin (r + 2)) {x : ℕ} (hle : (g i : ℕ) ≤ x) (hxs : x < spot i) :
        x ∈ spots := by
      have hj := (hspec i.val i.isLt (by omega)).2 x
      change prefs[i.val]'(hprefs_len.symm ▸ i.isLt) ≤ x → x < spot i → x ∈ spots at hj
      rw [hpref_i i] at hj
      exact hj hle hxs
    have hspot_barrier (i : Fin (r + 2)) {x : ℕ} (hx : x ∉ spots) (hxs : x < spot i) :
        x < (g i : ℕ) := by
      by_contra! hle
      exact hx (hspot_jump i hle hxs)
    have hspot_zero : spot 0 = (g 0 : ℕ) := by
      have hp0 : meteredOutcome (r + 1) n (prefs.take 1) =
          [if (g 0 : ℕ) < n then some (g 0 : ℕ) else none] := by
        have htake1 : prefs.take 1 = [(g 0 : ℕ)] := by
          refine List.ext_getElem (by simp [prefs]) fun z hz _ => ?_
          have hz0 : z = 0 := by simp at hz; omega
          subst z
          simp [prefs]
        rw [htake1, meteredOutcome_singleton]
      have hout1 : meteredOutcome (r + 1) n (prefs.take 1) = [some (spot 0)] := by
        rw [meteredOutcome_take (r + 1) n 1 prefs (by simp [prefs]), hout]
        refine List.ext_getElem (by simp [hslen]) fun z hz _ => ?_
        have hz0 : z = 0 := by simp at hz; omega
        subst z
        simp [spot]
      rw [hp0, ite_eq_left (g 0).isLt] at hout1
      exact (Option.some.inj (List.cons.inj hout1).1).symm
    let rest : List ℕ := spots.drop 1
    have hrest_mem (x : ℕ) : x ∈ rest ↔ ∃ i : Fin (r + 1), spot i.succ = x := by
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨idx, hidx, rfl⟩
        have hlen_rest : rest.length = r + 1 := by simp [rest, hslen]
        refine ⟨⟨idx, hlen_rest ▸ hidx⟩, ?_⟩
        simp only [rest, List.getElem_drop, spot, Fin.val_succ]
        congr 1
        omega
      · rintro ⟨i, rfl⟩
        have hi : i.val < rest.length := by simp [rest, hslen]; omega
        refine ⟨i.val, hi, ?_⟩
        simp only [rest, List.getElem_drop, spot, Fin.val_succ]
        congr 1
        omega
    have hmem_spots_iff (x : ℕ) : x ∈ spots ↔ x = (g 0 : ℕ) ∨ x ∈ rest := by
      rw [← hspot_zero, List.mem_iff_getElem]
      constructor
      · rintro ⟨idx, hidx, rfl⟩
        cases idx with
        | zero => exact Or.inl rfl
        | succ idx => exact Or.inr ((hrest_mem _).mpr ⟨⟨idx, by omega⟩, rfl⟩)
      · rintro (rfl | h)
        · exact ⟨0, by omega, rfl⟩
        · obtain ⟨i, rfl⟩ := (hrest_mem x).mp h
          exact ⟨i.val + 1, by omega, rfl⟩
    have hzero_not_rest : (g 0 : ℕ) ∉ rest := by
      intro h
      obtain ⟨i, hi⟩ := (hrest_mem _).mp h
      rw [← hspot_zero] at hi
      exact Fin.succ_ne_zero i (hspot_inj hi)
    have hf_iff : IsMeteredParkingFunction (r + 1) f ↔
        ∃ s, (a : ℕ) ≤ s ∧ s < n ∧ s ∉ rest := by
      rw [isMeteredParkingFunction_iff_none_notMem_meteredOutcome, hwords,
        meteredOutcome_append_singleton, List.mem_append, List.mem_singleton, not_or]
      have hdrop : (meteredOutcome (r + 1) n prefs).length - (r + 1) = 1 := by
        simp [hout, hslen]
      have hactive : ((meteredOutcome (r + 1) n prefs).drop
          ((meteredOutcome (r + 1) n prefs).length - (r + 1))).filterMap id = rest := by
        rw [hdrop, hout]
        simp only [← List.map_drop, filterMap_id_map_some]
        rfl
      rw [hactive]
      have hne : (List.range' (a : ℕ) (n - (a : ℕ))).find?
          (fun s => decide (s ∉ rest)) ≠ none ↔ ∃ s, (a : ℕ) ≤ s ∧ s < n ∧ s ∉ rest := by
        rw [ne_eq, List.find?_eq_none]
        simp only [not_forall, not_not, decide_eq_true_eq, List.mem_range'_1]
        constructor
        · rintro ⟨s, ⟨hlo, _⟩, hnr⟩
          exact ⟨s, hlo, by have := a.isLt; omega, hnr⟩
        · rintro ⟨s, hlo, hhi, hnr⟩
          exact ⟨s, ⟨hlo, by omega⟩, hnr⟩
      exact ⟨fun h => hne.mp (Ne.symm h.2), fun h => ⟨hg_ok, Ne.symm (hne.mpr h)⟩⟩
    rw [hf_iff]
    rcases hj with ⟨hn, rfl⟩ | ⟨hmn', hjIcc, σ, hσ, hsh_σ⟩
    · have hn' : n = r + 2 := by omega
      have hfull : ∀ s < n, s ∈ spots := by
        have hsub_fin : spots.toFinset ⊆ Finset.range n := by
          intro s hs
          exact Finset.mem_range.mpr (List.mem_range.mp (hsub (List.mem_toFinset.mp hs)))
        have heq_fin : spots.toFinset = Finset.range n :=
          Finset.eq_of_subset_of_card_le hsub_fin
            (by rw [List.toFinset_card_of_nodup hnd, hslen, Finset.card_range, hn'])
        intro s hs
        exact List.mem_toFinset.mp (heq_fin ▸ Finset.mem_range.mpr hs)
      have hiff_zero : (∃ s, (a : ℕ) ≤ s ∧ s < n ∧ s ∉ rest) ↔ (a : ℕ) ≤ f 0 := by
        constructor
        · rintro ⟨s, has, hsn, hnr⟩
          rcases (hmem_spots_iff s).mp (hfull s hsn) with rfl | hr
          · exact has
          · exact (hnr hr).elim
        · intro haf
          exact ⟨(f 0 : ℕ), haf, (f 0).isLt, hzero_not_rest⟩
      rw [hiff_zero]
      constructor
      · intro haf
        exact Or.inr ⟨Nat.zero_lt_succ _, by rw [← hg0]; omega, haf⟩
      · rintro (⟨h0, _⟩ | ⟨_, _, haf⟩)
        · omega
        · exact haf
    · have hhi_occ : ∀ s, k ≤ s → s < n → s ∈ rest := by
        intro s hks hsn
        exact (hrest_mem s).mpr (sub_two_high_occupied hsh spot hspot_inj hspot_lt
          (fun i => hw_def i ▸ hspot_ge i.succ) s hks hsn)
      have hσ_count (u : ℕ) :
          (Finset.univ.filter fun q : Fin (r + 3 + k - n - 2) => u ≤ (σ q : ℕ)).card =
            (Finset.univ.filter fun i : Fin (r + 1) =>
              (w i : ℕ) + 1 < k ∧ u ≤ (w i : ℕ)).card :=
        card_filter_le_of_filter_ofFn σ w hσ
      by_cases h0j : (g 0 : ℕ) + 1 ≤ j
      · have hk1_not_spots : k - 1 ∉ spots :=
          sub_two_k_sub_one_not_mem hmn' hjIcc g w hw_def hsh σ hσ_count hsh_σ h0j
            spots hslen spot hspot_def hspot_inj hspot_ge hspot_barrier
        have hk1_not_rest : k - 1 ∉ rest :=
          fun h => hk1_not_spots ((hmem_spots_iff (k - 1)).mpr (Or.inr h))
        have hkpos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        constructor
        · rintro ⟨s, has, hsn, hnr⟩
          have hsk : s < k := by
            by_contra! hks
            exact hnr (hhi_occ s hks hsn)
          exact Or.inl ⟨hg0 ▸ h0j, by omega⟩
        · rintro (⟨_, hak⟩ | ⟨hjlt, _, _⟩)
          · exact ⟨k - 1, by omega, by omega, hk1_not_rest⟩
          · rw [← hg0] at hjlt
            omega
      · have hjlt : j < (g 0 : ℕ) + 1 := by omega
        constructor
        · rintro ⟨s, has, hsn, hnr⟩
          have hsk : s < k := by
            by_contra! hks
            exact hnr (hhi_occ s hks hsn)
          by_cases haf : (a : ℕ) ≤ f 0
          · exact Or.inr ⟨hg0 ▸ hjlt, by rw [← hg0]; omega, haf⟩
          · exfalso
            have h0s : (g 0 : ℕ) < s := by rw [hg0]; omega
            have hmem := sub_two_mid_no_gap hmn' hjIcc g w hw_def hsh σ hσ_count hsh_σ
              hjlt (by omega) h0s hsk spots hslen spot hspot_def hspot_inj hspot_zero
              hspot_ge hspot_barrier hspot_jump
            rcases (hmem_spots_iff s).mp hmem with h0 | hr
            · omega
            · exact hnr hr
        · rintro (⟨h0j', _⟩ | ⟨_, _, haf⟩)
          · rw [← hg0] at h0j'
            omega
          · exact ⟨(f 0 : ℕ), haf, (f 0).isLt, hzero_not_rest⟩
  · refine iff_of_false (hprefix_fail (fun h => h0k (hg_iff.mp h))) ?_
    intro h
    exact h0k (hrhs_le_k h)

/-! ### Counting helpers for `meteredParkingCount_sub_two` -/

private theorem list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => False.elim (List.not_mem_nil ((h b).mpr (by simp)))
  | a :: _, [], _, _, h => False.elim (List.not_mem_nil ((h a).mp (by simp)))
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    have hab : a = b := by
      rcases lt_trichotomy a b with hlt | heq | hgt
      · have ha : a ∈ b :: l₂ := (h a).mp (by simp)
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact (lt_irrefl a hlt).elim
        · exact absurd (List.rel_of_pairwise_cons h₂ ha') (not_lt_of_gt hlt)
      · exact heq
      · have hb : b ∈ a :: l₁ := (h b).mpr (by simp)
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact (lt_irrefl b hgt).elim
        · exact absurd (List.rel_of_pairwise_cons h₁ hb') (not_lt_of_gt hgt)
    subst hab
    congr 1
    refine list_eq_of_pairwise_lt h₁.of_cons h₂.of_cons fun x => ?_
    constructor <;> intro hx
    · have hne : x ≠ a := (List.rel_of_pairwise_cons h₁ hx).ne'
      exact (List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
    · have hne : x ≠ a := (List.rel_of_pairwise_cons h₂ hx).ne'
      exact (List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

private theorem map_filter_eq_filter_map {α β : Type*} (l : List α) (g : α → β)
    (q : α → Bool) (p : β → Bool) (hpq : ∀ x ∈ l, q x = p (g x)) :
    (l.filter q).map g = (l.map g).filter p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hpq a (by simp)
    have hl : ∀ x ∈ l, q x = p (g x) := fun x hx => hpq x (by simp [hx])
    cases hqa : q a <;> simp [hqa, hqa ▸ ha.symm, ih hl]

private theorem ofFn_orderIsoOfFin_filter {m' n k : ℕ} (w : Fin m' → Fin n)
    (s : Finset (Fin m')) (hs : (sᶜ : Finset (Fin m')).card = m' - (n - k))
    (hw : ∀ i, i ∈ (sᶜ : Finset (Fin m')) ↔ (w i : ℕ) + 1 < k) :
    List.ofFn (fun j : Fin (m' - (n - k)) =>
      (w ((sᶜ : Finset (Fin m')).orderIsoOfFin hs j : Fin m') : ℕ)) =
      (List.ofFn fun i : Fin m' => (w i : ℕ)).filter (fun x => x + 1 < k) := by
  let t : Finset (Fin m') := sᶜ
  let e := t.orderIsoOfFin hs
  let l₁ : List (Fin m') := List.ofFn fun j => (e j : Fin m')
  let l₂ : List (Fin m') := (List.finRange m').filter fun i => decide (i ∈ t)
  have hl₁ : l₁.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i₁ i₂ h₁ h₂ hlt
    simp only [l₁, List.getElem_ofFn]
    exact e.strictMono hlt
  have hl₂ : l₂.Pairwise (· < ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro i₁ i₂ h₁ h₂ hlt
    simpa [List.getElem_finRange] using hlt
  have hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂ := by
    intro x
    simp only [l₁, l₂, List.mem_ofFn, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).property
    · intro hx
      obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  have heq : l₁ = l₂ := list_eq_of_pairwise_lt hl₁ hl₂ hmem
  have hmap := congrArg (List.map fun i : Fin m' => (w i : ℕ)) heq
  rw [List.map_ofFn] at hmap
  dsimp only [Function.comp_def] at hmap
  rw [hmap, List.ofFn_eq_map (f := fun i : Fin m' => (w i : ℕ)),
    map_filter_eq_filter_map (List.finRange m') (fun i => (w i : ℕ))
      (fun i => decide (i ∈ t)) (fun x => x + 1 < k)]
  intro i _
  congr 1
  exact propext (hw i)

private theorem admissible_heads_interval {r n : ℕ} (π : Fin r → Fin n) (a : Fin n)
    (ha : IsPartialParkingFunction (r + 1) n (Fin.cons a π)) :
    ∃ k ∈ Finset.Icc (a.val + 1) n,
      (Finset.univ.filter fun b : Fin n => IsPartialParkingFunction (r + 1) n (Fin.cons b π)) =
        Finset.univ.filter (fun b : Fin n => b.val < k) := by
  let s := Finset.univ.filter fun b : Fin n => IsPartialParkingFunction (r + 1) n (Fin.cons b π)
  have ham : a ∈ s := (Finset.mem_filter_univ _).mpr ha
  let b := s.max' ⟨a, ham⟩
  have hbm : b ∈ s := Finset.max'_mem _ _
  have hb : IsPartialParkingFunction (r + 1) n (Fin.cons b π) := (Finset.mem_filter.mp hbm).2
  have hab : a ≤ b := Finset.le_max' s a ham
  refine ⟨b.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ hab, b.isLt⟩, ?_⟩
  change s = _
  ext c
  simp only [Finset.mem_filter_univ]
  constructor
  · intro hc
    exact Nat.lt_succ_of_le (Finset.le_max' s c hc)
  · intro hc
    have hcb : c ≤ b := Nat.le_of_lt_succ hc
    apply (Finset.mem_filter_univ _).mpr
    rw [isPartialParkingFunction_cons_iff]
    intro t
    have ht := (isPartialParkingFunction_cons_iff b π).mp hb t
    refine le_trans (Nat.add_le_add_right ?_ _) ht
    by_cases htc : t ≤ c
    · simp [htc, le_trans htc hcb]
    · simp [htc]

private theorem exists_unique_shuffle_of_head {r n : ℕ} (hrn : r + 1 ≤ n)
    (w : Fin r → Fin n) (a : Fin n)
    (ha : IsPartialParkingFunction (r + 1) n (Fin.cons a w)) :
    ∃! k, k ∈ Finset.Icc 1 n ∧ IsParkingShuffle r n k w := by
  obtain ⟨k, hk, heq⟩ := admissible_heads_interval w a ha
  have hk' : k ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩
  refine ⟨k, ⟨hk', (firstEntrySet_eq_iff_isParkingShuffle hrn hk' w).mp heq⟩, ?_⟩
  rintro l ⟨hl, hsh_l⟩
  have heq_l := (firstEntrySet_eq_iff_isParkingShuffle hrn hl w).mpr hsh_l
  have hset := heq.symm.trans heq_l
  by_contra hne
  rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
  · have hmem : (⟨k, lt_of_lt_of_le hlt (Finset.mem_Icc.mp hl).2⟩ : Fin n) ∈
        Finset.univ.filter (fun b : Fin n => b.val < l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    rw [← hset] at hmem
    exact (lt_irrefl k) (Finset.mem_filter.mp hmem).2
  · have hmem : (⟨l, lt_of_lt_of_le hgt (Finset.mem_Icc.mp hk').2⟩ : Fin n) ∈
        Finset.univ.filter (fun b : Fin n => b.val < k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
    rw [hset] at hmem
    exact (lt_irrefl l) (Finset.mem_filter.mp hmem).2

private theorem card_partial {s t : ℕ} (hst : s ≤ t) :
    Fintype.card {f : Fin s → Fin t // IsPartialParkingFunction s t f} =
      if s = 0 then 1 else (t + 1 - s) * (t + 1) ^ (s - 1) := by
  by_cases hs : s = 0
  · subst s
    have h : IsPartialParkingFunction 0 t Fin.elim0 := by intro j; simp
    let : Unique {f : Fin 0 → Fin t // IsPartialParkingFunction 0 t f} :=
      ⟨⟨⟨Fin.elim0, h⟩⟩, fun f => Subtype.ext (funext fun i => i.elim0)⟩
    exact (Fintype.card_unique
      (α := {f : Fin 0 → Fin t // IsPartialParkingFunction 0 t f})).trans
        (ite_eq_left (rfl : (0 : ℕ) = 0)).symm
  · rw [ite_eq_right hs, ← Nat.card_eq_fintype_card]
    exact PollakPartialParking.pollak_partial_parking_functions_card s t (Nat.pos_of_ne_zero hs) hst

private theorem card_full (r : ℕ) :
    Fintype.card {f : Fin r → Fin r // IsParkingFunction r f} = (r + 1) ^ (r - 1) := by
  change Fintype.card {f : Fin r → Fin r // IsPartialParkingFunction r r f} = _
  rw [card_partial le_rfl, Nat.add_sub_cancel_left, one_mul]
  split <;> rename_i hr
  · simp [hr]
  · rfl

private theorem card_filter_restrict {a b : ℕ} (s : Finset (Fin b)) (e : Fin a ≃ ↥s)
    (p : Fin b → Prop) [DecidablePred p] (hp : ∀ i, p i → i ∈ s) :
    (Finset.univ.filter fun i => p (e i)).card = (Finset.univ.filter p).card := by
  refine Finset.card_nbij (fun i => (e i).val) ?_ ?_ ?_
  · intro i hi
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  · intro i _ j _ h
    exact e.injective (Subtype.ext h)
  · intro i hi
    have hpi : p i := by simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] using hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hp i hpi⟩
    have hv : (e j).val = i := congrArg Subtype.val hj
    exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm ▸ hpi⟩), hv⟩

private theorem shuffle_iff_parts {m' n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {s : Finset (Fin m')} (hs : s.card = n - k)
    (el : Fin (m' - (n - k)) ≃ ↥(sᶜ : Finset (Fin m'))) (eh : Fin (n - k) ≃ ↥s)
    (π : Fin m' → Fin n) (a : Fin (m' - (n - k)) → Fin (k - 1))
    (b : Fin (n - k) → Fin (n - k))
    (ha : ∀ i, (π (el i)).val = (a i).val) (hb : ∀ i, (π (eh i)).val = k + (b i).val) :
    IsParkingShuffle m' n k π ↔
      IsPartialParkingFunction (m' - (n - k)) (k - 1) a ∧ IsParkingFunction (n - k) b := by
  have high : ∀ i, i ∈ s ↔ k ≤ (π i).val := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨j, hj⟩ := eh.surjective ⟨i, hi⟩
      have h := hb j
      rw [hj] at h
      simp [hi, h]
    · obtain ⟨j, hj⟩ := el.surjective ⟨i, Finset.mem_compl.mpr hi⟩
      have h := ha j
      rw [hj] at h
      have := (a j).isLt
      simp [hi, h, show ¬ k ≤ (a j).val by omega]
  have low : ∀ i, i ∈ (sᶜ : Finset (Fin m')) ↔ (π i).val < k - 1 := by
    intro i
    by_cases hi : i ∈ s
    · have := (high i).mp hi
      simp [hi, show ¬ (π i).val < k - 1 by omega]
    · obtain ⟨j, hj⟩ := el.surjective ⟨i, Finset.mem_compl.mpr hi⟩
      have h := ha j
      rw [hj] at h
      simp [hi, h, (a j).isLt]
  have gap (i : Fin m') : (π i).val + 1 ≠ k := by
    by_cases hi : i ∈ s
    · have := (high i).mp hi
      omega
    · have := (low i).mp (Finset.mem_compl.mpr hi)
      omega
  have highs : Finset.univ.filter (fun i => k < (π i).val + 1) = s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, high]
    omega
  have lows : Finset.univ.filter (fun i => (π i).val + 1 < k) = sᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, low]
    omega
  have lo_count (j : Fin (k - 1)) :
      (Finset.univ.filter fun i => j ≤ a i).card =
        (Finset.univ.filter fun i => j.val ≤ (π i).val ∧ (π i).val < k - 1).card := by
    have h := card_filter_restrict _ el (fun i => j.val ≤ (π i).val ∧ (π i).val < k - 1)
      (fun i hi => (low i).mpr hi.2)
    simpa only [ha, (a _).isLt, and_true, Fin.le_def] using h
  have hi_count (j : Fin (n - k)) :
      (Finset.univ.filter fun i => j ≤ b i).card =
        (Finset.univ.filter fun i => k + j.val ≤ (π i).val).card := by
    have h := card_filter_restrict _ eh (fun i => k + j.val ≤ (π i).val)
      (fun i hi => (high i).mpr (by omega))
    simpa only [hb, Nat.add_le_add_iff_left, Fin.le_def] using h
  have hlo : (sᶜ : Finset (Fin m')).card = m' + 1 + k - n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hs]
    omega
  unfold IsParkingShuffle IsPartialParkingFunction
  rw [isParkingFunction_iff_card_filter_ge, highs, lows, hs, hlo]
  constructor
  · rintro ⟨_, _, _, hl, hh⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [lo_count]
      exact hl _ j.isLt
    · rw [hi_count, Nat.sub_sub]
      exact hh _ (Finset.mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩)
  · rintro ⟨hl, hh⟩
    refine ⟨gap, rfl, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · exact (lo_count ⟨j, hj⟩).symm ▸ hl ⟨j, hj⟩
    · obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
      let l : Fin (n - k) := ⟨j - k, by omega⟩
      have h := hh l
      rw [hi_count] at h
      have h₁ : k + l.val = j := by dsimp [l]; omega
      have h₂ : n - k - l.val = n - j := by dsimp [l]; omega
      rwa [h₁, h₂] at h

private def shuffleJoin {m' n k : ℕ} (hkn : k ≤ n)
    (s : {s : Finset (Fin m') // s.card = n - k})
    (a : Fin (m' - (n - k)) → Fin (k - 1))
    (b : Fin (n - k) → Fin (n - k)) (i : Fin m') : Fin n :=
  let el : Fin (m' - (n - k)) ≃ ↥(s.valᶜ : Finset (Fin m')) :=
    have hc : (s.valᶜ : Finset (Fin m')).card = m' - (n - k) := by
      rw [Finset.card_compl, Fintype.card_fin, s.property]
    ((s.valᶜ : Finset (Fin m')).orderIsoOfFin hc).toEquiv
  let eh : Fin (n - k) ≃ ↥s.val := (s.val.orderIsoOfFin s.property).toEquiv
  if hi : i ∈ s.val then
    ⟨k + (b (eh.symm ⟨i, hi⟩)).val, by
      have := (b (eh.symm ⟨i, hi⟩)).isLt
      omega⟩
  else
    ⟨(a (el.symm ⟨i, Finset.mem_compl.mpr hi⟩)).val, by
      have := (a (el.symm ⟨i, Finset.mem_compl.mpr hi⟩)).isLt
      omega⟩

private noncomputable def shufflePartsEquiv {m' n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    {s : Finset (Fin m') // s.card = n - k} ×
      ({a : Fin (m' - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a} ×
        {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}) ≃
      {π : Fin m' → Fin n // IsParkingShuffle m' n k π} := by
  let S := {s : Finset (Fin m') // s.card = n - k}
  let A := {a : Fin (m' - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a}
  let B := {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}
  let el (s : S) : Fin (m' - (n - k)) ≃ ↥(s.valᶜ : Finset (Fin m')) :=
    have hc : (s.valᶜ : Finset (Fin m')).card = m' - (n - k) := by
      rw [Finset.card_compl, Fintype.card_fin, s.property]
    ((s.valᶜ : Finset (Fin m')).orderIsoOfFin hc).toEquiv
  let eh (s : S) : Fin (n - k) ≃ ↥s.val := (s.val.orderIsoOfFin s.property).toEquiv
  have join_low (s : S) (a : Fin (m' - (n - k)) → Fin (k - 1))
      (b : Fin (n - k) → Fin (n - k)) (i : Fin (m' - (n - k))) :
      (shuffleJoin hkn s a b (el s i)).val = (a i).val := by
    have hi := Finset.mem_compl.mp (el s i).property
    simp only [shuffleJoin, dite_eq_right hi]
    change (a ((el s).symm (el s i))).val = _
    rw [Equiv.symm_apply_apply]
  have join_high (s : S) (a : Fin (m' - (n - k)) → Fin (k - 1))
      (b : Fin (n - k) → Fin (n - k)) (i : Fin (n - k)) :
      (shuffleJoin hkn s a b (eh s i)).val = k + (b i).val := by
    simp only [shuffleJoin, dite_eq_left (eh s i).property]
    change k + (b ((eh s).symm (eh s i))).val = _
    rw [Equiv.symm_apply_apply]
  let assemble (v : S × (A × B)) : {π : Fin m' → Fin n // IsParkingShuffle m' n k π} :=
    ⟨shuffleJoin hkn v.1 v.2.1 v.2.2,
      (shuffle_iff_parts hk hkn v.1.property (el v.1) (eh v.1) _ _ _
        (join_low v.1 _ _) (join_high v.1 _ _)).mpr ⟨v.2.1.property, v.2.2.property⟩⟩
  have high_indices (v : S × (A × B)) :
      Finset.univ.filter (fun i => k ≤ ((assemble v).val i).val) = v.1.val := by
    ext i
    change (i ∈ Finset.univ.filter fun j =>
      k ≤ (shuffleJoin hkn v.1 v.2.1 v.2.2 j).val) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shuffleJoin]
    split <;> rename_i hi
    · simp [hi]
    · have := (v.2.1.val ((el v.1).symm ⟨i, Finset.mem_compl.mpr hi⟩)).isLt
      exact iff_of_false (by dsimp; omega) hi
  refine Equiv.ofBijective assemble ⟨?_, ?_⟩
  · rintro ⟨s, a, b⟩ ⟨s', a', b'⟩ h
    have heq : s = s' := Subtype.ext ((high_indices ⟨s, a, b⟩).symm.trans
      ((congrArg (fun v => Finset.univ.filter fun i => k ≤ (v.val i).val) h).trans
        (high_indices ⟨s', a', b'⟩)))
    subst s'
    have hal : a = a' := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact (join_low s a b i).symm.trans ((congrArg (fun v => (v.val (el s i)).val) h).trans
        (join_low s a' b' i))
    have hbh : b = b' := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact Nat.add_left_cancel ((join_high s a b i).symm.trans
        ((congrArg (fun v => (v.val (eh s i)).val) h).trans (join_high s a' b' i)))
    rw [hal, hbh]
  · rintro ⟨π, hπ⟩
    have hshape := hπ
    unfold IsParkingShuffle at hshape
    obtain ⟨hgap, _, hcard, _, _⟩ := hshape
    let s : S := ⟨Finset.univ.filter fun i => k ≤ (π i).val, by
      have hs_eq : Finset.univ.filter (fun i => k ≤ (π i).val) =
          Finset.univ.filter (fun i => k < (π i).val + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hs_eq]
      exact hcard⟩
    have mem_high (i : Fin (n - k)) : k ≤ (π (eh s i)).val :=
      (Finset.mem_filter.mp (eh s i).property).2
    have mem_low (i : Fin (m' - (n - k))) : (π (el s i)).val < k - 1 := by
      have hl := Finset.mem_compl.mp (el s i).property
      change ¬ (el s i).val ∈ Finset.univ.filter (fun i => k ≤ (π i).val) at hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have := hgap (el s i)
      omega
    let a (i : Fin (m' - (n - k))) : Fin (k - 1) := ⟨(π (el s i)).val, mem_low i⟩
    let b (i : Fin (n - k)) : Fin (n - k) := ⟨(π (eh s i)).val - k, by
      have hlt := (π (eh s i)).isLt
      have := mem_high i
      omega⟩
    have hb (i : Fin (n - k)) : (π (eh s i)).val = k + (b i).val := by
      dsimp [b]
      have := mem_high i
      omega
    have hparts := (shuffle_iff_parts hk hkn s.property (el s) (eh s) π a b (fun _ => rfl) hb).mp hπ
    refine ⟨⟨s, ⟨a, hparts.1⟩, ⟨b, hparts.2⟩⟩, Subtype.ext ?_⟩
    funext i
    by_cases hi : i ∈ s.val
    · obtain ⟨j, hj⟩ := (eh s).surjective ⟨i, hi⟩
      have hji := congrArg Subtype.val hj
      change ((eh s j).val : Fin m') = i at hji
      rw [← hji]
      apply Fin.ext
      exact (join_high s a b j).trans (hb j).symm
    · obtain ⟨j, hj⟩ := (el s).surjective ⟨i, Finset.mem_compl.mpr hi⟩
      have hji := congrArg Subtype.val hj
      change ((el s j).val : Fin m') = i at hji
      rw [← hji]
      exact Fin.ext (join_low s a b j)

private theorem shufflePartsEquiv_filter {m' n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (s : {s : Finset (Fin m') // s.card = n - k})
    (a : {a : Fin (m' - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a})
    (b : {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}) :
    List.ofFn (fun i => (a.val i : ℕ)) =
      (List.ofFn fun i => ((shufflePartsEquiv hk hkn ⟨s, a, b⟩).val i : ℕ)).filter
        (fun x => x + 1 < k) := by
  let w := (shufflePartsEquiv hk hkn ⟨s, a, b⟩).val
  have hw_eq : w = shuffleJoin hkn s a.val b.val := rfl
  have hc : (s.valᶜ : Finset (Fin m')).card = m' - (n - k) := by
    rw [Finset.card_compl, Fintype.card_fin, s.property]
  let e := (s.valᶜ : Finset (Fin m')).orderIsoOfFin hc
  have ha_eq (j : Fin (m' - (n - k))) : (w (e j : Fin m') : ℕ) = (a.val j : ℕ) := by
    rw [hw_eq]
    have hnc : (e j : Fin m') ∉ s.val := Finset.mem_compl.mp (e j).property
    simp only [shuffleJoin, dite_eq_right hnc]
    change (a.val (e.toEquiv.symm (e.toEquiv j))).val = _
    rw [Equiv.symm_apply_apply]
  have hw_mem (i : Fin m') : i ∈ (s.valᶜ : Finset (Fin m')) ↔ (w i : ℕ) + 1 < k := by
    by_cases hi : i ∈ s.val
    · have hw_ge : k ≤ (w i : ℕ) := by
        rw [hw_eq]
        simp only [shuffleJoin, dite_eq_left hi]
        exact Nat.le_add_right k _
      simp [Finset.mem_compl, hi, show ¬ (w i : ℕ) + 1 < k by omega]
    · have hw_lt : (w i : ℕ) < k - 1 := by
        rw [hw_eq]
        simp only [shuffleJoin, dite_eq_right hi]
        exact (a.val _).isLt
      simp [Finset.mem_compl, hi, show (w i : ℕ) + 1 < k by omega]
  have hfn : (fun j : Fin (m' - (n - k)) => (a.val j : ℕ)) =
      fun j => (w (e j : Fin m') : ℕ) := funext fun j => (ha_eq j).symm
  rw [hfn]
  exact ofFn_orderIsoOfFin_filter w s.val hc hw_mem

private theorem zero_shuffle_witness {z r n k0 : ℕ} (hz : z = 0) (_hk0 : 2 ≤ k0)
    {w : Fin (r + 1) → Fin n}
    (hw_empty : (Finset.univ.filter fun i : Fin (r + 1) => (w i : ℕ) + 1 < k0).card = 0) :
    ∃ σ : Fin z → Fin (k0 - 1),
      List.ofFn (fun i => (σ i : ℕ)) =
        (List.ofFn fun i : Fin (r + 1) => (w i : ℕ)).filter (fun x => x + 1 < k0) ∧
        IsParkingShuffle z (k0 - 1) (k0 - 1) σ := by
  subst hz
  have hnil : (List.ofFn fun i : Fin (r + 1) => (w i : ℕ)).filter (fun x => x + 1 < k0) =
      [] := by
    rw [← List.length_eq_zero_iff, length_filter_ofFn]
    simpa only [decide_eq_true_eq] using hw_empty
  rw [hnil]
  refine ⟨Fin.elim0, by simp, fun i => i.elim0, ?_, ?_, fun _ _ => by simp, fun _ ht => by
    simp only [Finset.mem_Ico] at ht; omega⟩ <;> simp

private theorem shuffle_cast_exists {z₁ z₂ m' n k j : ℕ} (hz : z₁ = z₂)
    (a : Fin z₁ → Fin (k - 1)) (w : Fin m' → Fin n)
    (hlist : List.ofFn (fun i => (a i : ℕ)) =
      (List.ofFn fun i => (w i : ℕ)).filter (fun x => x + 1 < k))
    (hsh : IsParkingShuffle z₁ (k - 1) j a) :
    ∃ σ : Fin z₂ → Fin (k - 1),
      List.ofFn (fun i => (σ i : ℕ)) =
        (List.ofFn fun i => (w i : ℕ)).filter (fun x => x + 1 < k) ∧
        IsParkingShuffle z₂ (k - 1) j σ := by
  subst hz
  exact ⟨a, hlist, hsh⟩

private theorem sum_range_succ_eq_choose_two (t : ℕ) :
    ∑ a ∈ Finset.range t, (a + 1) = (t + 1).choose 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (t + 1) 1, Nat.choose_one_right,
      show (t + 1).choose (1 + 1) = (t + 1).choose 2 from rfl]
    omega

private theorem choose_two_le_mul {j k : ℕ} (hjk : j ≤ k) :
    (j + 1).choose 2 ≤ j * k := by
  rw [← sum_range_succ_eq_choose_two]
  calc
    ∑ a ∈ Finset.range j, (a + 1) ≤ ∑ _ ∈ Finset.range j, k :=
      Finset.sum_le_sum fun a ha => by rw [Finset.mem_range] at ha; omega
    _ = j * k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem card_pair_cond {n k j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n =>
      ((p.1 : ℕ) + 1 ≤ j ∧ (p.2 : ℕ) + 1 ≤ k) ∨
        (j < (p.1 : ℕ) + 1 ∧ (p.1 : ℕ) + 1 ≤ k ∧ (p.2 : ℕ) ≤ (p.1 : ℕ))).card =
      (k + 1).choose 2 + (j * k - (j + 1).choose 2) := by
  have card_lt (t : ℕ) (htn : t ≤ n) :
      (Finset.univ.filter fun b : Fin n => (b : ℕ) < t).card = t := by
    conv_rhs => rw [← Finset.card_range t]
    refine Finset.card_bij (fun b _ => (b : ℕ)) ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
    · intro b₁ _ b₂ _ h
      exact Fin.ext h
    · intro x hx
      have hxt : x < t := Finset.mem_range.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hxt htn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩, rfl⟩
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow (a : Fin n) :
      (∑ b : Fin n, if ((a : ℕ) + 1 ≤ j ∧ (b : ℕ) + 1 ≤ k) ∨
          (j < (a : ℕ) + 1 ∧ (a : ℕ) + 1 ≤ k ∧ (b : ℕ) ≤ (a : ℕ)) then 1 else 0) =
        if (a : ℕ) + 1 ≤ j then k else if (a : ℕ) + 1 ≤ k then (a : ℕ) + 1 else 0 := by
    by_cases haj : (a : ℕ) + 1 ≤ j
    · rw [ite_eq_left haj]
      have hsimp : ∀ b : Fin n, (((a : ℕ) + 1 ≤ j ∧ (b : ℕ) + 1 ≤ k) ∨
          (j < (a : ℕ) + 1 ∧ (a : ℕ) + 1 ≤ k ∧ (b : ℕ) ≤ (a : ℕ))) ↔ (b : ℕ) < k := by
        intro b; omega
      simp_rw [hsimp, ← Finset.card_filter]
      exact card_lt k hkn
    · rw [ite_eq_right haj]
      by_cases hak : (a : ℕ) + 1 ≤ k
      · rw [ite_eq_left hak]
        have hsimp : ∀ b : Fin n, (((a : ℕ) + 1 ≤ j ∧ (b : ℕ) + 1 ≤ k) ∨
            (j < (a : ℕ) + 1 ∧ (a : ℕ) + 1 ≤ k ∧ (b : ℕ) ≤ (a : ℕ))) ↔
              (b : ℕ) < (a : ℕ) + 1 := by
          intro b; omega
        simp_rw [hsimp, ← Finset.card_filter]
        exact card_lt ((a : ℕ) + 1) (hak.trans hkn)
      · rw [ite_eq_right hak]
        exact Finset.sum_eq_zero fun b _ => ite_eq_right (by omega)
  simp_rw [hrow]
  let S := Finset.univ.filter fun a : Fin n => (a : ℕ) < k
  have hsum_filt :
      (∑ a : Fin n, if (a : ℕ) + 1 ≤ j then k else if (a : ℕ) + 1 ≤ k then (a : ℕ) + 1 else 0) =
        ∑ a ∈ S, if (a : ℕ) + 1 ≤ j then k else (a : ℕ) + 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (fun a : Fin n => (a : ℕ) < k)]
    have hzero : (∑ a ∈ Finset.univ.filter (fun a : Fin n => ¬(a : ℕ) < k),
        if (a : ℕ) + 1 ≤ j then k else if (a : ℕ) + 1 ≤ k then (a : ℕ) + 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hna : ¬(a : ℕ) < k := (Finset.mem_filter.mp ha).2
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : (a : ℕ) < k := (Finset.mem_filter.mp ha).2
    by_cases haj : (a : ℕ) + 1 ≤ j
    · rw [ite_eq_left haj, ite_eq_left haj]
    · rw [ite_eq_right haj, ite_eq_right haj, ite_eq_left (by omega)]
  have hsum_range :
      (∑ a ∈ S, if (a : ℕ) + 1 ≤ j then k else (a : ℕ) + 1) =
        ∑ a ∈ Finset.range k, if a + 1 ≤ j then k else a + 1 := by
    refine Finset.sum_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · intro a₁ _ a₂ _ h
      exact Fin.ext h
    · intro x hx
      have hxk : x < k := Finset.mem_range.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hxk hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩, rfl⟩
    · intro _ _
      rfl
  rw [hsum_filt, hsum_range]
  have hsplit : Finset.range k = Finset.range j ∪ Finset.Ico j k := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j k) :=
    Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hx hy
      omega
  rw [hsplit, Finset.sum_union hdisj]
  have hs1 : (∑ a ∈ Finset.range j, if a + 1 ≤ j then k else a + 1) = j * k := by
    calc
      _ = ∑ _ ∈ Finset.range j, k :=
        Finset.sum_congr rfl fun a ha => by
          rw [Finset.mem_range] at ha; rw [ite_eq_left (by omega)]
      _ = j * k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hs2 : (∑ a ∈ Finset.Ico j k, if a + 1 ≤ j then k else a + 1) =
      (k + 1).choose 2 - (j + 1).choose 2 := by
    have hcongr : (∑ a ∈ Finset.Ico j k, if a + 1 ≤ j then k else a + 1) =
        ∑ a ∈ Finset.Ico j k, (a + 1) :=
      Finset.sum_congr rfl fun a ha => by
        rw [Finset.mem_Ico] at ha
        rw [ite_eq_right (by omega)]
    rw [hcongr]
    have hsum_all := Finset.sum_union hdisj (f := fun a => a + 1)
    rw [← hsplit, sum_range_succ_eq_choose_two, sum_range_succ_eq_choose_two] at hsum_all
    omega
  rw [hs1, hs2]
  have hle := choose_two_le_mul hjk
  have hsub_le : (j + 1).choose 2 ≤ (k + 1).choose 2 := by
    rw [← sum_range_succ_eq_choose_two, ← sum_range_succ_eq_choose_two]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hjk)
  omega

private theorem count_split_shuffles {r n : ℕ} (hmn : r + 3 ≤ n + 1) :
    meteredParkingCount (r + 1) (r + 3) n =
      ∑ k ∈ Finset.Icc 1 n, ∑ w ∈ Finset.univ.filter (fun w : Fin (r + 1) → Fin n =>
          IsParkingShuffle (r + 1) n k w),
        (Finset.univ.filter fun p : Fin n × Fin n =>
          IsMeteredParkingFunction (r + 1) (Fin.snoc (Fin.cons p.1 w) p.2)).card := by
  classical
  let pairCount (w : Fin (r + 1) → Fin n) : ℕ :=
    (Finset.univ.filter fun p : Fin n × Fin n =>
      IsMeteredParkingFunction (r + 1) (Fin.snoc (Fin.cons p.1 w) p.2)).card
  let Sh (k : ℕ) : Finset (Fin (r + 1) → Fin n) :=
    Finset.univ.filter fun w => IsParkingShuffle (r + 1) n k w
  change meteredParkingCount (r + 1) (r + 3) n = ∑ k ∈ Finset.Icc 1 n, ∑ w ∈ Sh k, pairCount w
  let splitEquiv :
      {f : Fin (r + 3) → Fin n // IsMeteredParkingFunction (r + 1) f} ≃
        {q : (Fin (r + 1) → Fin n) × (Fin n × Fin n) //
          IsMeteredParkingFunction (r + 1) (Fin.snoc (Fin.cons q.2.1 q.1) q.2.2)} :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨(Fin.tail (Fin.init f), (f 0, f (Fin.last (r + 2)))), by
          have h0 : f 0 = Fin.init f 0 := rfl
          rwa [h0, Fin.cons_self_tail (Fin.init f), Fin.snoc_init_self f]⟩
      invFun := fun ⟨q, hq⟩ => ⟨Fin.snoc (Fin.cons q.2.1 q.1) q.2.2, hq⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (by
        dsimp only
        have h0 : f 0 = Fin.init f 0 := rfl
        rw [h0, Fin.cons_self_tail (Fin.init f), Fin.snoc_init_self f])
      right_inv := fun ⟨⟨w, a, b⟩, _⟩ => Subtype.ext (by
        dsimp only
        have ha : (Fin.snoc (Fin.cons a w) b : Fin (r + 3) → Fin n) 0 = a := by
          rw [show (0 : Fin (r + 3)) = Fin.castSucc (0 : Fin (r + 2)) from Fin.ext rfl,
            Fin.snoc_castSucc, Fin.cons_zero]
        have hlast : (Fin.snoc (Fin.cons a w) b : Fin (r + 3) → Fin n) (Fin.last (r + 2)) = b :=
          Fin.snoc_last ..
        have hw' : Fin.tail (Fin.init (Fin.snoc (Fin.cons a w) b : Fin (r + 3) → Fin n)) = w := by
          rw [Fin.init_snoc, Fin.tail_cons]
        exact Prod.ext hw' (Prod.ext ha hlast)) }
  have hsplit :
      meteredParkingCount (r + 1) (r + 3) n = ∑ w : Fin (r + 1) → Fin n, pairCount w := by
    rw [meteredParkingCount, ← Fintype.card_subtype, Fintype.card_congr splitEquiv,
      Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [pairCount]
    rw [Finset.card_filter]
  have hcover : ∀ w : Fin (r + 1) → Fin n, pairCount w ≠ 0 →
      ∃! k, k ∈ Finset.Icc 1 n ∧ w ∈ Sh k := by
    intro w hw0
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hw0)
    have hm_ok := (Finset.mem_filter.mp hp).2
    have hg_ok : IsMeteredParkingFunction (r + 1) (Fin.cons p.1 w) := by
      rw [isMeteredParkingFunction_iff_none_notMem_meteredOutcome] at hm_ok ⊢
      rw [ofFn_snoc_nat (Fin.cons p.1 w) p.2, meteredOutcome_append_singleton] at hm_ok
      exact fun h => hm_ok (List.mem_append_left _ h)
    have hpf : IsPartialParkingFunction (r + 2) n (Fin.cons p.1 w) :=
      (isMeteredParkingFunction_iff_of_le (t := r + 1) (m := r + 2) (n := n)
        (by omega) (by omega) _).mp hg_ok
    simpa only [Sh, Finset.mem_filter, Finset.mem_univ, true_and] using
      exists_unique_shuffle_of_head (by omega) w p.1 hpf
  have hdisj : (↑(Finset.Icc 1 n) : Set ℕ).PairwiseDisjoint Sh := by
    intro k hk l hl hne
    change Disjoint (Sh k) (Sh l)
    rw [Finset.disjoint_left]
    intro w hwk hwl
    have heq1 := (firstEntrySet_eq_iff_isParkingShuffle (by omega) hk w).mpr
      (Finset.mem_filter.mp hwk).2
    have heq2 := (firstEntrySet_eq_iff_isParkingShuffle (by omega) hl w).mpr
      (Finset.mem_filter.mp hwl).2
    have heq := heq1.symm.trans heq2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (⟨k, lt_of_lt_of_le hlt (Finset.mem_Icc.mp hl).2⟩ : Fin n) ∈
          Finset.univ.filter (fun b : Fin n => b.val < l) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [← heq] at hmem
      exact (lt_irrefl k) (Finset.mem_filter.mp hmem).2
    · have hmem : (⟨l, lt_of_lt_of_le hgt (Finset.mem_Icc.mp hk).2⟩ : Fin n) ∈
          Finset.univ.filter (fun b : Fin n => b.val < k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [heq] at hmem
      exact (lt_irrefl l) (Finset.mem_filter.mp hmem).2
  rw [hsplit, ← Finset.sum_biUnion hdisj]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro w _ hwn
  by_contra hw0
  obtain ⟨k, ⟨hk, hwk⟩, _⟩ := hcover w hw0
  exact hwn (Finset.mem_biUnion.mpr ⟨k, hk, hwk⟩)

private theorem pairCount_eq_of_sub_two_iff {r n k j : ℕ} (hmn : r + 3 ≤ n + 1)
    (hk : k ∈ Finset.Icc 1 n) {w : Fin (r + 1) → Fin n} (hw : IsParkingShuffle (r + 1) n k w)
    (hj : (r + 3 = n + 1 ∧ j = 0) ∨
      (r + 3 ≤ n ∧ j ∈ Finset.Icc 1 (k - 1) ∧
        ∃ σ : Fin (r + 3 + k - n - 2) → Fin (k - 1),
          List.ofFn (fun i => (σ i : ℕ)) =
            (List.ofFn fun i : Fin (r + 1) => (w i : ℕ)).filter (fun x => x + 1 < k) ∧
            IsParkingShuffle (r + 3 + k - n - 2) (k - 1) j σ))
    (hjk : j ≤ k) :
    (Finset.univ.filter fun p : Fin n × Fin n =>
        IsMeteredParkingFunction (r + 1) (Fin.snoc (Fin.cons p.1 w) p.2)).card =
      (k + 1).choose 2 + (j * k - (j + 1).choose 2) := by
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [← card_pair_cond hjk hkn]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let f : Fin (r + 3) → Fin n := Fin.snoc (Fin.cons p.1 w) p.2
  have h0 : f 0 = p.1 := by
    dsimp [f]
    rw [Fin.snoc_apply_zero, Fin.cons_zero]
  have hlast : f (Fin.last (r + 2)) = p.2 := Fin.snoc_last ..
  have hw_eq : Fin.tail (Fin.init f) = w := by
    dsimp [f]
    rw [Fin.init_snoc, Fin.tail_cons]
  have hsh' : IsParkingShuffle (r + 1) n k (Fin.tail (Fin.init f)) := by
    rw [hw_eq]
    exact hw
  have hj' : (r + 3 = n + 1 ∧ j = 0) ∨
      (r + 3 ≤ n ∧ j ∈ Finset.Icc 1 (k - 1) ∧
        ∃ σ : Fin (r + 3 + k - n - 2) → Fin (k - 1),
          List.ofFn (fun i => (σ i : ℕ)) =
            (List.ofFn fun i : Fin (r + 1) =>
              (Fin.tail (Fin.init f) i : ℕ)).filter (fun x => x + 1 < k) ∧
            IsParkingShuffle (r + 3 + k - n - 2) (k - 1) j σ) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2, σ, hσ1, hσ2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2, σ, (by rw [hw_eq]; exact hσ1), hσ2⟩
  simpa only [h0, hlast] using sub_two_iff_aux hmn f hk hsh' hj'

private theorem count_sub_two_case_eq {r n : ℕ} (hmn_eq : r + 3 = n + 1) :
    meteredParkingCount (r + 1) (r + 3) n =
      (n + 2 - (r + 3)) ^ 2 * (r + 2) ^ r +
        ∑ k ∈ Finset.Icc (n + 3 - (r + 3)) n,
          (r + 1).choose (n - k) * (n - k + 1) ^ (n - k - 1) *
            ((k + 1).choose 2 * (n + 2 - (r + 3)) * k ^ (r + 3 + k - n - 3) +
              (k * (n + 1 - (r + 3)) - (n + 2 - (r + 3)).choose 2) *
                (k + (r + 3) - n - 1) ^ (k + (r + 3) - n - 3) +
              ∑ j ∈ Finset.Ico (n + 2 - (r + 3)) k,
                (j * k - (j + 1).choose 2) * (r + 3 + k - 2 - n).choose (k - 1 - j) *
                  (n + 1 - (r + 3)) * j ^ (j + (r + 3) - 2 - n) * (k - j) ^ (k - j - 2)) := by
  let pairCount (w : Fin (r + 1) → Fin n) : ℕ :=
    (Finset.univ.filter fun p : Fin n × Fin n =>
      IsMeteredParkingFunction (r + 1) (Fin.snoc (Fin.cons p.1 w) p.2)).card
  let Sh (k : ℕ) : Finset (Fin (r + 1) → Fin n) :=
    Finset.univ.filter fun w => IsParkingShuffle (r + 1) n k w
  have hn_eq : n = r + 2 := by omega
  have hterm_zero :
      ∀ k : ℕ,
        (k * (n + 1 - (r + 3)) - (n + 2 - (r + 3)).choose 2) *
            (k + (r + 3) - n - 1) ^ (k + (r + 3) - n - 3) +
          ∑ j ∈ Finset.Ico (n + 2 - (r + 3)) k,
            (j * k - (j + 1).choose 2) * (r + 3 + k - 2 - n).choose (k - 1 - j) *
              (n + 1 - (r + 3)) * j ^ (j + (r + 3) - 2 - n) * (k - j) ^ (k - j - 2) = 0 := by
    intro k
    have h0 : n + 1 - (r + 3) = 0 := by omega
    simp [h0]
  have hIcc1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [count_split_shuffles (by omega)]
  change ∑ k ∈ Finset.Icc 1 n, ∑ w ∈ Sh k, pairCount w = _
  rw [hIcc1, Finset.sum_insert hnot1]
  have hpair1 : ∀ w ∈ Sh 1, pairCount w = 1 := fun w hw => by
    have h := pairCount_eq_of_sub_two_iff (by omega) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      (Finset.mem_filter.mp hw).2 (Or.inl ⟨hmn_eq, rfl⟩) (Nat.zero_le 1)
    simpa using h
  have hcard1 : (Sh 1).card = (r + 2) ^ r := by
    have h := isParkingShuffle_card (m' := r + 1) (n := n) (k := 1) (by omega)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h
    simpa only [Sh, show r + 1 + 1 = r + 2 by omega, Nat.add_sub_cancel] using h
  have hsum1 : ∑ w ∈ Sh 1, pairCount w = (n + 2 - (r + 3)) ^ 2 * (r + 2) ^ r := by
    rw [Finset.sum_congr rfl hpair1, Finset.sum_const, Nat.nsmul_eq_mul, mul_one, hcard1,
      show n + 2 - (r + 3) = 1 by omega, one_pow, one_mul]
  rw [hsum1]
  congr 1
  rw [show n + 3 - (r + 3) = 2 by omega]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hpairk : ∀ w ∈ Sh k, pairCount w = (k + 1).choose 2 := fun w hw => by
    have h := pairCount_eq_of_sub_two_iff (by omega) (Finset.mem_Icc.mpr ⟨by omega, hkn⟩)
      (Finset.mem_filter.mp hw).2 (Or.inl ⟨hmn_eq, rfl⟩) (Nat.zero_le k)
    simpa using h
  have hcardk : (Sh k).card =
      (r + 1).choose (n - k) * (n - k + 1) ^ (n - k - 1) * k ^ (r + 3 + k - n - 3) := by
    have h := isParkingShuffle_card (m' := r + 1) (n := n) (k := k) (by omega)
      (Finset.mem_Icc.mpr ⟨by omega, hkn⟩)
    rw [ite_eq_left (by omega)] at h
    rw [show n - (r + 1 + 1) + 1 = 1 by omega, mul_one,
      show r + 1 + 1 + k - n - 2 = r + 3 + k - n - 3 by omega] at h
    change (Sh k).card = _ at h
    rw [h]
    ac_rfl
  have hS_k :
      (k + 1).choose 2 * (n + 2 - (r + 3)) * k ^ (r + 3 + k - n - 3) +
        (k * (n + 1 - (r + 3)) - (n + 2 - (r + 3)).choose 2) *
          (k + (r + 3) - n - 1) ^ (k + (r + 3) - n - 3) +
        ∑ j ∈ Finset.Ico (n + 2 - (r + 3)) k,
          (j * k - (j + 1).choose 2) * (r + 3 + k - 2 - n).choose (k - 1 - j) *
            (n + 1 - (r + 3)) * j ^ (j + (r + 3) - 2 - n) * (k - j) ^ (k - j - 2) =
        (k + 1).choose 2 * k ^ (r + 3 + k - n - 3) := by
    rw [add_assoc, hterm_zero k, add_zero, show n + 2 - (r + 3) = 1 by omega, mul_one]
  rw [Finset.sum_congr rfl hpairk, Finset.sum_const, Nat.nsmul_eq_mul, hcardk, hS_k]
  ac_rfl

private theorem count_sub_two_case_lt {r n : ℕ} (hmn' : r + 3 ≤ n) :
    meteredParkingCount (r + 1) (r + 3) n =
      (n + 2 - (r + 3)) ^ 2 * (r + 2) ^ r +
        ∑ k ∈ Finset.Icc (n + 3 - (r + 3)) n,
          (r + 1).choose (n - k) * (n - k + 1) ^ (n - k - 1) *
            ((k + 1).choose 2 * (n + 2 - (r + 3)) * k ^ (r + 3 + k - n - 3) +
              (k * (n + 1 - (r + 3)) - (n + 2 - (r + 3)).choose 2) *
                (k + (r + 3) - n - 1) ^ (k + (r + 3) - n - 3) +
              ∑ j ∈ Finset.Ico (n + 2 - (r + 3)) k,
                (j * k - (j + 1).choose 2) * (r + 3 + k - 2 - n).choose (k - 1 - j) *
                  (n + 1 - (r + 3)) * j ^ (j + (r + 3) - 2 - n) * (k - j) ^ (k - j - 2)) := by
  classical
  let pairCount (w : Fin (r + 1) → Fin n) : ℕ :=
    (Finset.univ.filter fun p : Fin n × Fin n =>
      IsMeteredParkingFunction (r + 1) (Fin.snoc (Fin.cons p.1 w) p.2)).card
  let Sh (k : ℕ) : Finset (Fin (r + 1) → Fin n) :=
    Finset.univ.filter fun w => IsParkingShuffle (r + 1) n k w
  let k0 := n + 2 - (r + 3)
  have hk0_ge : 2 ≤ k0 := by dsimp [k0]; omega
  have hk0_le : k0 ≤ n := by dsimp [k0]; omega
  have hIcc_lt : ∀ k ∈ Finset.Ico 1 k0, (Sh k).card = 0 := by
    intro k hk
    have hk_mem := Finset.mem_Ico.mp hk
    have h := isParkingShuffle_card (m' := r + 1) (n := n) (k := k) (by omega)
      (Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.le.trans hk0_le⟩)
    rw [ite_eq_right (by dsimp [k0] at hk_mem; omega),
      ite_eq_right (by dsimp [k0] at hk_mem; omega)] at h
    exact h
  have hIcc_split :
      Finset.Icc 1 n = Finset.Ico 1 k0 ∪ insert k0 (Finset.Icc (n + 3 - (r + 3)) n) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
    dsimp [k0]
    omega
  have hIcc_disj : Disjoint (Finset.Ico 1 k0) (insert k0 (Finset.Icc (n + 3 - (r + 3)) n)) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 => by
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc] at hk1 hk2
      dsimp [k0] at hk1 hk2
      omega
  have hk0_not : k0 ∉ Finset.Icc (n + 3 - (r + 3)) n := by
    simp only [Finset.mem_Icc]
    dsimp [k0]
    omega
  rw [count_split_shuffles (by omega)]
  change ∑ k ∈ Finset.Icc 1 n, ∑ w ∈ Sh k, pairCount w = _
  rw [hIcc_split, Finset.sum_union hIcc_disj]
  have hzero_low : ∑ k ∈ Finset.Ico 1 k0, ∑ w ∈ Sh k, pairCount w = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hSk : Sh k = ∅ := Finset.card_eq_zero.mp (hIcc_lt k hk)
    rw [hSk, Finset.sum_empty]
  rw [hzero_low, zero_add, Finset.sum_insert hk0_not]
  have hk0_term : ∑ w ∈ Sh k0, pairCount w = k0 ^ 2 * (r + 2) ^ r := by
    have hpair0 : ∀ w ∈ Sh k0, pairCount w = k0 ^ 2 := fun w hw => by
      have hempty : (Finset.univ.filter fun i : Fin (r + 1) => (w i : ℕ) + 1 < k0).card = 0 := by
        have hw_sh := (Finset.mem_filter.mp hw).2
        rw [hw_sh.2.1]
        dsimp [k0]
        omega
      have hσ0 := zero_shuffle_witness (z := r + 3 + k0 - n - 2) (by dsimp [k0]; omega)
        hk0_ge hempty
      have hj0 : (r + 3 = n + 1 ∧ k0 - 1 = 0) ∨
          (r + 3 ≤ n ∧ k0 - 1 ∈ Finset.Icc 1 (k0 - 1) ∧ _) :=
        Or.inr ⟨hmn', Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hσ0⟩
      have h := pairCount_eq_of_sub_two_iff (by omega) (Finset.mem_Icc.mpr ⟨by omega, hk0_le⟩)
        (Finset.mem_filter.mp hw).2 hj0 (by omega)
      have h1 := Nat.choose_succ_succ' k0 1
      have h2 := Nat.choose_one_right k0
      have h4 : k0.choose 2 ≤ (k0 - 1) * k0 := by
        simpa only [show k0 - 1 + 1 = k0 by omega] using
          choose_two_le_mul (j := k0 - 1) (k := k0) (by omega)
      have h5 : k0 * k0 = (k0 - 1) * k0 + k0 := by
        cases k0 with
        | zero => omega
        | succ t => simp [Nat.succ_mul]
      have hch : (k0 + 1).choose 2 + ((k0 - 1) * k0 - (k0 - 1 + 1).choose 2) = k0 ^ 2 := by
        rw [show k0 - 1 + 1 = k0 by omega, sq, h5, h1, h2,
          show k0.choose (1 + 1) = k0.choose 2 from rfl]
        have := h4
        omega
      exact h.trans hch
    have hcard0 : (Sh k0).card = (r + 2) ^ r := by
      have h := isParkingShuffle_card (m' := r + 1) (n := n) (k := k0) (by omega)
        (Finset.mem_Icc.mpr ⟨by omega, hk0_le⟩)
      rw [ite_eq_right (by dsimp [k0]; omega), ite_eq_left (by dsimp [k0]; omega)] at h
      simpa only [Sh, show r + 1 + 1 = r + 2 by omega, Nat.add_sub_cancel] using h
    rw [Finset.sum_congr rfl hpair0, Finset.sum_const, Nat.nsmul_eq_mul, hcard0, mul_comm]
  rw [hk0_term]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_mem := Finset.mem_Icc.mp hk
  have hk_ge : n + 3 - (r + 3) ≤ k := hk_mem.1
  have hk_le : k ≤ n := hk_mem.2
  have hk2 : 2 ≤ k := by omega
  have hk_pos : 0 < k := by omega
  let Sh_low (j : ℕ) : Finset (Fin (r + 1 - (n - k)) → Fin (k - 1)) :=
    Finset.univ.filter fun a => IsParkingShuffle (r + 1 - (n - k)) (k - 1) j a
  let Aset : Finset (Fin (r + 1 - (n - k)) → Fin (k - 1)) :=
    Finset.univ.filter fun a => IsPartialParkingFunction (r + 1 - (n - k)) (k - 1) a
  have hA_part :
      ∀ a ∈ Aset, ∃! j, j ∈ Finset.Icc 1 (k - 1) ∧ a ∈ Sh_low j := by
    intro a ha
    have hapf := (Finset.mem_filter.mp ha).2
    have h0 : IsPartialParkingFunction (r + 1 - (n - k) + 1) (k - 1)
        (Fin.cons ⟨0, by omega⟩ a) := by
      rw [isPartialParkingFunction_cons_iff]
      intro t
      by_cases ht0 : (t : ℕ) = 0
      · have htle : t ≤ ⟨0, by omega⟩ := Fin.le_def.mpr (by omega)
        rw [ite_eq_left htle]
        have hval0 : (t : ℕ) = 0 := ht0
        rw [hval0, Nat.sub_zero]
        have hle : (Finset.univ.filter fun i : Fin (r + 1 - (n - k)) =>
            t ≤ a i).card ≤ r + 1 - (n - k) :=
          (Finset.card_filter_le (Finset.univ : Finset (Fin (r + 1 - (n - k)))) _).trans
            (by rw [Finset.card_univ, Fintype.card_fin])
        omega
      · have hnt : ¬ t ≤ ⟨0, by omega⟩ := fun h => ht0 (Nat.le_zero.mp h)
        rw [ite_eq_right hnt, zero_add]
        exact hapf t
    simpa only [Sh_low, Finset.mem_filter, Finset.mem_univ, true_and] using
      exists_unique_shuffle_of_head (by omega) a ⟨0, by omega⟩ h0
  have hSh_low_sub : ∀ j ∈ Finset.Icc 1 (k - 1), Sh_low j ⊆ Aset := by
    intro j hj a ha
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hjle := (Finset.mem_Icc.mp hj).2
    have heq := (firstEntrySet_eq_iff_isParkingShuffle (by omega) hj a).mpr
      (Finset.mem_filter.mp ha).2
    have hmem := Finset.ext_iff.mp heq ⟨0, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hcons : IsPartialParkingFunction (r + 1 - (n - k) + 1) (k - 1)
        (Fin.cons ⟨0, by omega⟩ a) := hmem.mpr hj1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => ?_⟩
    have ht := (isPartialParkingFunction_cons_iff ⟨0, by omega⟩ a).mp hcons t
    omega
  have hSh_low_disj : (↑(Finset.Icc 1 (k - 1)) : Set ℕ).PairwiseDisjoint Sh_low := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (Sh_low j₁) (Sh_low j₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    obtain ⟨_, _, huniq⟩ := hA_part a (hSh_low_sub j₁ hj₁ ha₁)
    exact hne ((huniq j₁ ⟨hj₁, ha₁⟩).trans (huniq j₂ ⟨hj₂, ha₂⟩).symm)
  have hA_eq_biUnion : Aset = (Finset.Icc 1 (k - 1)).biUnion Sh_low := by
    ext a
    rw [Finset.mem_biUnion]
    constructor
    · intro ha
      obtain ⟨j, ⟨hj1, hj2⟩, _⟩ := hA_part a ha
      exact ⟨j, hj1, hj2⟩
    · rintro ⟨j, hj, ha⟩
      exact hSh_low_sub j hj ha
  let Sset : Finset (Finset (Fin (r + 1))) := Finset.univ.filter fun s => s.card = n - k
  let Bset : Finset (Fin (n - k) → Fin (n - k)) :=
    Finset.univ.filter fun b => IsParkingFunction (n - k) b
  let eW : {s : Finset (Fin (r + 1)) // s.card = n - k} ×
      ({a : Fin (r + 1 - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a} ×
        {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}) ≃
      {w : Fin (r + 1) → Fin n // IsParkingShuffle (r + 1) n k w} :=
    shufflePartsEquiv hk_pos hk_le
  have hsum_Sh :
      ∑ w ∈ Sh k, pairCount w =
        Sset.card * Bset.card *
          ∑ j ∈ Finset.Icc 1 (k - 1),
            (Sh_low j).card * ((k + 1).choose 2 + (j * k - (j + 1).choose 2)) := by
    have h1 : ∑ w ∈ Sh k, pairCount w =
        ∑ x : {s : Finset (Fin (r + 1)) // s.card = n - k} ×
            ({a : Fin (r + 1 - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a} ×
              {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}),
          pairCount (eW x).val := by
      symm
      refine Finset.sum_bij (fun x _ => (eW x).val) ?_ ?_ ?_ ?_
      · intro x _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eW x).property⟩
      · intro x₁ _ x₂ _ h
        exact eW.injective (Subtype.ext h)
      · intro w hw
        exact ⟨eW.symm ⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _,
          congrArg Subtype.val (eW.apply_symm_apply _)⟩
      · intro _ _
        rfl
    rw [h1]
    simp_rw [Fintype.sum_prod_type]
    have hconst (s : {s : Finset (Fin (r + 1)) // s.card = n - k})
        (a : {a : Fin (r + 1 - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a})
        (b : {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}) :
        pairCount (eW ⟨s, a, b⟩).val =
          if j_of : ∃ j ∈ Finset.Icc 1 (k - 1), a.val ∈ Sh_low j then
            let j := j_of.choose
            (k + 1).choose 2 + (j * k - (j + 1).choose 2)
          else 0 := by
      obtain ⟨j, ⟨hj_mem, ha_j⟩, _⟩ :=
        hA_part a.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
      have hex : ∃ j ∈ Finset.Icc 1 (k - 1), a.val ∈ Sh_low j := ⟨j, hj_mem, ha_j⟩
      rw [dite_eq_left hex]
      have hj'_spec := hex.choose_spec
      have hσ_ex := shuffle_cast_exists (by omega : r + 1 - (n - k) = r + 3 + k - n - 2)
        a.val (eW ⟨s, a, b⟩).val (shufflePartsEquiv_filter hk_pos hk_le s a b)
        (Finset.mem_filter.mp hj'_spec.2).2
      exact pairCount_eq_of_sub_two_iff (by omega) (Finset.mem_Icc.mpr ⟨by omega, hk_le⟩)
        (eW ⟨s, a, b⟩).property (Or.inr ⟨hmn', hj'_spec.1, hσ_ex⟩)
        ((Finset.mem_Icc.mp hj'_spec.1).2.trans (Nat.sub_le k 1))
    have hinner (s : {s : Finset (Fin (r + 1)) // s.card = n - k})
        (a : {a : Fin (r + 1 - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a}) :
        (∑ b : {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b},
          pairCount (eW ⟨s, a, b⟩).val) =
          Bset.card *
            (∑ j ∈ Finset.Icc 1 (k - 1),
              if a.val ∈ Sh_low j then
                (k + 1).choose 2 + (j * k - (j + 1).choose 2)
              else 0) := by
      obtain ⟨j₀, ⟨hj₀_mem, ha_j₀⟩, hj₀_uniq⟩ :=
        hA_part a.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
      have hex : ∃ j ∈ Finset.Icc 1 (k - 1), a.val ∈ Sh_low j := ⟨j₀, hj₀_mem, ha_j₀⟩
      have hsum_j :
          (∑ j ∈ Finset.Icc 1 (k - 1),
            if a.val ∈ Sh_low j then (k + 1).choose 2 + (j * k - (j + 1).choose 2) else 0) =
            (k + 1).choose 2 + (hex.choose * k - (hex.choose + 1).choose 2) := by
        rw [Finset.sum_eq_single hex.choose]
        · rw [ite_eq_left hex.choose_spec.2]
        · intro j hj hne
          have : a.val ∉ Sh_low j := fun h =>
            hne ((hj₀_uniq j ⟨hj, h⟩).trans (hj₀_uniq hex.choose hex.choose_spec).symm)
          rw [ite_eq_right this]
        · intro hmem
          exact (hmem hex.choose_spec.1).elim
      rw [hsum_j]
      have hb_const : ∀ b : {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b},
          pairCount (eW ⟨s, a, b⟩).val =
            (k + 1).choose 2 + (hex.choose * k - (hex.choose + 1).choose 2) := by
        intro b
        rw [hconst s a b, dite_eq_left hex]
      simp_rw [hb_const, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
      rw [show Fintype.card {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b} =
          Bset.card by rw [Fintype.card_subtype], mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ,
      show Fintype.card {s : Finset (Fin (r + 1)) // s.card = n - k} = Sset.card by
        rw [Fintype.card_subtype], Nat.nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [Finset.sum_comm]
    have hfib (j : ℕ) (hj_mem : j ∈ Finset.Icc 1 (k - 1)) :
        (∑ a : {a : Fin (r + 1 - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a},
          if a.val ∈ Sh_low j then (k + 1).choose 2 + (j * k - (j + 1).choose 2) else 0) =
          (Sh_low j).card * ((k + 1).choose 2 + (j * k - (j + 1).choose 2)) := by
      rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter fun
          a : {a : Fin (r + 1 - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a} =>
          a.val ∈ Sh_low j).card = (Sh_low j).card := by
        refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
        · intro a ha
          exact (Finset.mem_filter.mp ha).2
        · intro a₁ _ a₂ _ h
          exact Subtype.ext h
        · intro a ha
          have haA := hSh_low_sub j hj_mem ha
          exact ⟨⟨a, (Finset.mem_filter.mp haA).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      rw [Finset.sum_const, hcard, Nat.nsmul_eq_mul]
    exact Finset.sum_congr rfl hfib
  have hSset : Sset.card = (r + 1).choose (n - k) := by
    dsimp [Sset]
    rw [← Fintype.card_subtype, Fintype.card_finset_len, Fintype.card_fin]
  have hBset : Bset.card = (n - k + 1) ^ (n - k - 1) := by
    dsimp [Bset]
    rw [← Fintype.card_subtype, card_full]
  rw [hsum_Sh, hSset, hBset]
  congr 1
  have hsum_split :
      (∑ j ∈ Finset.Icc 1 (k - 1),
        (Sh_low j).card * ((k + 1).choose 2 + (j * k - (j + 1).choose 2))) =
        (k + 1).choose 2 * (n + 2 - (r + 3)) * k ^ (r + 3 + k - n - 3) +
          ∑ j ∈ Finset.Icc 1 (k - 1), (Sh_low j).card * (j * k - (j + 1).choose 2) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_mul, ← Finset.card_biUnion hSh_low_disj, ← hA_eq_biUnion]
    have hA_card : Aset.card = (n + 2 - (r + 3)) * k ^ (r + 3 + k - n - 3) := by
      dsimp [Aset]
      rw [← Fintype.card_subtype, card_partial (by omega), ite_eq_right (by omega)]
      rw [show k - 1 + 1 = k by omega, show k - (r + 1 - (n - k)) = n + 2 - (r + 3) by omega,
        show r + 1 - (n - k) - 1 = r + 3 + k - n - 3 by omega]
    rw [hA_card, mul_comm, ← mul_assoc]
  rw [hsum_split]
  conv_rhs => rw [add_assoc]
  congr 1
  let j_mid := n + 1 - (r + 3)
  have hj_mid_ge : 1 ≤ j_mid := by dsimp [j_mid]; omega
  have hJ_split :
      Finset.Icc 1 (k - 1) =
        Finset.Ico 1 j_mid ∪ insert j_mid (Finset.Ico (n + 2 - (r + 3)) k) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
    dsimp [j_mid]
    omega
  have hJ_disj : Disjoint (Finset.Ico 1 j_mid) (insert j_mid (Finset.Ico (n + 2 - (r + 3)) k)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [Finset.mem_Ico, Finset.mem_insert] at hj1 hj2
      dsimp [j_mid] at hj1 hj2
      omega
  have hj_mid_not : j_mid ∉ Finset.Ico (n + 2 - (r + 3)) k := by
    simp only [Finset.mem_Ico]
    dsimp [j_mid]
    omega
  rw [hJ_split, Finset.sum_union hJ_disj]
  have hJ_zero :
      (∑ j ∈ Finset.Ico 1 j_mid, (Sh_low j).card * (j * k - (j + 1).choose 2)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_mem := Finset.mem_Ico.mp hj
    have hcard_j := isParkingShuffle_card (m' := r + 1 - (n - k)) (n := k - 1) (k := j)
      (by omega) (Finset.mem_Icc.mpr ⟨hj_mem.1, by dsimp [j_mid] at hj_mem; omega⟩)
    rw [ite_eq_right (by dsimp [j_mid] at hj_mem; omega),
      ite_eq_right (by dsimp [j_mid] at hj_mem; omega)] at hcard_j
    change (Sh_low j).card = 0 at hcard_j
    rw [hcard_j, zero_mul]
  rw [hJ_zero, zero_add, Finset.sum_insert hj_mid_not]
  have hJ_mid :
      (Sh_low j_mid).card * (j_mid * k - (j_mid + 1).choose 2) =
        (k * (n + 1 - (r + 3)) - (n + 2 - (r + 3)).choose 2) *
          (k + (r + 3) - n - 1) ^ (k + (r + 3) - n - 3) := by
    have hcard_m := isParkingShuffle_card (m' := r + 1 - (n - k)) (n := k - 1) (k := j_mid)
      (by omega) (Finset.mem_Icc.mpr ⟨hj_mid_ge, by dsimp [j_mid]; omega⟩)
    rw [ite_eq_right (by dsimp [j_mid]; omega), ite_eq_left (by dsimp [j_mid]; omega)] at hcard_m
    change (Sh_low j_mid).card = _ at hcard_m
    rw [hcard_m, show r + 1 - (n - k) + 1 = k + (r + 3) - n - 1 by omega,
      show k + (r + 3) - n - 1 - 2 = k + (r + 3) - n - 3 by omega,
      show j_mid + 1 = n + 2 - (r + 3) by dsimp [j_mid]; omega,
      show j_mid * k = k * (n + 1 - (r + 3)) by dsimp [j_mid]; exact Nat.mul_comm _ _, mul_comm]
  rw [hJ_mid]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_mem := Finset.mem_Ico.mp hj
  have hcard_j := isParkingShuffle_card (m' := r + 1 - (n - k)) (n := k - 1) (k := j)
    (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [ite_eq_left (by omega)] at hcard_j
  change (Sh_low j).card = _ at hcard_j
  rw [hcard_j, show r + 1 - (n - k) = r + 3 + k - 2 - n by omega,
    show k - 1 - (r + 3 + k - 2 - n + 1) + 1 = n + 1 - (r + 3) by omega,
    show r + 3 + k - 2 - n + 1 + j - (k - 1) - 2 = j + (r + 3) - 2 - n by omega,
    show k - 1 - j + 1 = k - j by omega, show k - 1 - j - 1 = k - j - 2 by omega]
  ac_rfl

end MeteredParkingSubTwo

open MeteredParkingSubTwo

/-- **Characterization of $(m-2)$-metered parking functions.** Let $2 < m \le n + 1$,
$f : \{0, \dots, m-1\} \to \{0, \dots, n-1\}$, $1 \le k \le n$ and $j \in \mathbb{N}$. Write
$\mathrm{Sh}_p(q - 1, N - q)$ for the set of $(p, N)$-parking-function shuffles with parameter
$q$, words of length $p - 1$ with entries in $\{0, \dots, N-1\}$. Suppose that the middle word
$w = (f(1), \dots, f(m-2))$ lies in $\mathrm{Sh}_{m-1}(k - 1, n - k)$, and that either
$m = n + 1$ and $j = 0$, or $m \le n$, $1 \le j \le k - 1$ and the subsequence $\sigma$ of the
entries of $w$ that are less than $k - 1$, a word of length $m + k - n - 2$ with entries in
$\{0, \dots, k-2\}$, lies in $\mathrm{Sh}_{m+k-n-1}(j - 1, k - 1 - j)$. Then $f$ is an
$(m-2)$-metered parking function if and only if either $f(0) < j$ and $f(m-1) < k$, or
$j \le f(0) < k$ and $f(m-1) \le f(0)$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Theorem 4 (`integers-2025-A73-thm-4`). -/
public theorem isMeteredParkingFunction_sub_two_iff {m n k j : ℕ} (hm : 2 < m)
    (hmn : m ≤ n + 1) (f : Fin m → Fin n) (hk : k ∈ Finset.Icc 1 n)
    (hsh : IsParkingShuffle (m - 2) n k fun i => f ⟨(i : ℕ) + 1, by have := i.2; omega⟩)
    (hj : (m = n + 1 ∧ j = 0) ∨
      (m ≤ n ∧ j ∈ Finset.Icc 1 (k - 1) ∧
        ∃ σ : Fin (m + k - n - 2) → Fin (k - 1),
          List.ofFn (fun i => (σ i : ℕ)) =
              (List.ofFn fun i : Fin (m - 2) =>
                (f ⟨(i : ℕ) + 1, by have := i.2; omega⟩ : ℕ)).filter (fun x => x + 1 < k) ∧
            IsParkingShuffle (m + k - n - 2) (k - 1) j σ)) :
    IsMeteredParkingFunction (m - 2) f ↔
      ((f ⟨0, by omega⟩ : ℕ) + 1 ≤ j ∧ (f ⟨m - 1, by omega⟩ : ℕ) + 1 ≤ k) ∨
        (j < (f ⟨0, by omega⟩ : ℕ) + 1 ∧ (f ⟨0, by omega⟩ : ℕ) + 1 ≤ k ∧
          (f ⟨m - 1, by omega⟩ : ℕ) ≤ f ⟨0, by omega⟩) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have hw : (fun i : Fin (r + 1) => f ⟨(i : ℕ) + 1, by have := i.2; omega⟩) =
      Fin.tail (Fin.init f) := by
    funext i
    exact congrArg f (Fin.ext rfl)
  have hsh' : IsParkingShuffle (r + 1) n k (Fin.tail (Fin.init f)) := hw ▸ hsh
  have hj' : (r + 3 = n + 1 ∧ j = 0) ∨
      (r + 3 ≤ n ∧ j ∈ Finset.Icc 1 (k - 1) ∧
        ∃ σ : Fin (r + 3 + k - n - 2) → Fin (k - 1),
          List.ofFn (fun i => (σ i : ℕ)) =
            (List.ofFn fun i : Fin (r + 1) =>
              (Fin.tail (Fin.init f) i : ℕ)).filter (fun x => x + 1 < k) ∧
            IsParkingShuffle (r + 3 + k - n - 2) (k - 1) j σ) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2, σ, hσ1, hσ2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2, σ, (by rw [← hw]; exact hσ1), hσ2⟩
  have h0 (p : 0 < r + 3) : (⟨0, p⟩ : Fin (r + 3)) = 0 := Fin.ext rfl
  have hlast (p : r + 3 - 1 < r + 3) : (⟨r + 3 - 1, p⟩ : Fin (r + 3)) = Fin.last (r + 2) :=
    Fin.ext rfl
  rw [show r + 3 - 2 = r + 1 from rfl]
  simp_rw [h0, hlast]
  exact sub_two_iff_aux hmn f hk hsh' hj'

/-- **Closed form for (m-2)-metered parking functions.** Let $m, n$ be natural numbers with
$2 < m \le n + 1$. Then the number $\mathrm{mpf}_{m,n}(m-2)$ of $(m-2)$-metered
$(m, n)$-parking functions is
$$(n-m+2)^2 (m-1)^{m-3} + \sum_{k=n-m+3}^{n} \binom{m-2}{n-k} (n-k+1)^{n-k-1} S_k,$$
where
$$S_k = \binom{k+1}{2}(n-m+2)\, k^{m-n+k-3} +
\left(k(n-m+1) - \binom{n-m+2}{2}\right)(k-n+m-1)^{k-n+m-3} +
\sum_{j=n-m+2}^{k-1} \left(jk - \binom{j+1}{2}\right) \binom{m-2-n+k}{k-1-j} (n-m+1)\,
j^{j+m-2-n} (k-j)^{k-j-2}.$$
Every subtraction is nonnegative on the summation ranges except in the exponents of the bases
$n - k + 1$ (at $k = n$) and $k - j$ (at $j = k - 1$), which equal $1$ there, so the formula is
the same with exponents truncated at $0$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Theorem 5 (`integers-2025-A73-thm-5`). -/
public theorem meteredParkingCount_sub_two {m n : ℕ} (hm : 2 < m) (hmn : m ≤ n + 1) :
    meteredParkingCount (m - 2) m n =
      (n + 2 - m) ^ 2 * (m - 1) ^ (m - 3) +
        ∑ k ∈ Finset.Icc (n + 3 - m) n,
          (m - 2).choose (n - k) * (n - k + 1) ^ (n - k - 1) *
            ((k + 1).choose 2 * (n + 2 - m) * k ^ (m + k - n - 3) +
              (k * (n + 1 - m) - (n + 2 - m).choose 2) * (k + m - n - 1) ^ (k + m - n - 3) +
              ∑ j ∈ Finset.Ico (n + 2 - m) k,
                (j * k - (j + 1).choose 2) * (m + k - 2 - n).choose (k - 1 - j) * (n + 1 - m) *
                  j ^ (j + m - 2 - n) * (k - j) ^ (k - j - 2)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  rcases eq_or_lt_of_le hmn with hmn_eq | hmn_lt
  · exact count_sub_two_case_eq hmn_eq
  · exact count_sub_two_case_lt (Nat.lt_succ_iff.mp hmn_lt)

end MetaMathlibExt
