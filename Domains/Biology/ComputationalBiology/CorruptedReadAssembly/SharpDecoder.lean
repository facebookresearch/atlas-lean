/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CorruptedReadAssembly.GreedyDecoder
public import Domains.Biology.ComputationalBiology.CorruptedReadAssembly.SharpShift

/-!
# A greedy decoder with adaptive cuts (development module)

Like `greedyDecoder`, but each accepted read `B` is cut at a position `v` minimizing the edit
distance of the current read's last `m` letters to `B.take v`. With sharp windows, each step adds
at most `3 e` to the potential `ed + 2 σ`, where `σ` is the corruption of the current read's last
`m` letters.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Finset Cslib.Algorithms.Lean

variable {α : Type*} [DecidableEq α]

-- A cut `v ≤ |w|` minimizing `ed (u, w.take v)`.
noncomputable def bestCut (u w : List α) : ℕ :=
  Classical.choose (Finset.exists_min_image (range (w.length + 1))
    (fun v => (editDistance u (w.take v)).ret.distance) ⟨0, by simp⟩)

theorem bestCut_le (u w : List α) : bestCut u w ≤ w.length := by
  have := (Classical.choose_spec (Finset.exists_min_image (range (w.length + 1))
    (fun v => (editDistance u (w.take v)).ret.distance) ⟨0, by simp⟩)).1
  rw [mem_range] at this
  unfold bestCut
  omega

theorem ed_bestCut_le (u w : List α) {v : ℕ} (hv : v ≤ w.length) :
    (editDistance u (w.take (bestCut u w))).ret.distance ≤
      (editDistance u (w.take v)).ret.distance :=
  (Classical.choose_spec (Finset.exists_min_image (range (w.length + 1))
    (fun v => (editDistance u (w.take v)).ret.distance) ⟨0, by simp⟩)).2 v
    (mem_range.mpr (by omega))

-- Extend `Y`, which ends with the read `r`, cutting each accepted read adaptively.
noncomputable def extendRightCut (M : Multiset (List α)) (m τ : ℕ) :
    ℕ → List α → List α → List α
  | 0, _, Y => Y
  | k + 1, r, Y =>
    match nextRead M m τ r with
    | none => Y
    | some r' => extendRightCut M m τ k r' (Y ++ r'.drop (bestCut (r.drop (r.length - m)) r'))

open Classical in
-- The adaptive-cut decoder.
noncomputable def cutDecoder (fuel m τ : ℕ) (M : Multiset (List α)) : List α :=
  if h : ∃ r₀ ∈ M, ∀ r ∈ M, τ < overlapCost m r r₀ then
    extendRightCut M m τ fuel (Classical.choose h) (Classical.choose h)
  else []

theorem extendRightCut_succ_none {M : Multiset (List α)} {m τ k : ℕ} {r : List α}
    (h : nextRead M m τ r = none) (Y : List α) : extendRightCut M m τ (k + 1) r Y = Y := by
  simp only [extendRightCut, h]

theorem extendRightCut_succ_some {M : Multiset (List α)} {m τ k : ℕ} {r r' : List α}
    (h : nextRead M m τ r = some r') (Y : List α) :
    extendRightCut M m τ (k + 1) r Y =
      extendRightCut M m τ k r' (Y ++ r'.drop (bestCut (r.drop (r.length - m)) r')) := by
  simp only [extendRightCut, h]

section Analysis

variable {X : List α} {n L N m e : ℕ} {T : Fin N → Fin (n - L + 1)} {r : Fin N → List α}

-- Accepted reads start within `m'` of the current read's end minus `m`, by separated windows
-- of length `m' ≤ m`.
theorem dist_lt_of_overlapCost_le' (hLn : L ≤ n) (hmL : m ≤ L)
    (hcor : ∀ i, (editDistance (X.extract (T i) (T i + L)) (r i)).ret.distance ≤ e)
    (hX : X.length = n) {m' s τ : ℕ} (hm' : m' ≤ m) (hsep : Separated m' s X)
    (hs : τ + 4 * e ≤ s) (i i' : Fin N) (hc : overlapCost m (r i) (r i') ≤ τ) :
    Nat.dist (T i + L - m) (T i') < m' := by
  have h1 := ed_suffix_window_le hLn hmL hcor hX i
  have h2 := ed_prefix_window_le hLn hmL hcor hX i'
  have hTi := (T i).isLt
  have hTi' := (T i').isLt
  have e1 : T i + L - m + m = T i + L := by omega
  have hw : (editDistance (X.extract (T i + L - m) (T i + L - m + m))
      (X.extract (T i') (T i' + m))).ret.distance ≤ τ + 4 * e := by
    rw [e1]
    have t1 := editDistance_triangle (X.extract (T i + L - m) (T i + L))
      ((r i).drop ((r i).length - m)) (X.extract (T i') (T i' + m))
    have t2 := editDistance_triangle ((r i).drop ((r i).length - m)) ((r i').take m)
      (X.extract (T i') (T i' + m))
    rw [editDistance_comm (X.extract (T i + L - m) (T i + L))
      ((r i).drop ((r i).length - m))] at t1
    unfold overlapCost at hc
    omega
  -- truncate both windows to length `m'`
  have hl1 : (X.extract (T i + L - m) (T i + L - m + m)).length = m := by
    rw [length_extract_of_le (X := X) (by omega) (by omega)]; omega
  have hl2 : (X.extract (T i') (T i' + m)).length = m := by
    rw [length_extract_of_le (X := X) (by omega) (by omega)]; omega
  have htake := editDistance_take_le (x := X.extract (T i + L - m) (T i + L - m + m))
    (y := X.extract (T i') (T i' + m)) (by rw [hl1, hl2]) m'
  rw [take_extract X hm', take_extract X hm'] at htake
  by_contra hcon
  rw [Nat.dist, not_lt] at hcon
  rcases le_total (T i + L - m) (T i') with hle | hle
  · have := hsep (T i + L - m) (T i') (by omega) (by omega)
    omega
  · have := hsep (T i') (T i + L - m) (by omega) (by omega)
    rw [editDistance_comm] at this
    omega

-- Splitting a true window at a given position of its corrupted read.
theorem exists_split_window' {X B : List α} {b L e : ℕ} (hb : b + L ≤ X.length)
    (hcB : (editDistance (X.extract b (b + L)) B).ret.distance ≤ e) (v : ℕ) : ∃ k ≤ L,
    (editDistance (X.extract b (b + k)) (B.take v)).ret.distance +
      (editDistance (X.extract (b + k) (b + L)) (B.drop v)).ret.distance ≤ e := by
  have hlen : (X.extract b (b + L)).length = L := by
    rw [length_extract_of_le (X := X) (by omega) hb]; omega
  obtain ⟨k, hk, hs⟩ := exists_split_le (X.extract b (b + L)) B v
  rw [hlen] at hk
  refine ⟨k, hk, ?_⟩
  rw [take_extract X hk, drop_extract X hk] at hs
  exact hs.trans hcB

set_option maxHeartbeats 1600000 in
-- **One adaptive step**, for a current read `A` starting at `a` and an accepted read `B`
-- starting at `b`, cut at a minimizing position `v`: `B` advances by more than `L - m - m'`
-- and the potential `ed + 2 σ` grows by at most `3 e`.
theorem cut_step {X A B Y : List α} {n L m e a b v m' τ ℓ D sA σA a₀ : ℕ}
    (hX : X.length = n) (ha : a + L ≤ n) (hb : b + L ≤ n) (hmL : m ≤ L)
    (hcA : (editDistance (X.extract a (a + L)) A).ret.distance ≤ e)
    (hcB : (editDistance (X.extract b (b + L)) B).ret.distance ≤ e)
    (hL2 : 2 * m + m' + e + 1 ≤ L) (hm' : m' ≤ m) (hd : Nat.dist (a + L - m) b < m')
    (hc : overlapCost m A B ≤ τ) (hsharp : SharpWindows ℓ D X)
    (hℓ1 : ℓ + τ + e ≤ m) (hℓ2 : m + τ + e ≤ 2 * ℓ) (hD : 2 * m' + τ + 2 * e ≤ D)
    (hvB : v ≤ B.length)
    (hvmin : ∀ v' ≤ B.length, (editDistance (A.drop (A.length - m)) (B.take v)).ret.distance ≤
      (editDistance (A.drop (A.length - m)) (B.take v')).ret.distance)
    (hsA : (editDistance (X.extract sA (a + L)) (A.drop (A.length - m))).ret.distance ≤ σA)
    (hsAle : sA ≤ a + L) (hσA : σA ≤ e) (ha₀ : a₀ ≤ a) :
    ∃ sB σB : ℕ, (editDistance (X.extract sB (b + L)) (B.drop (B.length - m))).ret.distance ≤ σB ∧
      sB ≤ b + L ∧ σB ≤ e ∧ a + (L - m - m') < b ∧
      (editDistance (Y ++ B.drop v) (X.extract a₀ (b + L))).ret.distance + 2 * σB ≤
        (editDistance Y (X.extract a₀ (a + L))).ret.distance + 2 * σA + 3 * e := by
  -- lengths of the reads
  have hlenA : L ≤ A.length + e := by
    have h1 := length_le_length_add_ed (X.extract a (a + L)) A
    have h2 : (X.extract a (a + L)).length = L := by
      rw [length_extract_of_le (X := X) (by omega) (by omega)]; omega
    omega
  have hlenB : L ≤ B.length + e := by
    have h1 := length_le_length_add_ed (X.extract b (b + L)) B
    have h2 : (X.extract b (b + L)).length = L := by
      rw [length_extract_of_le (X := X) (by omega) (by omega)]; omega
    omega
  have hAsufl : (A.drop (A.length - m)).length = m := by rw [List.length_drop]; omega
  simp only [Nat.dist] at hd
  -- the two-cut split of `B`
  obtain ⟨k₁, hk₁, hs1⟩ := exists_split_window' (by omega) hcB (B.length - m)
  have hlsB : (X.extract (b + k₁) (b + L)).length = L - k₁ := by
    rw [length_extract_of_le (X := X) (by omega) (by omega)]; omega
  have hBsufl : (B.drop (B.length - m)).length = m := by rw [List.length_drop]; omega
  have hσBlen := length_le_length_add_ed (X.extract (b + k₁) (b + L)) (B.drop (B.length - m))
  have hσBlen' := length_le_length_add_ed' (X.extract (b + k₁) (b + L)) (B.drop (B.length - m))
  rw [hlsB, hBsufl] at hσBlen hσBlen'
  have hcut : a + L - b ≤ k₁ := by omega
  obtain ⟨v₀, hv₀, hs2⟩ := exists_split_le (B.take (B.length - m))
    (X.extract b (b + k₁)) (a + L - b)
  rw [List.length_take] at hv₀
  have e1 : (X.extract b (b + k₁)).take (a + L - b) = X.extract b (a + L) := by
    rw [take_extract X hcut]; congr 1; omega
  rw [e1, List.take_take, Nat.min_eq_left (by omega)] at hs2
  have hcomm1 := editDistance_comm (B.take (B.length - m)) (X.extract b (b + k₁))
  -- the split of `B` at the cut `v`
  obtain ⟨k, hk, hs3⟩ := exists_split_window' (by omega) hcB v
  -- the upper bound through `v₀`
  have hup : (editDistance (A.drop (A.length - m)) (B.take v)).ret.distance ≤
      σA + Nat.dist sA b + (editDistance (B.take v₀) (X.extract b (a + L))).ret.distance := by
    have h1 := hvmin v₀ (by omega)
    have t1 := editDistance_triangle (A.drop (A.length - m)) (X.extract sA (a + L)) (B.take v₀)
    have t2 := editDistance_triangle (X.extract sA (a + L)) (X.extract b (a + L)) (B.take v₀)
    have h3 := ed_extract_common_end_le X sA b (a + L)
    rw [editDistance_comm (A.drop (A.length - m)) (X.extract sA (a + L))] at t1
    rw [editDistance_comm (X.extract b (a + L)) (B.take v₀)] at t2
    omega
  -- ranges
  have hvm : Nat.dist m v ≤ τ := by
    have h1 := hvmin m (by omega)
    have l1 := length_le_length_add_ed (A.drop (A.length - m)) (B.take v)
    have l2 := length_le_length_add_ed' (A.drop (A.length - m)) (B.take v)
    rw [hAsufl, List.length_take, Nat.min_eq_left hvB] at l1 l2
    unfold overlapCost at hc
    simp only [Nat.dist]
    omega
  have hkv : Nat.dist k v ≤ (editDistance (X.extract b (b + k)) (B.take v)).ret.distance := by
    have l1 := length_le_length_add_ed (X.extract b (b + k)) (B.take v)
    have l2 := length_le_length_add_ed' (X.extract b (b + k)) (B.take v)
    rw [length_extract_of_le (X := X) (by omega) (by omega), List.length_take,
      Nat.min_eq_left hvB] at l1 l2
    simp only [Nat.dist]
    omega
  have hsAm : Nat.dist (a + L - sA) m ≤ σA := by
    have l1 := length_le_length_add_ed (X.extract sA (a + L)) (A.drop (A.length - m))
    have l2 := length_le_length_add_ed' (X.extract sA (a + L)) (A.drop (A.length - m))
    rw [length_extract_of_le (X := X) (by omega) (by omega), hAsufl] at l1 l2
    simp only [Nat.dist]
    omega
  simp only [Nat.dist] at hvm hkv hsAm
  -- the sharp lower bound
  have hsh := hsharp sA (a + L) b (b + k) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simp only [Nat.dist]; omega)
  have t3 := editDistance_triangle (X.extract sA (a + L)) (A.drop (A.length - m))
    (X.extract b (b + k))
  have t4 := editDistance_triangle (A.drop (A.length - m)) (B.take v) (X.extract b (b + k))
  rw [editDistance_comm (B.take v) (X.extract b (b + k))] at t4
  have hjunc : Nat.dist (a + L) (b + k) ≤ 2 * σA +
      (editDistance (B.take v₀) (X.extract b (a + L))).ret.distance +
      (editDistance (X.extract b (b + k)) (B.take v)).ret.distance := by
    simp only [Nat.dist] at hsh hup ⊢
    omega
  -- the error of the new output
  have happ := editDistance_append_le Y (B.drop v) (X.extract a₀ (a + L))
    (X.extract (a + L) (b + L))
  rw [extract_append_extract X (by omega) (by omega)] at happ
  have t5 := editDistance_triangle (B.drop v) (X.extract (b + k) (b + L))
    (X.extract (a + L) (b + L))
  have h6 := ed_extract_common_end_le X (b + k) (a + L) (b + L)
  rw [editDistance_comm (B.drop v) (X.extract (b + k) (b + L))] at t5
  refine ⟨b + k₁, _, le_refl _, by omega, by omega, by omega, ?_⟩
  simp only [Nat.dist] at hjunc h6
  omega

end Analysis

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
