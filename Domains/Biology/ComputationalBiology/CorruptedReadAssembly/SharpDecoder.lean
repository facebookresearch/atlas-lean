/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.DenseStarts
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.EditWindows
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.RandomWords
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.GreedyDecoder
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.SharpShift

/-!
# A greedy decoder with adaptive cuts

Like `greedyDecoder`, but each accepted read `B` is cut at a position `v` minimizing the edit
distance of the current read's last `m` letters to `B.take v`. On an outcome with dense read
starts, separated windows and overlapping windows (`SharpWindows`), each step adds at most `3 e`
to the potential `ed + 2 σ`, where `σ` is the corruption of the current read's last `m`
letters, and advances by more than `L - m - m'`; the decoder output `Y` satisfies
`(L - m - m') ed (X, Y) ≤ (L - m - m') (2 (L + g) + 3 e) + 3 e n`. The analysis is derived here.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Finset Cslib.Algorithms.Lean

variable {α : Type*} [DecidableEq α]

-- A cut `v ≤ |w|` minimizing `ed (u, w.take v)`.
private noncomputable def bestCut (u w : List α) : ℕ :=
  Classical.choose (Finset.exists_min_image (range (w.length + 1))
    (fun v => (editDistance u (w.take v)).ret.distance) ⟨0, by simp⟩)

private theorem bestCut_le (u w : List α) : bestCut u w ≤ w.length := by
  have := (Classical.choose_spec (Finset.exists_min_image (range (w.length + 1))
    (fun v => (editDistance u (w.take v)).ret.distance) ⟨0, by simp⟩)).1
  rw [mem_range] at this
  unfold bestCut
  omega

private theorem ed_bestCut_le (u w : List α) {v : ℕ} (hv : v ≤ w.length) :
    (editDistance u (w.take (bestCut u w))).ret.distance ≤
      (editDistance u (w.take v)).ret.distance :=
  (Classical.choose_spec (Finset.exists_min_image (range (w.length + 1))
    (fun v => (editDistance u (w.take v)).ret.distance) ⟨0, by simp⟩)).2 v
    (mem_range.mpr (by omega))

-- Extend `Y`, which ends with the read `r`, cutting each accepted read adaptively.
private noncomputable def extendRightCut (M : Multiset (List α)) (m τ : ℕ) :
    ℕ → List α → List α → List α
  | 0, _, Y => Y
  | k + 1, r, Y =>
    match nextRead M m τ r with
    | none => Y
    | some r' => extendRightCut M m τ k r' (Y ++ r'.drop (bestCut (r.drop (r.length - m)) r'))

open Classical in
-- The adaptive-cut decoder.
private noncomputable def cutDecoder (fuel m τ : ℕ) (M : Multiset (List α)) : List α :=
  if h : ∃ r₀ ∈ M, ∀ r ∈ M, τ < overlapCost m r r₀ then
    extendRightCut M m τ fuel (Classical.choose h) (Classical.choose h)
  else []

private theorem extendRightCut_succ_none {M : Multiset (List α)} {m τ k : ℕ} {r : List α}
    (h : nextRead M m τ r = none) (Y : List α) : extendRightCut M m τ (k + 1) r Y = Y := by
  simp only [extendRightCut, h]

private theorem extendRightCut_succ_some {M : Multiset (List α)} {m τ k : ℕ} {r r' : List α}
    (h : nextRead M m τ r = some r') (Y : List α) :
    extendRightCut M m τ (k + 1) r Y =
      extendRightCut M m τ k r' (Y ++ r'.drop (bestCut (r.drop (r.length - m)) r')) := by
  simp only [extendRightCut, h]

section Analysis

variable {X : List α} {n L N m e : ℕ} {T : Fin N → Fin (n - L + 1)} {r : Fin N → List α}

-- Accepted reads start within `m'` of the current read's end minus `m`, by separated windows
-- of length `m' ≤ m`.
private theorem dist_lt_of_overlapCost_le' (hLn : L ≤ n) (hmL : m ≤ L)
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
private theorem exists_split_window' {X B : List α} {b L e : ℕ} (hb : b + L ≤ X.length)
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

-- The error of appending a cut read: the new piece is charged against `X[a + L, b + L)`.
private theorem ed_append_cut_le (X Y W : List α) {a₀ a b k L : ℕ} (h1 : a₀ ≤ a + L) (h2 : a ≤ b)
    (_hk : k ≤ L) :
    (editDistance (Y ++ W) (X.extract a₀ (b + L))).ret.distance ≤
      (editDistance Y (X.extract a₀ (a + L))).ret.distance +
        (editDistance (X.extract (b + k) (b + L)) W).ret.distance + Nat.dist (b + k) (a + L) := by
  have happ := editDistance_append_le Y W (X.extract a₀ (a + L)) (X.extract (a + L) (b + L))
  rw [extract_append_extract X h1 (by omega)] at happ
  have t5 := editDistance_triangle W (X.extract (b + k) (b + L)) (X.extract (a + L) (b + L))
  have h6 := ed_extract_common_end_le X (b + k) (a + L) (b + L)
  rw [editDistance_comm W (X.extract (b + k) (b + L))] at t5
  omega

-- The junction estimate from sharp windows.
private theorem dist_le_of_sharpWindows {X U V : List α} {p P q Q ℓ D σ lam : ℕ}
    (hsharp : SharpWindows ℓ D X) (h1 : p + ℓ ≤ P) (h2 : P ≤ p + 2 * ℓ) (h3 : q + ℓ ≤ Q)
    (h4 : Q ≤ q + 2 * ℓ) (h5 : P ≤ X.length) (h6 : Q ≤ X.length)
    (h7 : Nat.dist p q + Nat.dist P Q ≤ D)
    (hU : (editDistance (X.extract p P) U).ret.distance ≤ σ)
    (hV : (editDistance (X.extract q Q) V).ret.distance ≤ lam) :
    Nat.dist p q + Nat.dist P Q ≤ σ + (editDistance U V).ret.distance + lam := by
  have hsh := hsharp p P q Q h1 h2 h3 h4 h5 h6 h7
  have t3 := editDistance_triangle (X.extract p P) U (X.extract q Q)
  have t4 := editDistance_triangle U V (X.extract q Q)
  rw [editDistance_comm V (X.extract q Q)] at t4
  omega

-- The two-cut split of a read: its last `m` letters and its prefix up to `x`.
private theorem exists_twoCut {X B : List α} {b L m e x : ℕ} (hb : b + L ≤ X.length) (_hmL : m ≤ L)
    (hcB : (editDistance (X.extract b (b + L)) B).ret.distance ≤ e) (hx1 : b ≤ x)
    (hx2 : x + m + e ≤ b + L) :
    ∃ sB v₀ : ℕ, sB ≤ b + L ∧ v₀ ≤ B.length ∧
      (editDistance (X.extract sB (b + L)) (B.drop (B.length - m))).ret.distance +
        (editDistance (B.take v₀) (X.extract b x)).ret.distance ≤ e := by
  have hlenB : L ≤ B.length + e := by
    have h1 := length_le_length_add_editDistance B (X.extract b (b + L))
    rw [editDistance_comm] at h1
    have h2 : (X.extract b (b + L)).length = L := by
      rw [length_extract_of_le (X := X) (by omega) hb]; omega
    omega
  obtain ⟨k₁, hk₁, hs1⟩ := exists_split_window' hb hcB (B.length - m)
  have hlsB : (X.extract (b + k₁) (b + L)).length = L - k₁ := by
    rw [length_extract_of_le (X := X) (by omega) hb]; omega
  have hBsufl : (B.drop (B.length - m)).length = m := by rw [List.length_drop]; omega
  have hσBlen := length_le_length_add_editDistance (B.drop (B.length - m))
    (X.extract (b + k₁) (b + L))
  rw [editDistance_comm] at hσBlen
  rw [hlsB, hBsufl] at hσBlen
  have hcut : x - b ≤ k₁ := by omega
  obtain ⟨v₀, hv₀, hs2⟩ := exists_split_le (B.take (B.length - m)) (X.extract b (b + k₁)) (x - b)
  rw [List.length_take] at hv₀
  have e1 : (X.extract b (b + k₁)).take (x - b) = X.extract b x := by
    rw [take_extract X hcut]; congr 1; omega
  rw [e1, List.take_take, Nat.min_eq_left (by omega)] at hs2
  have hcomm1 := editDistance_comm (B.take (B.length - m)) (X.extract b (b + k₁))
  exact ⟨b + k₁, v₀, by omega, by omega, by omega⟩

-- Ranges for the adaptive cut.
private theorem cut_ranges {X A B : List α} {m τ v b k : ℕ} (hAm : m ≤ A.length)
    (hBm : m ≤ B.length)
    (hc : overlapCost m A B ≤ τ) (hvB : v ≤ B.length) (hbk : b + k ≤ X.length)
    (hvmin : ∀ v' ≤ B.length, (editDistance (A.drop (A.length - m)) (B.take v)).ret.distance ≤
      (editDistance (A.drop (A.length - m)) (B.take v')).ret.distance) :
    Nat.dist m v ≤ τ ∧
      Nat.dist k v ≤ (editDistance (X.extract b (b + k)) (B.take v)).ret.distance := by
  have hAsufl : (A.drop (A.length - m)).length = m := by rw [List.length_drop]; omega
  constructor
  · have h1 := hvmin m hBm
    have l1 := length_le_length_add_editDistance (B.take v) (A.drop (A.length - m))
    rw [editDistance_comm] at l1
    have l2 := length_le_length_add_editDistance (A.drop (A.length - m)) (B.take v)
    rw [hAsufl, List.length_take, Nat.min_eq_left hvB] at l1 l2
    unfold overlapCost at hc
    simp only [Nat.dist]
    omega
  · have l1 := length_le_length_add_editDistance (B.take v) (X.extract b (b + k))
    rw [editDistance_comm] at l1
    have l2 := length_le_length_add_editDistance (X.extract b (b + k)) (B.take v)
    rw [length_extract_of_le (X := X) (by omega) hbk, List.length_take,
      Nat.min_eq_left hvB] at l1 l2
    simp only [Nat.dist]
    omega

private theorem dist_le_iff_two_sided {x y c : ℕ} : Nat.dist x y ≤ c ↔ x ≤ y + c ∧ y ≤ x + c := by
  simp only [Nat.dist]
  omega

-- The index arithmetic of one adaptive step.
private theorem cut_side {n L m m' e τ ℓ D a b sA σA k v lam : ℕ} (hb : b + L ≤ n)
    (hL2 : 2 * m + m' + e + 1 ≤ L) (hm' : m' ≤ m) (hd1 : a + L - m < b + m')
    (hd2 : b < a + L - m + m') (hℓ1 : ℓ + τ + e ≤ m) (hℓ2 : m + τ + e ≤ 2 * ℓ)
    (hD : 2 * m' + τ + 2 * e ≤ D) (hvm1 : m ≤ v + τ) (hvm2 : v ≤ m + τ) (hkv1 : k ≤ v + lam)
    (hkv2 : v ≤ k + lam) (hlam : lam ≤ e) (hsAm1 : a + L - sA ≤ m + σA)
    (hsAm2 : m ≤ a + L - sA + σA) (hσA : σA ≤ e) (hsAle : sA ≤ a + L) (hk : k ≤ L) :
    sA + ℓ ≤ a + L ∧ a + L ≤ sA + 2 * ℓ ∧ b + ℓ ≤ b + k ∧ b + k ≤ b + 2 * ℓ ∧
      b + k ≤ n ∧ Nat.dist sA b + Nat.dist (a + L) (b + k) ≤ D ∧ a + (L - m - m') < b ∧
      a + L + m + e ≤ b + L ∧ b ≤ a + L ∧ a ≤ b := by
  have hmL : m ≤ L := by omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega, by omega,
    by omega⟩
  have h1 : Nat.dist sA b ≤ m' + e := by
    rw [dist_le_iff_two_sided]; omega
  have h2 : Nat.dist (a + L) (b + k) ≤ m' + τ + e := by
    rw [dist_le_iff_two_sided]; omega
  omega

-- **One adaptive step**, for a current read `A` starting at `a` and an accepted read `B`
-- starting at `b`, cut at a minimizing position `v`: `B` advances by more than `L - m - m'`
-- and the potential `ed + 2 σ` grows by at most `3 e`.
private theorem cut_step {X A B Y : List α} {n L m e a b v m' τ ℓ D sA σA a₀ : ℕ}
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
  have hlA := length_le_length_add_editDistance A (X.extract a (a + L))
  rw [editDistance_comm] at hlA
  have hlB := length_le_length_add_editDistance B (X.extract b (b + L))
  rw [editDistance_comm] at hlB
  rw [length_extract_of_le (X := X) (by omega) (by omega)] at hlA hlB
  have hAm : m ≤ A.length := by omega
  have hBm : m ≤ B.length := by omega
  -- the split of `B` at the cut `v`, and the ranges
  obtain ⟨k, hk, hs3⟩ := exists_split_window' (by omega) hcB v
  obtain ⟨hvm, hkv⟩ := cut_ranges (X := X) (b := b) (k := k) hAm hBm hc hvB (by omega) hvmin
  have hsAm : Nat.dist (a + L - sA) m ≤ σA := by
    have l1 := length_le_length_add_editDistance (A.drop (A.length - m)) (X.extract sA (a + L))
    rw [editDistance_comm] at l1
    have l2 := length_le_length_add_editDistance (X.extract sA (a + L)) (A.drop (A.length - m))
    have hAsufl : (A.drop (A.length - m)).length = m := by rw [List.length_drop]; omega
    rw [length_extract_of_le (X := X) hsAle (by omega), hAsufl] at l1 l2
    simp only [Nat.dist]
    omega
  rw [dist_le_iff_two_sided] at hvm hkv hsAm
  have hd' : a + L - m < b + m' ∧ b < a + L - m + m' := by
    simp only [Nat.dist] at hd
    omega
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := cut_side hb hL2 hm' hd'.1 hd'.2 hℓ1 hℓ2
    hD hvm.1 hvm.2 hkv.1 hkv.2 (by linarith only [hs3]) hsAm.1 hsAm.2 hσA hsAle hk
  -- the two-cut split of `B`
  obtain ⟨sB, v₀, hsBle, hv₀, hs12⟩ := exists_twoCut (x := a + L) (by omega) hmL hcB s9 s8
  -- the upper bound through `v₀`
  have hup : (editDistance (A.drop (A.length - m)) (B.take v)).ret.distance ≤
      σA + Nat.dist sA b + (editDistance (B.take v₀) (X.extract b (a + L))).ret.distance := by
    have h1 := hvmin v₀ hv₀
    have t1 := editDistance_triangle (A.drop (A.length - m)) (X.extract sA (a + L)) (B.take v₀)
    have t2 := editDistance_triangle (X.extract sA (a + L)) (X.extract b (a + L)) (B.take v₀)
    have h3 := ed_extract_common_end_le X sA b (a + L)
    rw [editDistance_comm (A.drop (A.length - m)) (X.extract sA (a + L))] at t1
    rw [editDistance_comm (X.extract b (a + L)) (B.take v₀)] at t2
    linarith only [h1, t1, t2, h3, hsA]
  -- the sharp junction estimate and the error of the new output
  have hjunc := dist_le_of_sharpWindows (U := A.drop (A.length - m)) (V := B.take v)
    (lam := (editDistance (X.extract b (b + k)) (B.take v)).ret.distance)
    hsharp s1 s2 s3 s4 (by omega) (by omega) s6 hsA le_rfl
  have herr := ed_append_cut_le X Y (B.drop v) (a₀ := a₀) (a := a) (b := b) (k := k) (L := L)
    (by omega) s10 hk
  rw [Nat.dist_comm (b + k)] at herr
  refine ⟨sB, _, le_refl _, hsBle, by linarith only [hs12], s7, ?_⟩
  linarith only [hjunc, hup, herr, hs12, hs3, hσA]

-- **The adaptive extension invariant.**
private theorem extendRightCut_spec (hLn : L ≤ n) (hmL : m ≤ L)
    (hcor : ∀ i, (editDistance (X.extract (T i) (T i + L)) (r i)).ret.distance ≤ e)
    (hX : X.length = n) {m' s τ ℓ D g : ℕ} (hL2 : 2 * m + m' + e + 1 ≤ L) (hm' : m' ≤ m)
    (hsep : Separated m' s X) (hs : τ + 4 * e ≤ s) (hsharp : SharpWindows ℓ D X)
    (hℓ1 : ℓ + τ + e ≤ m) (hℓ2 : m + τ + e ≤ 2 * ℓ) (hD : 2 * m' + τ + 2 * e ≤ D)
    (hτ : 4 * e + 2 * g ≤ τ) (hdense : DenseStarts g T) (a₀ C₀ : ℕ) :
    ∀ (fuel : ℕ) (i : Fin N) (Y : List α) (sA σA : ℕ), a₀ ≤ T i → n - L + 1 ≤ T i + fuel →
      (editDistance (X.extract sA (T i + L)) ((r i).drop ((r i).length - m))).ret.distance ≤
        σA → sA ≤ T i + L → σA ≤ e →
      (L - m - m') * ((editDistance Y (X.extract a₀ (T i + L))).ret.distance + 2 * σA) ≤
        C₀ + 3 * e * T i →
      ∃ j : Fin N, T i ≤ T j ∧ n - L + 1 < T j + L - m + g ∧
        (L - m - m') * (editDistance (extendRightCut (univ.val.map r) m τ fuel (r i) Y)
          (X.extract a₀ (T j + L))).ret.distance ≤ C₀ + 3 * e * T j := by
  intro fuel
  induction fuel with
  | zero =>
    intro i Y _ _ _ hfuel
    have := (T i).isLt
    omega
  | succ k ih =>
    intro i Y sA σA ha hfuel hsA hsAle hσA hinv
    have hTi := (T i).isLt
    rcases hnext : nextRead (univ.val.map r) m τ (r i) with _ | r'
    · refine ⟨i, le_refl _, ?_, ?_⟩
      · by_contra hcon
        rw [not_lt] at hcon
        obtain ⟨i', hi'1, hi'2⟩ := hdense (T i + L - m) (by omega)
        have hc := overlapCost_le_of_dist_lt hLn hmL hcor hX (g := g) i i'
          (by rw [Nat.dist]; omega)
        rw [nextRead_eq_none_iff] at hnext
        have := hnext (r i') (Multiset.mem_map_of_mem r (mem_univ i'))
        omega
      · rw [extendRightCut_succ_none hnext]
        have : (L - m - m') * (editDistance Y (X.extract a₀ (T i + L))).ret.distance ≤
            (L - m - m') * ((editDistance Y (X.extract a₀ (T i + L))).ret.distance + 2 * σA) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
    · obtain ⟨hmem, hc⟩ := mem_and_le_of_nextRead_eq_some hnext
      obtain ⟨i', -, rfl⟩ := Multiset.mem_map.mp hmem
      have hTi' := (T i').isLt
      have hd := dist_lt_of_overlapCost_le' hLn hmL hcor hX hm' hsep hs i i' hc
      obtain ⟨sB, σB, hsB, hsBle, hσB, hadv, hpot⟩ := cut_step (Y := Y) hX (by omega) (by omega)
        hmL (hcor i) (hcor i') hL2 hm' hd hc hsharp hℓ1 hℓ2 hD (bestCut_le _ _)
        (fun v' hv' => ed_bestCut_le _ _ hv') hsA hsAle hσA ha
      have hinv' : (L - m - m') * ((editDistance (Y ++ (r i').drop
          (bestCut ((r i).drop ((r i).length - m)) (r i'))) (X.extract a₀ (T i' + L))).ret.distance
          + 2 * σB) ≤ C₀ + 3 * e * T i' := by
        have h1 := Nat.mul_le_mul_left (L - m - m') hpot
        have h2 : 3 * e * (T i + (L - m - m')) ≤ 3 * e * T i' :=
          Nat.mul_le_mul_left _ hadv.le
        calc (L - m - m') * ((editDistance (Y ++ (r i').drop
              (bestCut ((r i).drop ((r i).length - m)) (r i')))
              (X.extract a₀ (T i' + L))).ret.distance + 2 * σB)
            ≤ (L - m - m') * ((editDistance Y (X.extract a₀ (T i + L))).ret.distance + 2 * σA +
                3 * e) := h1
          _ = (L - m - m') * ((editDistance Y (X.extract a₀ (T i + L))).ret.distance + 2 * σA) +
                3 * e * (L - m - m') := by ring
          _ ≤ C₀ + 3 * e * T i + 3 * e * (L - m - m') := by omega
          _ = C₀ + 3 * e * (T i + (L - m - m')) := by ring
          _ ≤ C₀ + 3 * e * T i' := by omega
      obtain ⟨j, hj1, hj2, hj3⟩ := ih i' _ sB σB (by omega) (by omega) hsB hsBle hσB hinv'
      refine ⟨j, by omega, hj2, ?_⟩
      rw [extendRightCut_succ_some hnext]
      exact hj3

-- **The adaptive decoder bound.** With dense starts, separated windows and sharp windows, the
-- adaptive-cut decoder output `Y` satisfies
-- `(L - m - m') ed (X, Y) ≤ (L - m - m') (2 (L + g) + 3 e) + 3 e n`.
private theorem cutDecoder_spec (hLn : L ≤ n) (hmL : m ≤ L)
    (hcor : ∀ i, (editDistance (X.extract (T i) (T i + L)) (r i)).ret.distance ≤ e)
    (hX : X.length = n) {m' s τ ℓ D g : ℕ} (hL2 : 2 * m + m' + e + 1 ≤ L) (hm' : m' ≤ m)
    (hsep : Separated m' s X) (hs : τ + 4 * e ≤ s) (hsharp : SharpWindows ℓ D X)
    (hℓ1 : ℓ + τ + e ≤ m) (hℓ2 : m + τ + e ≤ 2 * ℓ) (hD : 2 * m' + τ + 2 * e ≤ D)
    (hτ : 4 * e + 2 * g ≤ τ) (hdense : DenseStarts g T) (hg1 : 1 ≤ g) (hgG : g ≤ n - L + 1) :
    (L - m - m') * (editDistance X (cutDecoder (n + 1) m τ (univ.val.map r))).ret.distance ≤
      (L - m - m') * (2 * (L + g) + 3 * e) + 3 * e * n := by
  classical
  obtain ⟨i₀, -⟩ := hdense 0 (by omega)
  have hex : ∃ r₀ ∈ univ.val.map r, ∀ r'' ∈ univ.val.map r, τ < overlapCost m r'' r₀ := by
    obtain ⟨imin, -, himin⟩ := Finset.exists_min_image univ (fun i => (T i : ℕ))
      ⟨i₀, mem_univ i₀⟩
    refine ⟨r imin, Multiset.mem_map_of_mem r (mem_univ imin), ?_⟩
    intro r'' hr''
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hr''
    by_contra hcon
    rw [not_lt] at hcon
    have hd := dist_lt_of_overlapCost_le' hLn hmL hcor hX hm' hsep hs i imin hcon
    have := himin i (mem_univ i)
    rw [Nat.dist] at hd
    omega
  unfold cutDecoder
  simp only [hex, ↓reduceDIte]
  obtain ⟨hr₀mem, hr₀pred⟩ := Classical.choose_spec hex
  obtain ⟨i₁, -, hi₁⟩ := Multiset.mem_map.mp hr₀mem
  have hT1 := (T i₁).isLt
  have hseed : T i₁ + 1 < L - m + g := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨i'', hi''1, hi''2⟩ := hdense (T i₁ + 1 - (L - m) - g) (by omega)
    have hc := overlapCost_le_of_dist_lt hLn hmL hcor hX (g := g) i'' i₁
      (by rw [Nat.dist]; omega)
    have := hr₀pred (r i'') (Multiset.mem_map_of_mem r (mem_univ i''))
    rw [← hi₁] at this
    omega
  rw [← hi₁]
  obtain ⟨k₀, hk₀, hs0⟩ := exists_split_window' (X := X) (B := r i₁) (b := T i₁) (L := L)
    (by omega) (hcor i₁) ((r i₁).length - m)
  have hinit : (L - m - m') * ((editDistance (r i₁) (X.extract (T i₁) (T i₁ + L))).ret.distance +
      2 * (editDistance (X.extract (T i₁ + k₀) (T i₁ + L))
        ((r i₁).drop ((r i₁).length - m))).ret.distance) ≤
      (L - m - m') * (3 * e) + 3 * e * T i₁ := by
    rw [editDistance_comm (r i₁)]
    have h1 := hcor i₁
    have : (editDistance (X.extract (T i₁) (T i₁ + L)) (r i₁)).ret.distance +
        2 * (editDistance (X.extract (T i₁ + k₀) (T i₁ + L))
          ((r i₁).drop ((r i₁).length - m))).ret.distance ≤ 3 * e := by omega
    have := Nat.mul_le_mul_left (L - m - m') this
    omega
  obtain ⟨j, hj1, hj2, hj3⟩ := extendRightCut_spec hLn hmL hcor hX hL2 hm' hsep hs hsharp hℓ1
    hℓ2 hD hτ hdense (T i₁) ((L - m - m') * (3 * e)) (n + 1) i₁ (r i₁) (T i₁ + k₀) _
    (le_refl _) (by omega) (le_refl _) (by omega) (by omega) hinit
  set Y := extendRightCut (univ.val.map r) m τ (n + 1) (r i₁) (r i₁) with hY
  have hTj := (T j).isLt
  have hdecomp : X = X.extract 0 (T i₁) ++ X.extract (T i₁) (T j + L) ++
      X.extract (T j + L) n := by
    rw [extract_append_extract X (Nat.zero_le _) (by omega),
      extract_append_extract X (Nat.zero_le _) (by omega)]
    simp [List.extract_eq_take_drop, ← hX]
  have hl1 : (X.extract 0 (T i₁)).length = T i₁ := by
    rw [length_extract_of_le (X := X) (a := 0) (b := T i₁) (Nat.zero_le _) (by omega)]
    omega
  have hl3 : (X.extract (T j + L) n).length = n - (T j + L) := by
    rw [length_extract_of_le (X := X) (a := T j + L) (b := n) (by omega) (by omega)]
  have hed : (editDistance X Y).ret.distance ≤
      T i₁ + (editDistance (X.extract (T i₁) (T j + L)) Y).ret.distance +
        (n - (T j + L)) := by
    have h1 := editDistance_append_le (X.extract 0 (T i₁) ++ X.extract (T i₁) (T j + L))
      (X.extract (T j + L) n) ([] ++ Y) []
    have h2 := editDistance_append_le (X.extract 0 (T i₁)) (X.extract (T i₁) (T j + L)) [] Y
    simp only [List.nil_append, List.append_nil, editDistance_nil_right, hl1, hl3] at h1 h2
    rw [← hdecomp] at h1
    omega
  rw [editDistance_comm (X.extract (T i₁) (T j + L))] at hed
  have hmul := Nat.mul_le_mul_left (L - m - m') hed
  have hTjn : 3 * e * T j ≤ 3 * e * n := Nat.mul_le_mul_left _ (by omega)
  calc (L - m - m') * (editDistance X Y).ret.distance
      ≤ (L - m - m') * (T i₁ + (editDistance Y (X.extract (T i₁) (T j + L))).ret.distance +
          (n - (T j + L))) := hmul
    _ = (L - m - m') * (T i₁ + (n - (T j + L))) +
          (L - m - m') * (editDistance Y (X.extract (T i₁) (T j + L))).ret.distance := by ring
    _ ≤ (L - m - m') * (2 * (L + g)) + ((L - m - m') * (3 * e) + 3 * e * T j) := by
        have : T i₁ + (n - (T j + L)) ≤ 2 * (L + g) := by omega
        exact Nat.add_le_add (Nat.mul_le_mul_left _ this) hj3
    _ ≤ (L - m - m') * (2 * (L + g) + 3 * e) + 3 * e * n := by
        rw [Nat.mul_add (L - m - m') (2 * (L + g)) (3 * e)]
        omega

end Analysis

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
