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

/-!
# A greedy decoder for corrupted reads

The decoder starts from a received read `r₀` such that no received read has its last `m`
letters within edit distance `τ` of the first `m` letters of `r₀`, and grows the output on the
right: from the current read `r` it takes any received read `r'` whose first `m` letters are
within edit distance `τ` of the last `m` letters of `r`, and appends `r'` without its first `m`
letters. On an outcome whose read starts are dense (`DenseStarts g`) and whose sequence has
separated windows (`Separated m s` with `τ + 4 e ≤ s` and `4 e + 2 g ≤ τ`), every accepted read
starts within `m` of where the current read ends minus `m`, each step adds at most `e + m` to the
edit distance and advances more than `L - 2 m` positions, and the decoder output `Y` satisfies
`(L - 2 m) ed (X, Y) ≤ (L - 2 m) (2 (L + g) + e) + (e + m) n`. A window of fixed length of a
corrupted read is compared with the true window through the bound of twice the corruption. The
analysis is derived here.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Finset Cslib.Algorithms.Lean

variable {α : Type*} [DecidableEq α]

-- The overlap cost: the last `m` letters of `r` against the first `m` letters of `r'`.
private def overlapCost (m : ℕ) (r r' : List α) : ℕ :=
  (editDistance (r.drop (r.length - m)) (r'.take m)).ret.distance

open Classical in
-- Some received read that overlaps `r` with cost at most `τ`, if any.
private noncomputable def nextRead (M : Multiset (List α)) (m τ : ℕ) (r : List α) :
    Option (List α) :=
  if h : ∃ r' ∈ M, overlapCost m r r' ≤ τ then some (Classical.choose h) else none

-- Append to `Y`, which ends with the read `r`, at most `fuel` accepted reads.
private noncomputable def extendRight (M : Multiset (List α)) (m τ : ℕ) :
    ℕ → List α → List α → List α
  | 0, _, Y => Y
  | k + 1, r, Y =>
    match nextRead M m τ r with
    | none => Y
    | some r' => extendRight M m τ k r' (Y ++ r'.drop m)

open Classical in
-- The greedy decoder: begin with a read that has no predecessor and keep appending successors.
private noncomputable def greedyDecoder (fuel m τ : ℕ) (M : Multiset (List α)) : List α :=
  if h : ∃ r₀ ∈ M, ∀ r ∈ M, τ < overlapCost m r r₀ then
    extendRight M m τ fuel (Classical.choose h) (Classical.choose h)
  else []

private theorem extendRight_zero (M : Multiset (List α)) (m τ : ℕ) (r Y : List α) :
    extendRight M m τ 0 r Y = Y := rfl

private theorem extendRight_succ_none {M : Multiset (List α)} {m τ k : ℕ} {r : List α}
    (h : nextRead M m τ r = none) (Y : List α) : extendRight M m τ (k + 1) r Y = Y := by
  simp only [extendRight, h]

private theorem extendRight_succ_some {M : Multiset (List α)} {m τ k : ℕ} {r r' : List α}
    (h : nextRead M m τ r = some r') (Y : List α) :
    extendRight M m τ (k + 1) r Y = extendRight M m τ k r' (Y ++ r'.drop m) := by
  simp only [extendRight, h]

private theorem nextRead_eq_none_iff {M : Multiset (List α)} {m τ : ℕ} {r : List α} :
    nextRead M m τ r = none ↔ ∀ r' ∈ M, τ < overlapCost m r r' := by
  classical
  unfold nextRead
  split_ifs with h
  · simp only [false_iff, not_forall, not_lt]
    obtain ⟨r', hr', hc⟩ := h
    exact ⟨r', hr', hc⟩
  · simp only [true_iff]
    intro r' hr'
    by_contra hc
    exact h ⟨r', hr', not_lt.mp hc⟩

private theorem mem_and_le_of_nextRead_eq_some {M : Multiset (List α)} {m τ : ℕ} {r r' : List α}
    (h : nextRead M m τ r = some r') : r' ∈ M ∧ overlapCost m r r' ≤ τ := by
  classical
  unfold nextRead at h
  split_ifs at h with hex
  · simp only [Option.some.injEq] at h
    subst h
    exact Classical.choose_spec hex

section Analysis

variable {X : List α} {n L N m e : ℕ} {T : Fin N → Fin (n - L + 1)} {r : Fin N → List α}

-- The true suffix window of read `i` and its corrupted counterpart.
private theorem ed_suffix_window_le (hLn : L ≤ n) (hmL : m ≤ L)
    (hcor : ∀ i, (editDistance (X.extract (T i) (T i + L)) (r i)).ret.distance ≤ e)
    (hX : X.length = n) (i : Fin N) :
    (editDistance ((r i).drop ((r i).length - m))
      (X.extract (T i + L - m) (T i + L))).ret.distance ≤ 2 * e := by
  have hTi := (T i).isLt
  have hlen : (X.extract (T i) (T i + L)).length = L := by
    rw [length_extract_of_le (X := X) (a := T i) (b := T i + L) (by omega) (by omega)]
    omega
  have h := ed_dropLength_le_two_mul (x := r i) (y := X.extract (T i) (T i + L)) (m := m)
    (by rw [hlen]; exact hmL)
  rw [hlen, drop_extract X (by omega : L - m ≤ L), editDistance_comm (r i)] at h
  have e1 : T i + (L - m) = T i + L - m := by omega
  rw [e1] at h
  exact h.trans (Nat.mul_le_mul_left 2 (hcor i))

-- The true prefix window of read `i` and its corrupted counterpart.
private theorem ed_prefix_window_le (hLn : L ≤ n) (hmL : m ≤ L)
    (hcor : ∀ i, (editDistance (X.extract (T i) (T i + L)) (r i)).ret.distance ≤ e)
    (hX : X.length = n) (i : Fin N) :
    (editDistance ((r i).take m) (X.extract (T i) (T i + m))).ret.distance ≤ 2 * e := by
  have hTi := (T i).isLt
  have hlen : (X.extract (T i) (T i + L)).length = L := by
    rw [length_extract_of_le (X := X) (a := T i) (b := T i + L) (by omega) (by omega)]
    omega
  have h := ed_take_le_two_mul (x := r i) (y := X.extract (T i) (T i + L)) (m := m)
    (by rw [hlen]; exact hmL)
  rw [take_extract X hmL, editDistance_comm (r i)] at h
  exact h.trans (Nat.mul_le_mul_left 2 (hcor i))

-- Reads whose true windows are close pass the overlap test.
private theorem overlapCost_le_of_dist_lt (hLn : L ≤ n) (hmL : m ≤ L)
    (hcor : ∀ i, (editDistance (X.extract (T i) (T i + L)) (r i)).ret.distance ≤ e)
    (hX : X.length = n) {g : ℕ} (i i' : Fin N)
    (hd : Nat.dist (T i + L - m) (T i') < g) :
    overlapCost m (r i) (r i') ≤ 4 * e + 2 * g := by
  have h1 := ed_suffix_window_le hLn hmL hcor hX i
  have h2 := ed_prefix_window_le hLn hmL hcor hX i'
  have hw := editDistance_extract_le X (T i + L - m) (T i') m
  have e1 : T i + L - m + m = T i + L := by omega
  rw [e1] at hw
  have t1 := editDistance_triangle ((r i).drop ((r i).length - m))
    (X.extract (T i + L - m) (T i + L)) ((r i').take m)
  have t2 := editDistance_triangle (X.extract (T i + L - m) (T i + L))
    (X.extract (T i') (T i' + m)) ((r i').take m)
  rw [editDistance_comm (X.extract (T i') (T i' + m))] at t2
  unfold overlapCost
  omega

-- Reads that pass the overlap test have true windows within `m` of each other.
private theorem dist_lt_of_overlapCost_le (hLn : L ≤ n) (hmL : m ≤ L)
    (hcor : ∀ i, (editDistance (X.extract (T i) (T i + L)) (r i)).ret.distance ≤ e)
    (hX : X.length = n) {s τ : ℕ} (hsep : Separated m s X) (hs : τ + 4 * e ≤ s)
    (i i' : Fin N) (hc : overlapCost m (r i) (r i') ≤ τ) :
    Nat.dist (T i + L - m) (T i') < m := by
  have h1 := ed_suffix_window_le hLn hmL hcor hX i
  have h2 := ed_prefix_window_le hLn hmL hcor hX i'
  have hTi := (T i).isLt
  have hTi' := (T i').isLt
  have e1 : T i + L - m + m = T i + L := by omega
  -- the true windows are within `τ + 4 e`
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
  by_contra hcon
  rw [Nat.dist, not_lt] at hcon
  rcases le_total (T i + L - m) (T i') with hle | hle
  · have := hsep (T i + L - m) (T i') (by omega) (by omega)
    omega
  · have := hsep (T i') (T i + L - m) (by omega) (by omega)
    rw [editDistance_comm] at this
    omega

-- **The extension invariant.** With dense starts and separated windows, each step of
-- `extendRight` adds at most `e + m` to the edit distance and advances the true start by more
-- than `L - 2 m`; it stops only near the right end.
private theorem extendRight_spec (hLn : L ≤ n) (hmL : m ≤ L) (h2m : 2 * m + 1 ≤ L)
    (hcor : ∀ i, (editDistance (X.extract (T i) (T i + L)) (r i)).ret.distance ≤ e)
    (hX : X.length = n) {s τ g : ℕ} (hsep : Separated m s X) (hs : τ + 4 * e ≤ s)
    (hτ : 4 * e + 2 * g ≤ τ) (hdense : DenseStarts g T) (a C₀ : ℕ) :
    ∀ (fuel : ℕ) (i : Fin N) (Y : List α), a ≤ T i → n - L + 1 ≤ T i + fuel →
      (L - 2 * m) * (editDistance Y (X.extract a (T i + L))).ret.distance ≤
        C₀ + (e + m) * T i →
      ∃ j : Fin N, T i ≤ T j ∧ n - L + 1 < T j + L - m + g ∧
        (L - 2 * m) * (editDistance (extendRight (univ.val.map r) m τ fuel (r i) Y)
          (X.extract a (T j + L))).ret.distance ≤ C₀ + (e + m) * T j := by
  intro fuel
  induction fuel with
  | zero =>
    intro i Y _ hfuel _
    have := (T i).isLt
    omega
  | succ k ih =>
    intro i Y ha hfuel hinv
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
      · rw [extendRight_succ_none hnext]
        exact hinv
    · obtain ⟨hmem, hc⟩ := mem_and_le_of_nextRead_eq_some hnext
      obtain ⟨i', -, rfl⟩ := Multiset.mem_map.mp hmem
      have hd := dist_lt_of_overlapCost_le hLn hmL hcor hX hsep hs i i' hc
      rw [Nat.dist] at hd
      have hTi' := (T i').isLt
      have hadv : T i + (L - 2 * m) < T i' := by omega
      have hpiece : (editDistance ((r i').drop m)
          (X.extract (T i + L) (T i' + L))).ret.distance ≤ e + m := by
        have hlen : (X.extract (T i') (T i' + L)).length = L := by
          rw [length_extract_of_le (X := X) (a := T i') (b := T i' + L) (by omega) (by omega)]
          omega
        have h1 := ed_drop_le (x := r i') (y := X.extract (T i') (T i' + L)) (m := m)
          (by rw [hlen]; exact hmL)
        rw [drop_extract X hmL, editDistance_comm (r i')] at h1
        have h2 := ed_extract_common_end_le X (T i' + m) (T i + L) (T i' + L)
        have t := editDistance_triangle ((r i').drop m) (X.extract (T i' + m) (T i' + L))
          (X.extract (T i + L) (T i' + L))
        have := hcor i'
        rw [Nat.dist] at h2
        omega
      have happ := editDistance_append_le Y ((r i').drop m) (X.extract a (T i + L))
        (X.extract (T i + L) (T i' + L))
      rw [extract_append_extract X (by omega) (by omega)] at happ
      have hinv' : (L - 2 * m) * (editDistance (Y ++ (r i').drop m)
          (X.extract a (T i' + L))).ret.distance ≤ C₀ + (e + m) * T i' := by
        have hstep : (e + m) * (T i + (L - 2 * m)) ≤ (e + m) * T i' :=
          Nat.mul_le_mul_left _ hadv.le
        calc (L - 2 * m) * (editDistance (Y ++ (r i').drop m)
              (X.extract a (T i' + L))).ret.distance
            ≤ (L - 2 * m) * ((editDistance Y (X.extract a (T i + L))).ret.distance +
                (e + m)) := Nat.mul_le_mul_left _ (by omega)
          _ = (L - 2 * m) * (editDistance Y (X.extract a (T i + L))).ret.distance +
                (e + m) * (L - 2 * m) := by ring
          _ ≤ C₀ + (e + m) * T i + (e + m) * (L - 2 * m) := by omega
          _ = C₀ + (e + m) * (T i + (L - 2 * m)) := by ring
          _ ≤ C₀ + (e + m) * T i' := by omega
      obtain ⟨j, hj1, hj2, hj3⟩ := ih i' (Y ++ (r i').drop m) (by omega) (by omega) hinv'
      refine ⟨j, by omega, hj2, ?_⟩
      rw [extendRight_succ_some hnext]
      exact hj3

-- **The decoder bound.** With dense starts and separated windows, the greedy decoder output
-- `Y` satisfies `(L - 2 m) ed (X, Y) ≤ (L - 2 m) (2 (L + g) + e) + (e + m) n`.
private theorem greedyDecoder_spec (hLn : L ≤ n) (hmL : m ≤ L) (h2m : 2 * m + 1 ≤ L)
    (hcor : ∀ i, (editDistance (X.extract (T i) (T i + L)) (r i)).ret.distance ≤ e)
    (hX : X.length = n) {s τ g : ℕ} (hsep : Separated m s X) (hs : τ + 4 * e ≤ s)
    (hτ : 4 * e + 2 * g ≤ τ) (hdense : DenseStarts g T) (hg1 : 1 ≤ g)
    (hgG : g ≤ n - L + 1) :
    (L - 2 * m) * (editDistance X
        (greedyDecoder (n + 1) m τ (univ.val.map r))).ret.distance ≤
      (L - 2 * m) * (2 * (L + g) + e) + (e + m) * n := by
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
    have hd := dist_lt_of_overlapCost_le hLn hmL hcor hX hsep hs i imin hcon
    have := himin i (mem_univ i)
    rw [Nat.dist] at hd
    omega
  unfold greedyDecoder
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
  have hinit : (L - 2 * m) * (editDistance (r i₁)
      (X.extract (T i₁) (T i₁ + L))).ret.distance ≤ (L - 2 * m) * e + (e + m) * T i₁ := by
    rw [editDistance_comm]
    have := Nat.mul_le_mul_left (L - 2 * m) (hcor i₁)
    omega
  obtain ⟨j, hj1, hj2, hj3⟩ := extendRight_spec hLn hmL h2m hcor hX hsep hs hτ hdense
    (T i₁) ((L - 2 * m) * e) (n + 1) i₁ (r i₁) (le_refl _) (by omega) hinit
  set Y := extendRight (univ.val.map r) m τ (n + 1) (r i₁) (r i₁) with hY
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
  have hmul := Nat.mul_le_mul_left (L - 2 * m) hed
  have hTjn : (e + m) * T j ≤ (e + m) * n := Nat.mul_le_mul_left _ (by omega)
  calc (L - 2 * m) * (editDistance X Y).ret.distance
      ≤ (L - 2 * m) * (T i₁ + (editDistance Y (X.extract (T i₁) (T j + L))).ret.distance +
          (n - (T j + L))) := hmul
    _ = (L - 2 * m) * (T i₁ + (n - (T j + L))) +
          (L - 2 * m) * (editDistance Y (X.extract (T i₁) (T j + L))).ret.distance := by ring
    _ ≤ (L - 2 * m) * (2 * (L + g)) + ((L - 2 * m) * e + (e + m) * T j) := by
        have : T i₁ + (n - (T j + L)) ≤ 2 * (L + g) := by omega
        exact Nat.add_le_add (Nat.mul_le_mul_left _ this) hj3
    _ ≤ (L - 2 * m) * (2 * (L + g) + e) + (e + m) * n := by
        rw [Nat.mul_add (L - 2 * m) (2 * (L + g)) e]
        omega

end Analysis

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
