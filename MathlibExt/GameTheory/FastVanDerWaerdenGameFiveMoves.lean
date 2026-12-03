/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard
import MathlibExt.Combinatorics.FastVanDerWaerdenGameMakerWinsWithinOfTree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathlibExt.GameTheory.FastVanDerWaerdenGameFourMoves
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Five-move wins in the fast van der Waerden game

For four-element sets, a finite strategy tree forces a win within five moves.
The normalized tree and its reflection handle all nonsymmetric sets except the
pattern `{0, 2, 3, 6}` up to signed affine change of coordinates. A separate
finite tree handles that pattern. The collision checks use exact rational
arithmetic; the polynomial identities are checked by Lean.

## References

* Hannah Alpert, Liam Barham, Brian Freidin, Ian Tan, and Alexandra Weiner,
  *Fast Winning Strategies in a Generalized van der Waerden Game*, INTEGERS 26 (2026),
  Article A40, Proposition 1, Example 2, Theorems 6–7, Figures 2 and 6, and Table 1.
-/

set_option autoImplicit false

namespace MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

open Finset

/-- A finite strategy tree with vertices numbered by their root-to-vertex paths. -/
private structure Layout (m p : ℕ) where
  root : Fin m
  path : Fin m → List (Fin m)
  children : Fin m → List (Fin m)
  rootPath : path root = [root]
  starts : ∀ i, [root] <+: path i
  ends : ∀ i, (path i).getLast? = some i
  bounded : ∀ i, (path i).length ≤ p
  height : ∃ i, (path i).length = p
  closedPrefix : ∀ i (k : Fin (p + 1)), 0 < (k : ℕ) → (k : ℕ) ≤ (path i).length →
    ∃ j, path j = (path i).take k
  appendChild : ∀ i j, j ∈ children i → path j = path i ++ [j]
  childOfParent : ∀ i j, (path j).dropLast = path i → j ∈ children i
  branches : ∀ i, i ≠ root → children i ≠ [] →
    ∃ j k, j ∈ children i ∧ k ∈ children i ∧ j ≠ k

-- An injective labeling preserves the finite tree structure. Only the leaf copies
-- need any information about the particular rational labels or the target pattern.
private theorem Layout.wins {m p : ℕ} (L : Layout m p) (S : Finset ℕ)
    (f : Fin m → ℚ) (hf : Function.Injective f)
    (hcopy : ∀ i, L.children i = [] →
      ∃ C ⊆ ((L.path i).map f).toFinset, IsRatCopy (S.image fun s : ℕ ↦ (s : ℚ)) C) :
    MakerWinsWithin S p ∅ ∅ := by
  classical
  let mapped (i : Fin m) := (L.path i).map f
  let N : Finset (List ℚ) := univ.image mapped
  have mem (l : List ℚ) : l ∈ N ↔ ∃ i, mapped i = l := by
    simp [N]
  have present (i : Fin m) : mapped i ∈ N := (mem _).2 ⟨i, rfl⟩
  have last (i : Fin m) : (mapped i).getLast? = some (f i) := by
    simp [mapped, L.ends]
  have inj : Function.Injective mapped := by
    intro i j h
    apply hf
    have h' := congrArg List.getLast? h
    simpa only [last, Option.some.injEq] using h'
  have extend {i j : Fin m} (h : j ∈ L.children i) : mapped j = mapped i ++ [f j] := by
    simp [mapped, L.appendChild i j h]
  have parent {i j : Fin m} {z : ℚ} (h : mapped j = mapped i ++ [z]) :
      j ∈ L.children i := by
    apply L.childOfParent
    apply (List.map_inj_right (fun a b e ↦ hf e)).mp
    rw [List.map_dropLast]
    change (mapped j).dropLast = mapped i
    rw [h]
    exact List.dropLast_concat
  apply makerWinsWithin_of_tree S p (f L.root) N
  · exact (mem _).2 ⟨L.root, by simp [mapped, L.rootPath]⟩
  · intro l hl
    obtain ⟨i, rfl⟩ := (mem l).1 hl
    simpa only [mapped, List.map_singleton] using (L.starts i).map f
  · intro l hl l' hpre hne
    obtain ⟨i, rfl⟩ := (mem l).1 hl
    obtain ⟨s, hs, rfl⟩ := List.prefix_map_iff.mp (show l' <+: (L.path i).map f from hpre)
    have hn : s ≠ [] := fun h ↦ hne (by simp [h])
    have hp : 0 < s.length := List.length_pos_iff.mpr hn
    have hmax := (hs.length_le).trans (L.bounded i)
    let k : Fin (p + 1) := ⟨s.length, Nat.lt_succ_of_le hmax⟩
    obtain ⟨j, hj⟩ := L.closedPrefix i k hp hs.length_le
    exact (mem _).2 ⟨j, congrArg (List.map f) (hj.trans (List.prefix_iff_eq_take.mp hs).symm)⟩
  · intro l₁ hl₁ l₂ hl₂ h
    obtain ⟨i, rfl⟩ := (mem l₁).1 hl₁
    obtain ⟨j, rfl⟩ := (mem l₂).1 hl₂
    rw [last, last] at h
    exact congrArg mapped (hf (Option.some.inj h))
  · constructor
    · intro l hl
      obtain ⟨i, rfl⟩ := (mem l).1 hl
      simpa only [mapped, List.length_map] using L.bounded i
    · obtain ⟨i, hi⟩ := L.height
      exact ⟨mapped i, present i, by simpa only [mapped, List.length_map] using hi⟩
  · intro l hl hleaf
    obtain ⟨i, rfl⟩ := (mem l).1 hl
    apply hcopy i
    cases h : L.children i with
    | nil => rfl
    | cons j js =>
      have hj : j ∈ L.children i := by simp [h]
      exact (hleaf (f j) ((mem _).2 ⟨j, extend hj⟩)).elim
  · intro l hl hne ⟨z, hz⟩
    obtain ⟨i, rfl⟩ := (mem l).1 hl
    obtain ⟨j, hj⟩ := (mem _).1 hz
    have hi : i ≠ L.root := fun h ↦ hne (by simp [h, mapped, L.rootPath])
    have hc : L.children i ≠ [] := fun h ↦ by simpa [h] using parent hj
    obtain ⟨a, b, ha, hb, hab⟩ := L.branches i hi hc
    have distinct : mapped a ≠ mapped b := fun h ↦ hab (inj h)
    let children := N.filter fun l' ↦ mapped i <+: l' ∧ l'.length = (mapped i).length + 1
    have memChild {k : Fin m} (hk : k ∈ L.children i) : mapped k ∈ children := by
      refine Finset.mem_filter.mpr ⟨present k, ?_⟩
      rw [extend hk]
      exact ⟨⟨[f k], rfl⟩, by simp⟩
    change 2 ≤ children.card
    rw [← Finset.card_pair distinct]
    exact Finset.card_le_card (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact memChild ha
      · exact memChild hb)

-- Figure 6. The vertex order is 0, 1, f₀, f₀₀, f₀₁, f₀₁₀, f₀₁₁,
-- f₁, f₁₀, f₁₁, f₁₁₀, f₁₁₁.
private def figureSix : Layout 12 5 where
  root := 0
  path := ![[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 4, 5],
    [0, 1, 2, 4, 6], [0, 1, 7], [0, 1, 7, 8], [0, 1, 7, 9], [0, 1, 7, 9, 10],
    [0, 1, 7, 9, 11]]
  children := ![[1], [2, 7], [3, 4], [], [5, 6], [], [], [8, 9], [], [10, 11], [], []]
  rootPath := by decide
  starts := by decide
  ends := by decide
  bounded := by decide
  height := by decide
  closedPrefix := by decide
  appendChild := by decide
  childOfParent := by decide
  branches := by decide

-- Signed scaling works on both the pattern and the board, including reflection.
private theorem Layout.winsAffine {m p : ℕ} (L : Layout m p) (S : Finset ℕ)
    (f : Fin m → ℚ) (hf : Function.Injective f) (P : Finset ℚ) (k t : ℚ) (hk : k ≠ 0)
    (hS : S.image (fun s : ℕ ↦ (s : ℚ)) = P.image (fun y ↦ k * y + t))
    (hcopy : ∀ i, L.children i = [] → ∃ C ⊆ ((L.path i).map f).toFinset, IsRatCopy P C) :
    MakerWinsWithin S p ∅ ∅ := by
  apply L.wins S (fun i ↦ k * f i) (fun _ _ h ↦ hf (mul_left_cancel₀ hk h))
  intro i hi
  obtain ⟨C, hC, a, b, ha, hB⟩ := hcopy i hi
  refine ⟨C.image (fun y ↦ k * y), ?_, a, k * b - a * t, ha, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hmem := List.mem_toFinset.mp (hC hx)
    rw [List.mem_toFinset, ← show ((L.path i).map f).map (fun y ↦ k * y) =
      (L.path i).map (fun j ↦ k * f j) by simp [List.map_map, Function.comp_def]]
    exact List.mem_map.mpr ⟨x, hmem, rfl⟩
  · rw [hB, hS]
    simp only [Finset.image_image]
    congr 1
    funext y
    simp only [Function.comp_apply]
    ring

-- Figure 2 has the same layout, with different rational labels.
private def figureTwoLabel : Fin 12 → ℚ :=
  ![0, 48, 16, 24, 64, -32, 112, 12, -24, -6, 21, 3]

private theorem figureTwo_winsAffine (S : Finset ℕ) {k t : ℚ} (hk : k ≠ 0)
    (hS : S.image (fun s : ℕ ↦ (s : ℚ)) = ({0, 2, 3, 6} : Finset ℚ).image
      (fun y ↦ k * y + t)) : MakerWinsWithin S 5 ∅ ∅ := by
  apply figureSix.winsAffine S figureTwoLabel (by decide) {0, 2, 3, 6} k t hk hS
  intro i hi
  fin_cases i <;> simp [figureSix] at hi
  · exact ⟨{0, 16, 24, 48}, by decide, 8, 0, by decide,
      by norm_num [Finset.image_insert, Finset.image_singleton]⟩
  · exact ⟨{-32, 0, 16, 64}, by decide, 16, -32, by decide,
      by norm_num [Finset.image_insert, Finset.image_singleton]⟩
  · exact ⟨{16, 48, 64, 112}, by decide, 16, 16, by decide,
      by norm_num [Finset.image_insert, Finset.image_singleton]⟩
  · exact ⟨{-24, 0, 12, 48}, by decide, 12, -24, by decide,
      by norm_num [Finset.image_insert, Finset.image_singleton]⟩
  · exact ⟨{-6, 12, 21, 48}, by decide, 9, -6, by decide,
      by norm_num [Finset.image_insert, Finset.image_singleton]⟩
  · exact ⟨{-6, 0, 3, 12}, by decide, 3, -6, by decide,
      by norm_num [Finset.image_insert, Finset.image_singleton]⟩

end MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

namespace MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

open Finset

-- Normalize the middle gap to one. The common right-hand denominator factors.
private def sixVertex (x z : ℚ) : Fin 12 → ℚ :=
  let s := x + 1 + z
  let d := (x + 1) * (z + 1)
  let q := x * z
  ![0, 1, s / x, (x + 1) / x, -s / q, -(x + 1) * s / q, (q - (z + 1)) / q,
    s / (x + 1), x / (x + 1), s / d, -x * s / d, (d + z) / d]

-- Every possible coincidence not excluded by the strict order is listed explicitly.
private theorem injective_of_vertex_order {f : Fin 12 → ℚ}
    (h54 : f 5 < f 4) (h40 : f 4 < f 0) (h50 : f 5 < f 10)
    (h100 : f 10 < f 0) (h08 : f 0 < f 8) (h09 : f 0 < f 9)
    (h81 : f 8 < f 1) (h91 : f 9 < f 1) (h111 : f 1 < f 11)
    (h117 : f 11 < f 7) (h113 : f 11 < f 3) (h72 : f 7 < f 2)
    (h32 : f 3 < f 2) (h46 : f 4 < f 6) (h68 : f 6 < f 8)
    (h37ne : f 3 ≠ f 7) (h60ne : f 6 ≠ f 0) (h89ne : f 8 ≠ f 9)
    (h96ne : f 9 ≠ f 6) (h104ne : f 10 ≠ f 4) (h106ne : f 10 ≠ f 6) :
    Function.Injective f := by
  have cases (i : Fin 12) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
    fin_cases i <;> decide
  intro i j e
  rcases cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact (h37ne e).elim
    | exact (h37ne e.symm).elim
    | exact (h60ne e).elim
    | exact (h60ne e.symm).elim
    | exact (h89ne e).elim
    | exact (h89ne e.symm).elim
    | exact (h96ne e).elim
    | exact (h96ne e.symm).elim
    | exact (h104ne e).elim
    | exact (h104ne e.symm).elim
    | exact (h106ne e).elim
    | exact (h106ne e.symm).elim
    | exfalso
      linarith only [e, h54, h40, h50, h100, h08, h09, h81, h91, h111, h117, h113, h72,
        h32, h46, h68]

private theorem sixVertex_injective {x z : ℚ} (hx : 0 < x) (hz : 0 < z)
    (h37 : sixVertex x z 3 ≠ sixVertex x z 7)
    (h60 : sixVertex x z 6 ≠ sixVertex x z 0)
    (h89 : sixVertex x z 8 ≠ sixVertex x z 9)
    (h96 : sixVertex x z 9 ≠ sixVertex x z 6)
    (h104 : sixVertex x z 10 ≠ sixVertex x z 4)
    (h106 : sixVertex x z 10 ≠ sixVertex x z 6) :
    Function.Injective (sixVertex x z) := by
  let s := x + 1 + z
  let d := (x + 1) * (z + 1)
  let q := x * z
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hq : 0 < q := mul_pos hx hz
  have hx1 : 0 < x + 1 := by positivity
  have hsd : s < d := by
    dsimp [s, d]
    nlinarith only [hq]
  have hqd : q < d := by
    dsimp [q, d]
    nlinarith only [hx, hz]
  have hx1d : x + 1 < d := by
    dsimp [d]
    nlinarith only [hq, hz]
  have e11 : (d + z) / d = 1 + z / d := by
    rw [add_div, div_self hd.ne']
  have e7 : s / (x + 1) = 1 + z / (x + 1) := by
    rw [show s = (x + 1) + z from rfl, add_div, div_self hx1.ne']
  have e3 : (x + 1) / x = 1 + 1 / x := by
    rw [add_div, div_self hx.ne']
  apply injective_of_vertex_order (f := sixVertex x z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    h37 h60 h89 h96 h104 h106
  · change -(x + 1) * s / q < -s / q
    apply div_lt_div_of_pos_right _ hq
    nlinarith only [mul_pos hx hs]
  · change -s / q < 0
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hs) hq
  · change -(x + 1) * s / q < -x * s / d
    apply (div_lt_div_iff₀ hq hd).2
    have h : x * q < (x + 1) * d := calc
      x * q < x * d := mul_lt_mul_of_pos_left hqd hx
      _ < (x + 1) * d := mul_lt_mul_of_pos_right (by linarith only []) hd
    nlinarith only [mul_lt_mul_of_pos_right h hs]
  · change -x * s / d < 0
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hx) hs) hd
  · change 0 < x / (x + 1)
    exact div_pos hx hx1
  · change 0 < s / d
    exact div_pos hs hd
  · change x / (x + 1) < 1
    exact (div_lt_one hx1).2 (by linarith only [])
  · change s / d < 1
    exact (div_lt_one hd).2 hsd
  · change 1 < (d + z) / d
    exact (one_lt_div hd).2 (by linarith only [hz])
  · change (d + z) / d < s / (x + 1)
    rw [e11, e7]
    apply add_lt_add_right
    apply (div_lt_div_iff₀ hd hx1).2
    exact mul_lt_mul_of_pos_left hx1d hz
  · change (d + z) / d < (x + 1) / x
    rw [e11, e3]
    apply add_lt_add_right
    apply (div_lt_div_iff₀ hd hx).2
    simpa [q, mul_comm] using hqd
  · change s / (x + 1) < s / x
    apply (div_lt_div_iff₀ hx1 hx).2
    exact mul_lt_mul_of_pos_left (by linarith only []) hs
  · change (x + 1) / x < s / x
    apply div_lt_div_of_pos_right _ hx
    dsimp [s]
    linarith only [hz]
  · change -s / q < (q - (z + 1)) / q
    apply div_lt_div_of_pos_right _ hq
    dsimp [s]
    linarith only [hx, hq]
  · change (q - (z + 1)) / q < x / (x + 1)
    apply (div_lt_div_iff₀ hq hx1).2
    dsimp [q, d] at hqd ⊢
    nlinarith only [hqd]

private def normalizedPattern (x z : ℚ) : Finset ℚ := {0, x, x + 1, x + 1 + z}

-- Each leaf needs a copy of four vertices, not necessarily the entire path.
private theorem normalizedCopy {x z a b c d m t : ℚ} (hm : 0 < m)
    (ha : t = a) (hb : m * x + t = b) (hc : m * (x + 1) + t = c)
    (hd : m * (x + 1 + z) + t = d) :
    IsRatCopy (normalizedPattern x z) {a, b, c, d} := by
  refine ⟨m, t, hm, ?_⟩
  simp only [normalizedPattern, Finset.image_insert, Finset.image_singleton, mul_zero, zero_add]
  rw [hb, hc, hd, ha]

private theorem sixVertex_leafCopies {x z : ℚ} (hx : 0 < x) (hz : 0 < z) :
    let f := sixVertex x z
    IsRatCopy (normalizedPattern x z) {f 0, f 1, f 3, f 2} ∧
      IsRatCopy (normalizedPattern x z) {f 5, f 4, f 0, f 2} ∧
      IsRatCopy (normalizedPattern x z) {f 4, f 6, f 1, f 2} ∧
      IsRatCopy (normalizedPattern x z) {f 0, f 8, f 1, f 7} ∧
      IsRatCopy (normalizedPattern x z) {f 10, f 0, f 9, f 7} ∧
      IsRatCopy (normalizedPattern x z) {f 9, f 1, f 11, f 7} := by
  let s := x + 1 + z
  let d := (x + 1) * (z + 1)
  let q := x * z
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hq : 0 < q := mul_pos hx hz
  have hx1 : 0 < x + 1 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply normalizedCopy (m := 1 / x) (t := 0) (by positivity) rfl
    · change (1 / x) * x + 0 = 1
      field_simp [hx.ne']
      ring
    · change (1 / x) * (x + 1) + 0 = (x + 1) / x
      ring
    · change (1 / x) * s + 0 = s / x
      ring
  · apply normalizedCopy (m := s / q) (t := -(x + 1) * s / q) (div_pos hs hq) rfl
    · change s / q * x + -(x + 1) * s / q = -s / q
      ring
    · change s / q * (x + 1) + -(x + 1) * s / q = 0
      ring
    · change s / q * s + -(x + 1) * s / q = s / x
      dsimp [s, q]
      field_simp [hx.ne', hz.ne']
      ring
  · apply normalizedCopy (m := (z + 1) / q) (t := -s / q) (by positivity) rfl
    · change (z + 1) / q * x + -s / q = (q - (z + 1)) / q
      dsimp [s, q]
      ring
    · change (z + 1) / q * (x + 1) + -s / q = 1
      dsimp [s, q]
      field_simp [hx.ne', hz.ne']
      ring
    · change (z + 1) / q * s + -s / q = s / x
      dsimp [s, q]
      field_simp [hx.ne', hz.ne']
      ring
  · apply normalizedCopy (m := 1 / (x + 1)) (t := 0) (by positivity) rfl
    · change (1 / (x + 1)) * x + 0 = x / (x + 1)
      ring
    · change (1 / (x + 1)) * (x + 1) + 0 = 1
      field_simp [hx1.ne']
      ring
    · change (1 / (x + 1)) * s + 0 = s / (x + 1)
      ring
  · apply normalizedCopy (m := s / d) (t := -x * s / d) (div_pos hs hd) rfl
    · change s / d * x + -x * s / d = 0
      ring
    · change s / d * (x + 1) + -x * s / d = s / d
      ring
    · change s / d * s + -x * s / d = s / (x + 1)
      dsimp [s, d]
      field_simp [hx1.ne', (show 0 < z + 1 by positivity).ne']
      ring
  · apply normalizedCopy (m := z / d) (t := s / d) (div_pos hz hd) rfl
    · change z / d * x + s / d = 1
      dsimp [s, d]
      field_simp [hx1.ne', (show 0 < z + 1 by positivity).ne']
      ring
    · change z / d * (x + 1) + s / d = (d + z) / d
      dsimp [s, d]
      ring
    · change z / d * s + s / d = s / (x + 1)
      dsimp [d]
      field_simp [hx1.ne', (show 0 < z + 1 by positivity).ne']

end MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

namespace MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

open Finset

private theorem largerBudget (S : Finset ℕ) (p : ℕ) (M B : Finset ℕ)
    (h : MakerWinsWithin S p M B) : MakerWinsWithin S (p + 1) M B := by
  induction p generalizing M B with
  | zero => exact Or.inl h
  | succ p ih =>
    rcases h with hc | ⟨x, hxM, hxB, hnext⟩
    · exact Or.inl hc
    · exact Or.inr ⟨x, hxM, hxB, fun y hxy hyM hyB ↦
        ih _ _ (hnext y hxy hyM hyB)⟩

private theorem cardFour_points (A : Finset ℚ) (hA : A.card = 4) :
    let e := A.orderEmbOfFin hA
    A = {e 0, e 1, e 2, e 3} := by
  let e := A.orderEmbOfFin hA
  have hu : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simpa only [hu, Finset.image_insert, Finset.image_singleton] using
    (A.image_orderEmbOfFin_univ hA).symm

private theorem symmetry_of_rank_erases {A : Finset ℚ} (hA : A.card = 4)
    {i j : Fin 4} (hij : i < j)
    (h : IsRatCopy (A.erase (A.orderEmbOfFin hA j)) (A.erase (A.orderEmbOfFin hA i))) :
    IsSymmetric A := by
  let i' := i.cast hA.symm
  let j' := j.cast hA.symm
  have hz (p : Fin A.card) : A.orderEmbOfFin hA (p.cast hA) = A.orderEmbOfFin rfl p :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  refine ⟨i', j', hij, ?_⟩
  rw [← hz j', ← hz i']
  simpa [i', j'] using h

private theorem erase_of_insert {A B : Finset ℚ} {a : ℚ}
    (h : A = insert a B) (ha : a ∉ B) : A.erase a = B := by
  subst A
  ext x
  simp only [mem_erase, mem_insert]
  constructor
  · rintro ⟨hne, rfl | hx⟩
    · exact (hne rfl).elim
    · exact hx
  · intro hx
    exact ⟨fun he ↦ ha (he ▸ hx), Or.inr hx⟩

-- A four-point geometric progression about the least point gives a symmetry.
private theorem symmetric_at_least {A : Finset ℚ} (hA : A.card = 4)
    (hg : let e := A.orderEmbOfFin hA; (e 1 - e 0) * (e 3 - e 0) = (e 2 - e 0) ^ 2) :
    IsSymmetric A := by
  let e := A.orderEmbOfFin hA
  let a := e 0
  let b := e 1
  let c := e 2
  let d := e 3
  have hab : a < b := e.strictMono (by decide : (0 : Fin 4) < 1)
  have hbc : b < c := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hcd : c < d := e.strictMono (by decide : (2 : Fin 4) < 3)
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  have hpoints : A = {a, b, c, d} := cardFour_points A hA
  have hsrc : A.erase d = {a, b, c} := by
    apply erase_of_insert
    · rw [hpoints]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · simp [had.ne', hbd.ne', hcd.ne']
  have htgt : A.erase b = {a, c, d} := by
    apply erase_of_insert
    · rw [hpoints]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · simp [hab.ne', hbc.ne, hbd.ne]
  apply symmetry_of_rank_erases hA (i := 1) (j := 3) (by decide)
  change IsRatCopy (A.erase d) (A.erase b)
  rw [hsrc, htgt]
  let k := (c - a) / (b - a)
  have hk : 0 < k := div_pos (sub_pos.mpr hac) (sub_pos.mpr hab)
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have he₀ : k * a + (a - k * a) = a := by ring
  have he₁ : k * b + (a - k * a) = c := by
    dsimp [k]
    field_simp [hne]
    ring
  have he₂ : k * c + (a - k * a) = d := by
    dsimp [k]
    field_simp [hne]
    change (b - a) * (d - a) = (c - a) ^ 2 at hg
    nlinarith only [hg]
  exact ⟨k, a - k * a, hk, by
    simp only [Finset.image_insert, Finset.image_singleton, he₀, he₁, he₂]⟩

-- In the reflected geometric case use the inverse affine map, so the erased
-- ranks remain in increasing order as required by `IsSymmetricOfType`.
private theorem symmetric_at_greatest {A : Finset ℚ} (hA : A.card = 4)
    (hg : let e := A.orderEmbOfFin hA; (e 3 - e 2) * (e 3 - e 0) = (e 3 - e 1) ^ 2) :
    IsSymmetric A := by
  let e := A.orderEmbOfFin hA
  let a := e 0
  let b := e 1
  let c := e 2
  let d := e 3
  have hab : a < b := e.strictMono (by decide : (0 : Fin 4) < 1)
  have hbc : b < c := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hcd : c < d := e.strictMono (by decide : (2 : Fin 4) < 3)
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  have hpoints : A = {a, b, c, d} := cardFour_points A hA
  have hsrc : A.erase c = {a, b, d} := by
    apply erase_of_insert
    · rw [hpoints]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · simp [hac.ne', hbc.ne', hcd.ne]
  have htgt : A.erase a = {b, c, d} := by
    apply erase_of_insert hpoints
    simp [hab.ne, hac.ne, had.ne]
  apply symmetry_of_rank_erases hA (i := 0) (j := 2) (by decide)
  change IsRatCopy (A.erase c) (A.erase a)
  rw [hsrc, htgt]
  let k := (d - c) / (d - b)
  have hk : 0 < k := div_pos (sub_pos.mpr hcd) (sub_pos.mpr hbd)
  have hne : d - b ≠ 0 := (sub_pos.mpr hbd).ne'
  have he₀ : k * a + (d - k * d) = b := by
    dsimp [k]
    field_simp [hne]
    change (d - c) * (d - a) = (d - b) ^ 2 at hg
    nlinarith only [hg]
  have he₁ : k * b + (d - k * d) = c := by
    dsimp [k]
    field_simp [hne]
    ring
  have he₂ : k * d + (d - k * d) = d := by ring
  exact ⟨k, d - k * d, hk, by
    simp only [Finset.image_insert, Finset.image_singleton, he₀, he₁, he₂]⟩

end MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

namespace MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

open Finset

private def hasExceptionalCollision (x z : ℚ) : Prop :=
  let f := sixVertex x z
  f 9 = f 6 ∨ f 10 = f 4 ∨ f 10 = f 6

private theorem cleanVertices {x z : ℚ} (hx : 0 < x) (hz : 0 < z)
    (hLeft : x * z ≠ x + 1) (hRight : x * z ≠ z + 1)
    (h : ¬ hasExceptionalCollision x z) : Function.Injective (sixVertex x z) := by
  have hx1 : 0 < x + 1 := by positivity
  have hd : 0 < (x + 1) * (z + 1) := by positivity
  change ¬ (sixVertex x z 9 = sixVertex x z 6 ∨
    sixVertex x z 10 = sixVertex x z 4 ∨ sixVertex x z 10 = sixVertex x z 6) at h
  have ⟨h₁, h₂₃⟩ := not_or.mp h
  have ⟨h₂, h₃⟩ := not_or.mp h₂₃
  refine sixVertex_injective hx hz ?_ ?_ ?_ h₁ h₂ h₃
  · intro h37
    change (x + 1) / x = (x + 1 + z) / (x + 1) at h37
    have h' := (div_eq_div_iff hx.ne' hx1.ne').mp h37
    apply hLeft
    nlinarith only [h']
  · intro h60
    change (x * z - (z + 1)) / (x * z) = 0 at h60
    have h' := (div_eq_iff (mul_pos hx hz).ne').mp h60
    apply hRight
    linarith only [h']
  · intro h89
    change x / (x + 1) = (x + 1 + z) / ((x + 1) * (z + 1)) at h89
    have h' := (div_eq_div_iff hx1.ne' hd.ne').mp h89
    have hmul : (x + 1) * (x * (z + 1)) = (x + 1) * (x + 1 + z) := by
      linear_combination h'
    have he := mul_left_cancel₀ hx1.ne' hmul
    apply hRight
    nlinarith only [he]

private theorem sixVertex_winsAffine (S : Finset ℕ) {x z k t : ℚ}
    (hx : 0 < x) (hz : 0 < z) (hk : k ≠ 0) (hinj : Function.Injective (sixVertex x z))
    (hS : S.image (fun s : ℕ ↦ (s : ℚ)) = (normalizedPattern x z).image
      (fun y ↦ k * y + t)) : MakerWinsWithin S 5 ∅ ∅ := by
  let f := sixVertex x z
  apply figureSix.winsAffine S f hinj (normalizedPattern x z) k t hk hS
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := sixVertex_leafCopies hx hz
  intro i hi
  fin_cases i <;> simp [figureSix] at hi
  · refine ⟨_, ?_, c₁⟩
    intro y hy
    change y ∈ ([f 0, f 1, f 2, f 3] : List ℚ).toFinset
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    tauto
  · refine ⟨_, ?_, c₂⟩
    intro y hy
    change y ∈ ([f 0, f 1, f 2, f 4, f 5] : List ℚ).toFinset
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    tauto
  · refine ⟨_, ?_, c₃⟩
    intro y hy
    change y ∈ ([f 0, f 1, f 2, f 4, f 6] : List ℚ).toFinset
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    tauto
  · refine ⟨_, ?_, c₄⟩
    intro y hy
    change y ∈ ([f 0, f 1, f 7, f 8] : List ℚ).toFinset
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    tauto
  · refine ⟨_, ?_, c₅⟩
    intro y hy
    change y ∈ ([f 0, f 1, f 7, f 9, f 10] : List ℚ).toFinset
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    tauto
  · refine ⟨_, ?_, c₆⟩
    intro y hy
    change y ∈ ([f 0, f 1, f 7, f 9, f 11] : List ℚ).toFinset
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    tauto

private theorem reflect_normalized (x z : ℚ) : normalizedPattern x z =
    (normalizedPattern z x).image (fun y ↦ -y + (x + 1 + z)) := by
  have h₀ : -(0 : ℚ) + (x + 1 + z) = x + 1 + z := by ring
  have h₁ : -z + (x + 1 + z) = x + 1 := by ring
  have h₂ : -(z + 1) + (x + 1 + z) = x := by ring
  have h₃ : -(z + 1 + x) + (x + 1 + z) = 0 := by ring
  simp only [normalizedPattern, Finset.image_insert, Finset.image_singleton, h₀, h₁, h₂, h₃]
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

-- The final assembly only needs the six exact, two-variable collision cases.
private theorem winsFive_of_collision_certificate
    (certificate : ∀ x z : ℚ, 0 < x → 0 < z → hasExceptionalCollision x z →
      hasExceptionalCollision z x → (x = 3 ∧ z = 2) ∨ (x = 2 ∧ z = 3))
    (S : Finset ℕ) (hS : S.card = 4) : MakerWinsWithin S 5 ∅ ∅ := by
  let A := S.image (fun s : ℕ ↦ (s : ℚ))
  have hA : A.card = 4 := by
    dsimp [A]
    rw [card_image_of_injective _ Nat.cast_injective, hS]
  by_cases hsym : IsSymmetric A
  · exact largerBudget S 4 ∅ ∅ ((makerWinsWithin_four_iff_isSymmetric S hS).2 hsym)
  let e := A.orderEmbOfFin hA
  let a := e 0
  let b := e 1
  let c := e 2
  let d := e 3
  have hab : a < b := e.strictMono (by decide : (0 : Fin 4) < 1)
  have hbc : b < c := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hcd : c < d := e.strictMono (by decide : (2 : Fin 4) < 3)
  let k := c - b
  have hk : 0 < k := sub_pos.mpr hbc
  let x := (b - a) / k
  let z := (d - c) / k
  have hx : 0 < x := div_pos (sub_pos.mpr hab) hk
  have hz : 0 < z := div_pos (sub_pos.mpr hcd) hk
  have ex : k * x = b - a := by
    dsimp [x]
    field_simp [hk.ne']
  have ez : k * z = d - c := by
    dsimp [z]
    field_simp [hk.ne']
  have e1 : k * x + a = b := by linarith only [ex]
  have e2 : k * (x + 1) + a = c := by
    dsimp [k] at ex ⊢
    nlinarith only [ex]
  have e3 : k * (x + 1 + z) + a = d := by
    dsimp [k] at ex ez ⊢
    nlinarith only [ex, ez]
  have hP : A = (normalizedPattern x z).image (fun y ↦ k * y + a) := by
    simpa only [normalizedPattern, Finset.image_insert, Finset.image_singleton, mul_zero,
      zero_add, e1, e2, e3] using cardFour_points A hA
  have hR : A = (normalizedPattern z x).image (fun y ↦ -k * y + (k * (x + 1 + z) + a)) := by
    rw [hP, reflect_normalized x z, Finset.image_image]
    congr 1
    funext y
    simp only [Function.comp_apply]
    ring
  have hLeft : x * z ≠ x + 1 := by
    intro h
    apply hsym
    apply symmetric_at_least hA
    change (b - a) * (d - a) = (c - a) ^ 2
    change ((b - a) / k) * ((d - c) / k) = (b - a) / k + 1 at h
    field_simp [hk.ne'] at h
    dsimp [k] at h
    nlinarith only [h]
  have hRight : x * z ≠ z + 1 := by
    intro h
    apply hsym
    apply symmetric_at_greatest hA
    change (d - c) * (d - a) = (d - b) ^ 2
    change ((b - a) / k) * ((d - c) / k) = (d - c) / k + 1 at h
    field_simp [hk.ne'] at h
    dsimp [k] at h
    nlinarith only [h]
  by_cases h : hasExceptionalCollision x z
  · by_cases hr : hasExceptionalCollision z x
    · have examplePattern : normalizedPattern 2 3 = {0, 2, 3, 6} := by norm_num [normalizedPattern]
      rcases certificate x z hx hz h hr with ⟨hx', hz'⟩ | ⟨hx', hz'⟩
      · apply figureTwo_winsAffine S (neg_ne_zero.mpr hk.ne')
        rwa [hz', hx', examplePattern] at hR
      · apply figureTwo_winsAffine S hk.ne'
        rwa [hx', hz', examplePattern] at hP
    · have hZ : Function.Injective (sixVertex z x) := cleanVertices hz hx
        (by simpa only [mul_comm z x] using hRight)
        (by simpa only [mul_comm z x] using hLeft) hr
      exact sixVertex_winsAffine S hz hx (neg_ne_zero.mpr hk.ne') hZ hR
  · exact sixVertex_winsAffine S hx hz hk.ne' (cleanVertices hx hz hLeft hRight h) hP

end MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

namespace MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

open Polynomial
open scoped Polynomial

-- Strip the nonzero denominators in Table 1, and cancel the common factor
-- x + z + 1 in the second collision equation.
private def collisionOne (x z : ℚ) : ℚ :=
  -x ^ 2 * z ^ 2 + x * z ^ 2 + 2 * x * z + z ^ 2 + x + 2 * z + 1

private def collisionTwo (x z : ℚ) : ℚ := (x + 1) * (z + 1) - x ^ 2 * z

private def collisionThree (x z : ℚ) : ℚ :=
  -x ^ 3 * z - 2 * x ^ 2 * z ^ 2 - 2 * x ^ 2 * z + x * z + z ^ 2 + x + 2 * z + 1

-- Only a few positive integers can be roots after making each eliminant monic.
private theorem monicRootInterval {p : ℤ[X]} {x : ℚ} {c : ℤ} (hm : p.Monic)
    (hc : 0 < c) (hcoeff : p.coeff 0 = c ∨ p.coeff 0 = -c)
    (hx : 0 < x) (hr : aeval x p = 0) :
    ∃ n : ℤ, x = (n : ℚ) ∧ 1 ≤ n ∧ n ≤ c := by
  obtain ⟨n, hn, hdiv⟩ := exists_integer_of_is_root_of_monic hm hr
  have hn' : x = (n : ℚ) := by simpa using hn
  have hn0 : 0 < n := by
    rw [hn'] at hx
    exact_mod_cast hx
  have hd : n ∣ c := by
    rcases hcoeff with h | h
    · simpa only [h] using hdiv
    · simpa only [h, dvd_neg] using hdiv
  exact ⟨n, hn', by omega, Int.le_of_dvd hc hd⟩

private theorem collision11 {x z : ℚ} (hx : 0 < x) (hz : 0 < z)
    (h₁ : collisionOne x z = 0) (h₂ : collisionOne z x = 0) : False := by
  unfold collisionOne at h₁ h₂
  have h : (z - x) * ((x + 1) * (z + 1)) = 0 := by linear_combination h₁ - h₂
  have hp : 0 < (x + 1) * (z + 1) := by positivity
  have he : z = x := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')
  subst z
  have root : x ^ 4 - x ^ 3 - 3 * x ^ 2 - 3 * x - 1 = 0 := by
    linear_combination -h₁
  let p : ℤ[X] := X ^ 4 - X ^ 3 - C 3 * X ^ 2 - C 3 * X - 1
  obtain ⟨n, hn, hn₁, hn₂⟩ := monicRootInterval (p := p) (c := 1)
    (by dsimp [p]; monicity!) (by decide) (Or.inr (by norm_num [p])) hx
    (by simpa only [p, map_add, map_sub, map_mul, map_pow, map_one, aeval_X,
      aeval_C, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_ofNat] using root)
  have hn_one : n = 1 := by omega
  norm_num [hn, hn_one] at root

private theorem collision12 {x z : ℚ} (hx : 0 < x) (hz : 0 < z)
    (h₁ : collisionOne x z = 0) (h₂ : collisionTwo z x = 0) : x = 3 ∧ z = 2 := by
  unfold collisionOne at h₁
  unfold collisionTwo at h₂
  have h : (z ^ 2 * (z + 1) ^ 3) * (z - 2) = 0 := by
    linear_combination (z ^ 4 - 2 * z ^ 3 - z ^ 2 + 2 * z + 1) * h₁ +
      (-x * z ^ 4 + x * z ^ 3 + z ^ 4 + x * z ^ 2 - 3 * z ^ 2 - 3 * z - 1) * h₂
  have hp : 0 < z ^ 2 * (z + 1) ^ 3 := by positivity
  have hz₂ : z = 2 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne')
  subst z
  have h' : -(4 * x + 3) * (x - 3) = 0 := by linear_combination h₁
  have hpos : 0 < 4 * x + 3 := by positivity
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (neg_ne_zero.mpr hpos.ne')), rfl⟩

private theorem collision13 {x z : ℚ} (hx : 0 < x) (hz : 0 < z)
    (h₁ : collisionOne x z = 0) (h₃ : collisionThree z x = 0) : False := by
  unfold collisionOne at h₁
  unfold collisionThree at h₃
  let m := z ^ 4 + 3 * z ^ 3 - z - 1
  let n := 2 * z ^ 3 + z ^ 2 - z - 1
  let k := z ^ 4 + 3 * z ^ 3 + 2 * z ^ 2 - z - 1
  have hL : (z + 1) * (m * x + n) = 0 := by
    dsimp [m, n]
    linear_combination (2 * z ^ 2 - 1) * h₁ - z ^ 2 * h₃
  have hR : (x * (z + 1)) * (n * x + k) = 0 := by
    dsimp [n, k]
    linear_combination (z + 1) * h₁ - (z + 1) ^ 2 * h₃
  have hzl : 0 < z + 1 := by positivity
  have hₗ := (mul_eq_zero.mp hL).resolve_left hzl.ne'
  have hᵣ := (mul_eq_zero.mp hR).resolve_left (mul_pos hx hzl).ne'
  have hr : z ^ 3 * (z ^ 5 + 6 * z ^ 4 + 7 * z ^ 3 - 5 * z - 2) = 0 := by
    dsimp [m, n, k] at hₗ hᵣ
    linear_combination -(2 * z ^ 3 + z ^ 2 - z - 1) * hₗ +
      (z ^ 4 + 3 * z ^ 3 - z - 1) * hᵣ
  have root := (mul_eq_zero.mp hr).resolve_left (pow_pos hz 3).ne'
  let p : ℤ[X] := X ^ 5 + C 6 * X ^ 4 + C 7 * X ^ 3 - C 5 * X - C 2
  obtain ⟨a, ha, ha₁, ha₂⟩ := monicRootInterval (p := p) (c := 2)
    (by dsimp [p]; monicity!) (by decide) (Or.inr (by norm_num [p])) hz
    (by simpa only [p, map_add, map_sub, map_mul, map_pow, map_one, aeval_X,
      aeval_C, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_ofNat] using root)
  interval_cases a <;> norm_num [ha] at root

private theorem collision22 {x z : ℚ} (hx : 0 < x) (hz : 0 < z)
    (h₁ : collisionTwo x z = 0) (h₂ : collisionTwo z x = 0) : False := by
  unfold collisionTwo at h₁ h₂
  have h : (z - x) * (x * z) = 0 := by linear_combination h₁ - h₂
  have he : z = x := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_pos hx hz).ne')
  subst z
  have root : x ^ 3 - x ^ 2 - 2 * x - 1 = 0 := by linear_combination -h₁
  let p : ℤ[X] := X ^ 3 - X ^ 2 - C 2 * X - 1
  obtain ⟨n, hn, hn₁, hn₂⟩ := monicRootInterval (p := p) (c := 1)
    (by dsimp [p]; monicity!) (by decide) (Or.inr (by norm_num [p])) hx
    (by simpa only [p, map_add, map_sub, map_mul, map_pow, map_one, aeval_X,
      aeval_C, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_ofNat] using root)
  have hn_one : n = 1 := by omega
  norm_num [hn, hn_one] at root

private theorem collision23 {x z : ℚ} (hx : 0 < x)
    (h₂ : collisionTwo x z = 0) (h₃ : collisionThree z x = 0) : False := by
  unfold collisionTwo at h₂
  unfold collisionThree at h₃
  have h : (x ^ 2 * (x + 1) ^ 2) * (x ^ 4 - 3 * x ^ 3 - x ^ 2 + 3 * x + 2) = 0 := by
    linear_combination (x ^ 6 - 3 * x ^ 5 + 5 * x ^ 3 - 3 * x - 1) * h₃ +
      (-2 * x ^ 6 * z - x ^ 5 * z ^ 2 + 2 * x ^ 5 * z + 2 * x ^ 4 * z ^ 2 - x ^ 5 +
        5 * x ^ 4 * z + x ^ 3 * z ^ 2 - 3 * x ^ 4 - 2 * x ^ 3 * z - 2 * x ^ 2 * z ^ 2 -
        4 * x ^ 2 * z - x * z ^ 2 + 5 * x ^ 2 - x * z + 4 * x + 1) * h₂
  have hp : 0 < x ^ 2 * (x + 1) ^ 2 := by positivity
  have root := (mul_eq_zero.mp h).resolve_left hp.ne'
  let p : ℤ[X] := X ^ 4 - C 3 * X ^ 3 - X ^ 2 + C 3 * X + C 2
  obtain ⟨n, hn, hn₁, hn₂⟩ := monicRootInterval (p := p) (c := 2)
    (by dsimp [p]; monicity!) (by decide) (Or.inl (by norm_num [p])) hx
    (by simpa only [p, map_add, map_sub, map_mul, map_pow, map_one, aeval_X,
      aeval_C, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_ofNat] using root)
  interval_cases n <;> norm_num [hn] at root

private theorem collision33 {x z : ℚ} (hx : 0 < x) (hz : 0 < z)
    (h₁ : collisionThree x z = 0) (h₂ : collisionThree z x = 0) : False := by
  unfold collisionThree at h₁ h₂
  have h : (z - x) * (x ^ 2 * z + x * z ^ 2 + 2 * x * z + x + z + 1) = 0 := by
    linear_combination h₁ - h₂
  have hp : 0 < x ^ 2 * z + x * z ^ 2 + 2 * x * z + x + z + 1 := by positivity
  have he : z = x := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')
  subst z
  let y := 3 * x
  have hy : 0 < y := by dsimp [y]; positivity
  have root : y ^ 4 + 2 * y ^ 3 - 6 * y ^ 2 - 27 * y - 27 = 0 := by
    dsimp [y]
    linear_combination -27 * h₁
  let p : ℤ[X] := X ^ 4 + C 2 * X ^ 3 - C 6 * X ^ 2 - C 27 * X - C 27
  obtain ⟨n, hn, hn₁, hn₂⟩ := monicRootInterval (p := p) (c := 27)
    (by dsimp [p]; monicity!) (by decide) (Or.inr (by norm_num [p])) hy
    (by simpa only [p, map_add, map_sub, map_mul, map_pow, map_one, aeval_X,
      aeval_C, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_ofNat] using root)
  interval_cases n <;> norm_num [hn] at root

end MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

namespace MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

private theorem exceptional_collision_zeros {x z : ℚ} (hx : 0 < x) (hz : 0 < z)
    (h : hasExceptionalCollision x z) :
    collisionOne x z = 0 ∨ collisionTwo x z = 0 ∨ collisionThree x z = 0 := by
  let s := x + 1 + z
  let d := (x + 1) * (z + 1)
  let q := x * z
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hq : 0 < q := mul_pos hx hz
  rcases h with h | h | h
  · change s / d = (q - (z + 1)) / q at h
    have e := (div_eq_div_iff hd.ne' hq.ne').mp h
    left
    unfold collisionOne
    dsimp [s, d, q] at e
    linear_combination e
  · change -x * s / d = -s / q at h
    have e := (div_eq_div_iff hd.ne' hq.ne').mp h
    have hm : s * (d - x ^ 2 * z) = 0 := by
      dsimp [q] at e
      linear_combination e
    exact Or.inr (Or.inl ((mul_eq_zero.mp hm).resolve_left hs.ne'))
  · change -x * s / d = (q - (z + 1)) / q at h
    have e := (div_eq_div_iff hd.ne' hq.ne').mp h
    right; right
    unfold collisionThree
    dsimp [s, d, q] at e
    linear_combination e

private theorem double_collision {x z : ℚ} (hx : 0 < x) (hz : 0 < z)
    (h : hasExceptionalCollision x z) (hr : hasExceptionalCollision z x) :
    (x = 3 ∧ z = 2) ∨ (x = 2 ∧ z = 3) := by
  rcases exceptional_collision_zeros hx hz h with h₁ | h₂ | h₃ <;>
    rcases exceptional_collision_zeros hz hx hr with r₁ | r₂ | r₃
  · exact (collision11 hx hz h₁ r₁).elim
  · exact Or.inl (collision12 hx hz h₁ r₂)
  · exact (collision13 hx hz h₁ r₃).elim
  · obtain ⟨rz, rx⟩ := collision12 hz hx r₁ h₂
    exact Or.inr ⟨rx, rz⟩
  · exact (collision22 hx hz h₂ r₂).elim
  · exact (collision23 hx h₂ r₃).elim
  · exact (collision13 hz hx r₁ h₃).elim
  · exact (collision23 hz r₂ h₃).elim
  · exact (collision33 hx hz h₃ r₃).elim

end MetaMathlibExt.FastVanDerWaerdenGame.FiveMoveStrategy

namespace MetaMathlibExt.FastVanDerWaerdenGame

open FiveMoveStrategy in
/-- **Maker wins the $S$-game in five moves when $|S| = 4$.** If $S$ is a set of four natural
numbers, then, starting from the position where no number has been claimed, Maker wins the
$S$-game within $5$ moves.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Theorem 7
(`integers-2026-A40-thm-7`). -/
public theorem makerWinsWithin_five_of_card_eq_four (S : Finset ℕ)
    (hS : S.card = 4) :
    MakerWinsWithin S 5 ∅ ∅ :=
  winsFive_of_collision_certificate (fun _ _ ↦ double_collision) S hS

end MetaMathlibExt.FastVanDerWaerdenGame
