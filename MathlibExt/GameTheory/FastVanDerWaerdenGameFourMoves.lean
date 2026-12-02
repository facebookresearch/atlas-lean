/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard
import MathlibExt.Combinatorics.FastVanDerWaerdenGameMakerWinsWithinOfTree
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Four-move wins in the fast van der Waerden game

Necessity follows from the general symmetry theorem for a win in `S.card` moves.
For sufficiency, the possible symmetry types give the rational strategy trees in Figures 4 and 5.
The finite-tree criterion `makerWinsWithin_of_tree` (Proposition 1) turns each such tree into a
winning strategy on the natural numbers.

## References

* Hannah Alpert, Liam Barham, Brian Freidin, Ian Tan, and Alexandra Weiner,
  *Fast Winning Strategies in a Generalized van der Waerden Game*, INTEGERS 26 (2026),
  Article A40, Proposition 1 and Theorem 6 (Figures 4 and 5).
-/

set_option autoImplicit false

namespace MetaMathlibExt.FastVanDerWaerdenGame

open Finset

-- The common shape of Figures 4 and 5, before duplicating the branch above the root.
private structure FourFork (A : Finset ℚ) where
  u : ℚ
  x : ℚ
  a : ℚ
  b : ℚ
  y : ℚ
  c : ℚ
  d : ℚ
  nodup : [0, u, x, a, b, y, c, d].Nodup
  left₀ : IsRatCopy A {0, u, x, a}
  left₁ : IsRatCopy A {0, u, x, b}
  right₀ : IsRatCopy A {0, u, y, c}
  right₁ : IsRatCopy A {0, u, y, d}

-- A signed change of coordinates on the pattern and the board leaves the leaf scales positive.
private theorem copy_image_mul {A B : Finset ℚ} (hAB : IsRatCopy A B) (m t : ℚ) :
    IsRatCopy (A.image fun z ↦ m * z + t) (B.image fun z ↦ m * z) := by
  obtain ⟨a, b, ha, rfl⟩ := hAB
  refine ⟨a, m * b - a * t, ha, ?_⟩
  rw [image_image, image_image]
  congr 1
  funext z
  simp only [Function.comp_apply]
  ring

private def FourFork.image {A : Finset ℚ} (F : FourFork A) {m : ℚ} (hm : m ≠ 0) (t : ℚ) :
    FourFork (A.image fun z ↦ m * z + t) := by
  obtain ⟨u, x, a, b, y, c, d, hn, ha, hb, hc, hd⟩ := F
  refine ⟨m * u, m * x, m * a, m * b, m * y, m * c, m * d, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.map_cons, List.map_nil, mul_zero] using
      hn.map (mul_right_injective₀ hm)
  · simpa only [image_insert, image_singleton, mul_zero] using copy_image_mul ha m t
  · simpa only [image_insert, image_singleton, mul_zero] using copy_image_mul hb m t
  · simpa only [image_insert, image_singleton, mul_zero] using copy_image_mul hc m t
  · simpa only [image_insert, image_singleton, mul_zero] using copy_image_mul hd m t

-- Figure 4 works directly for every k > 0, including decreasing gaps and an arithmetic progression.
private def geometricFork (k : ℚ) (hk : 0 < k) : FourFork {0, 1, 1 + k, 1 + k + k ^ 2} := by
  let t := 1 + k
  let w := 1 + k + k ^ 2
  have ht : 1 < t := by dsimp [t]; linarith
  have ht₀ : 0 < t := by linarith
  have hkt : k < k * t := by nlinarith only [mul_pos hk (sub_pos.mpr ht)]
  have htw : t < w := by dsimp [t, w]; nlinarith only [sq_pos_of_pos hk]
  have hww : w < t * t := by dsimp [t, w]; nlinarith only [hk]
  have h0 : -1 / k < -1 / (k * t) := by
    simpa only [neg_div, neg_lt_neg_iff] using one_div_lt_one_div_of_lt hk hkt
  have h1 : -1 / (k * t) < 0 := div_neg_of_neg_of_pos (by norm_num) (mul_pos hk ht₀)
  have h2 : 0 < 1 / t := one_div_pos.mpr ht₀
  have h3 : 1 / t < 1 := (div_lt_one ht₀).mpr ht
  have h4 : 1 < w / t := (one_lt_div ht₀).mpr htw
  have h5 : w / t < t := (div_lt_iff₀ ht₀).mpr hww
  refine ⟨1, 1 / t, -1 / (k * t), w / t, t, -1 / k, w, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      not_or]
    repeat' constructor
    all_goals (intro h; linarith only [h, h0, h1, h2, h3, h4, h5, htw])
  · change IsRatCopy {0, 1, t, w} _
    refine ⟨1 / (k * t), -1 / (k * t), by positivity, ?_⟩
    have he₁ : 1 / (k * t) * 1 + -1 / (k * t) = 0 := by ring
    have he₂ : 1 / (k * t) * t + -1 / (k * t) = 1 / t := by
      field_simp [hk.ne', ht₀.ne']; dsimp [t]; ring
    have he₃ : 1 / (k * t) * w + -1 / (k * t) = 1 := by
      field_simp [hk.ne', ht₀.ne']; dsimp [w, t]; ring
    simp only [image_insert, image_singleton, mul_zero, zero_add, he₁, he₂, he₃]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · change IsRatCopy {0, 1, t, w} _
    refine ⟨1 / t, 0, by positivity, ?_⟩
    have he₂ : 1 / t * t = 1 := by field_simp [ht₀.ne']
    have he₃ : 1 / t * w = w / t := by ring
    simp only [image_insert, image_singleton, mul_zero, mul_one, add_zero, he₂, he₃]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · change IsRatCopy {0, 1, t, w} _
    refine ⟨1 / k, -1 / k, by positivity, ?_⟩
    have he₁ : 1 / k * 1 + -1 / k = 0 := by ring
    have he₂ : 1 / k * t + -1 / k = 1 := by field_simp [hk.ne']; dsimp [t]; ring
    have he₃ : 1 / k * w + -1 / k = t := by field_simp [hk.ne']; dsimp [w, t]; ring
    simp only [image_insert, image_singleton, mul_zero, zero_add, he₁, he₂, he₃]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · change IsRatCopy {0, 1, t, w} {0, 1, t, w}
    exact ⟨1, 0, one_pos, by simp⟩

-- Figure 5, with its four increasing affine leaf maps.
private def zeroGeometricFork (k : ℚ) (hk : 1 < k) : FourFork {0, 1, k, k ^ 2} := by
  let t := k - 1
  have hk₀ : 0 < k := by linarith
  have ht : 0 < t := sub_pos.mpr hk
  have htk : t < k := by dsimp [t]; linarith
  have hkk : k < k ^ 2 := by nlinarith only [mul_pos hk₀ (sub_pos.mpr hk)]
  have h0 : -1 / t < -1 / k := by
    simpa only [neg_div, neg_lt_neg_iff] using one_div_lt_one_div_of_lt ht htk
  have h1 : -1 / k < 0 := div_neg_of_neg_of_pos (by norm_num) hk₀
  have h2 : 0 < 1 / k ^ 2 := by positivity
  have h3 : 1 / k ^ 2 < 1 / k := one_div_lt_one_div_of_lt hk₀ hkk
  have h4 : 1 / k < 1 := (div_lt_one hk₀).mpr hk
  have h5 : k < 1 + k := by linarith
  refine ⟨1, 1 / k, 1 / k ^ 2, k, -1 / t, -1 / k, 1 + k, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      not_or]
    repeat' constructor
    all_goals (intro h; linarith only [h, h0, h1, h2, h3, h4, hk, h5])
  · refine ⟨1 / k ^ 2, 0, by positivity, ?_⟩
    have he₂ : 1 / k ^ 2 * k = 1 / k := by field_simp [hk₀.ne']
    have he₃ : 1 / k ^ 2 * k ^ 2 = 1 := by field_simp [hk₀.ne']
    simp only [image_insert, image_singleton, mul_zero, mul_one, add_zero, he₂, he₃]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨1 / k, 0, by positivity, ?_⟩
    have he₂ : 1 / k * k = 1 := by field_simp [hk₀.ne']
    have he₃ : 1 / k * k ^ 2 = k := by field_simp [hk₀.ne']
    simp only [image_insert, image_singleton, mul_zero, mul_one, add_zero, he₂, he₃]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨1 / (k * t), -1 / t, by positivity, ?_⟩
    have he₁ : 1 / (k * t) * 1 + -1 / t = -1 / k := by
      field_simp [hk₀.ne', ht.ne']; dsimp [t]; ring
    have he₂ : 1 / (k * t) * k + -1 / t = 0 := by field_simp [hk₀.ne', ht.ne']; ring
    have he₃ : 1 / (k * t) * k ^ 2 + -1 / t = 1 := by
      field_simp [hk₀.ne', ht.ne']; dsimp [t]; ring
    simp only [image_insert, image_singleton, mul_zero, zero_add, he₁, he₂, he₃]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  · refine ⟨1 / t, -1 / t, by positivity, ?_⟩
    have he₁ : 1 / t * 1 + -1 / t = 0 := by ring
    have he₂ : 1 / t * k + -1 / t = 1 := by field_simp [ht.ne']; dsimp [t]; ring
    have he₃ : 1 / t * k ^ 2 + -1 / t = 1 + k := by field_simp [ht.ne']; dsimp [t]; ring
    simp only [image_insert, image_singleton, mul_zero, zero_add, he₁, he₂, he₃]
    ext z
    simp only [mem_insert, mem_singleton]
    tauto

-- An increasing affine map between two erasures matches their remaining ranks in order.
private theorem affine_erase_four {A : Finset ℚ} (hA : A.card = 4) (i j : Fin 4)
    {k b : ℚ} (hk : 0 < k)
    (hcopy : A.erase (A.orderEmbOfFin hA i) =
      (A.erase (A.orderEmbOfFin hA j)).image (fun x ↦ k * x + b)) (r : Fin 3) :
    k * A.orderEmbOfFin hA (j.succAbove r) + b = A.orderEmbOfFin hA (i.succAbove r) := by
  let z := A.orderEmbOfFin hA
  let f (x : ℚ) := k * x + b
  have herase (p : Fin 4) : Set.range (z ∘ p.succAbove) = ↑(A.erase (z p)) := by
    ext x
    change (∃ s : Fin 3, z (p.succAbove s) = x) ↔ x ∈ A.erase (z p)
    rw [mem_erase]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨fun h ↦ Fin.succAbove_ne p s (z.injective h), A.orderEmbOfFin_mem hA _⟩
    · rintro ⟨hne, hx⟩
      have hx' : x ∈ Set.range z := by rwa [A.range_orderEmbOfFin hA]
      obtain ⟨q, rfl⟩ := hx'
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq (fun h : q = p ↦ hne (congrArg z h))
      exact ⟨s, congrArg z hs⟩
  have hf : StrictMono f := fun _ _ h ↦ (add_lt_add_iff_right b).mpr (mul_lt_mul_of_pos_left h hk)
  have hm (p : Fin 4) : StrictMono (z ∘ p.succAbove) :=
    z.strictMono.comp (Fin.strictMono_succAbove p)
  have hrange : Set.range (f ∘ z ∘ j.succAbove) = Set.range (z ∘ i.succAbove) := by
    rw [Set.range_comp, herase, herase, hcopy, Finset.coe_image]
  exact congrFun (((hf.comp (hm j)).range_inj_of_wellFoundedLT (hm i)).mp hrange) r

private theorem fork_of_symmetric_four {A : Finset ℚ} (hA : A.card = 4)
    (h : IsSymmetric A) : Nonempty (FourFork A) := by
  obtain ⟨i, j, hsym⟩ := h
  have hcases := isSymmetricOfType_cases A (by omega) i j hsym
  obtain ⟨_, k, b, hk, hcopy⟩ := hsym
  let z := A.orderEmbOfFin hA
  let z₀ := z 0
  let z₁ := z 1
  let z₂ := z 2
  let z₃ := z 3
  have hcopy' : A.erase (z (i.cast hA)) = (A.erase (z (j.cast hA))).image (fun x ↦ k * x + b) := by
    have hz (p : Fin A.card) : z (p.cast hA) = A.orderEmbOfFin rfl p :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    simpa only [hz] using hcopy
  have hr := affine_erase_four hA (i.cast hA) (j.cast hA) hk hcopy'
  have he : A = {z₀, z₁, z₂, z₃} := by
    have hu : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    simpa only [hu, image_insert, image_singleton] using (A.image_orderEmbOfFin_univ hA).symm
  have h01 : z₀ < z₁ := z.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 : z₁ < z₂ := z.strictMono (by decide : (1 : Fin 4) < 2)
  have h23 : z₂ < z₃ := z.strictMono (by decide : (2 : Fin 4) < 3)
  rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · -- The three consecutive gaps have common ratio k, even when k ≤ 1.
    have hj' : j.cast hA = 3 := Fin.ext (by simpa [hA] using hj)
    rw [show i.cast hA = 0 from Fin.ext hi, hj'] at hr
    have f₀ : k * z₀ + b = z₁ := hr 0
    have f₁ : k * z₁ + b = z₂ := hr 1
    have f₂ : k * z₂ + b = z₃ := hr 2
    let d := z₁ - z₀
    have hd : 0 < d := sub_pos.mpr h01
    have h₁ : d * 1 + z₀ = z₁ := by dsimp [d]; ring
    have h₂ : d * (1 + k) + z₀ = z₂ := by dsimp [d]; linear_combination f₁ - f₀
    have h₃ : d * (1 + k + k ^ 2) + z₀ = z₃ := by
      dsimp [d] at h₂ ⊢
      linear_combination f₂ - f₁ + (k + 1) * h₂
    have hf : A = ({0, 1, 1 + k, 1 + k + k ^ 2} : Finset ℚ).image (fun z ↦ d * z + z₀) := by
      rw [he]
      simp only [image_insert, image_singleton, mul_zero, zero_add, h₁, h₂, h₃]
    rw [hf]
    exact ⟨(geometricFork k hk).image hd.ne' z₀⟩
  · -- The affine rank map fixes the least point and scales the other gaps from it.
    have hj' : j.cast hA = 3 := Fin.ext (by simpa [hA] using hj)
    rw [show i.cast hA = 1 from Fin.ext hi, hj'] at hr
    have f₀ : k * z₀ + b = z₀ := hr 0
    have f₁ : k * z₁ + b = z₂ := hr 1
    have f₂ : k * z₂ + b = z₃ := hr 2
    let d := z₁ - z₀
    have hd : 0 < d := sub_pos.mpr h01
    have h₁ : d * 1 + z₀ = z₁ := by dsimp [d]; ring
    have h₂ : d * k + z₀ = z₂ := by dsimp [d]; linear_combination f₁ - f₀
    have h₃ : d * k ^ 2 + z₀ = z₃ := by linear_combination f₂ - f₀ + k * h₂
    have hk₁ : 1 < k := by
      by_contra! hk₁
      nlinarith only [h₁, h₂, h12, mul_nonneg hd.le (sub_nonneg.mpr hk₁)]
    have hf : A = ({0, 1, k, k ^ 2} : Finset ℚ).image (fun z ↦ d * z + z₀) := by
      rw [he]
      simp only [image_insert, image_singleton, mul_zero, zero_add, h₁, h₂, h₃]
    rw [hf]
    exact ⟨(zeroGeometricFork k hk₁).image hd.ne' z₀⟩
  · -- The map now fixes the greatest point; reflection reverses the order of the ranks.
    have hj' : j.cast hA = 2 := Fin.ext (by simpa [hA] using hj)
    rw [show i.cast hA = 0 from Fin.ext hi, hj'] at hr
    have f₀ : k * z₀ + b = z₁ := hr 0
    have f₁ : k * z₁ + b = z₂ := hr 1
    have f₃ : k * z₃ + b = z₃ := hr 2
    have hb : k * (z₁ - z₃) = z₂ - z₃ := by linear_combination f₁ - f₃
    have ha : k * (z₀ - z₃) = z₁ - z₃ := by linear_combination f₀ - f₃
    have hk₁ : k < 1 := by
      by_contra! hk₁
      nlinarith only [hb, h12, mul_nonneg (sub_nonneg.mpr hk₁) (sub_nonneg.mpr (h12.trans h23).le)]
    let d := z₂ - z₃
    have hd : d < 0 := sub_neg.mpr h23
    have h₁ : d * 1 + z₃ = z₂ := by dsimp [d]; ring
    have hdiv (z w : ℚ) (hzw : k * (z - z₃) = w - z₃) : z = (w - z₃) / k + z₃ := by
      rw [show (w - z₃) / k = z - z₃ from (div_eq_iff hk.ne').mpr (by linarith only [hzw])]
      ring
    have h₂ : d * (1 / k) + z₃ = z₁ := by rw [hdiv _ _ hb]; dsimp [d]; ring
    have h₃ : d * (1 / k) ^ 2 + z₃ = z₀ := by rw [hdiv _ _ ha, ← h₂]; ring
    have hf : A = ({0, 1, 1 / k, (1 / k) ^ 2} : Finset ℚ).image (fun z ↦ d * z + z₃) := by
      rw [he]
      simp only [image_insert, image_singleton, mul_zero, zero_add, h₁, h₂, h₃]
      ext z
      simp only [mem_insert, mem_singleton]
      tauto
    rw [hf]
    exact ⟨(zeroGeometricFork (1 / k) ((one_lt_div hk).mpr hk₁)).image hd.ne z₃⟩

-- Figures 4 and 5 as the trees of Proposition 1 (`makerWinsWithin_of_tree`).
open scoped Classical in
private theorem winsFour_of_fork (S : Finset ℕ) {u x a b y c d : ℚ}
    (hn : [0, u, x, a, b, y, c, d].Nodup)
    (ha : IsRatCopy (S.image fun s : ℕ ↦ (s : ℚ)) {0, u, x, a})
    (hb : IsRatCopy (S.image fun s : ℕ ↦ (s : ℚ)) {0, u, x, b})
    (hc : IsRatCopy (S.image fun s : ℕ ↦ (s : ℚ)) {0, u, y, c})
    (hd : IsRatCopy (S.image fun s : ℕ ↦ (s : ℚ)) {0, u, y, d}) :
    MakerWinsWithin S 4 ∅ ∅ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨h0u, h0x, h0a, h0b, h0y, h0c, h0d⟩, ⟨hux, hua, hub, huy, huc, hud⟩,
    ⟨hxa, hxb, hxy, hxc, hxd⟩, ⟨hab, hay, hac, had⟩, ⟨hby, hbc, hbd⟩, ⟨hyc, hyd⟩, hcd⟩ := hn
  let N : Finset (List ℚ) := {[0], [0, u], [0, u, x], [0, u, x, a], [0, u, x, b], [0, u, y],
    [0, u, y, c], [0, u, y, d]}
  have mem (l : List ℚ) : l ∈ N ↔ l = [0] ∨ l = [0, u] ∨ l = [0, u, x] ∨ l = [0, u, x, a] ∨
      l = [0, u, x, b] ∨ l = [0, u, y] ∨ l = [0, u, y, c] ∨ l = [0, u, y, d] := by
    simp only [N, Finset.mem_insert, Finset.mem_singleton]
  apply makerWinsWithin_of_tree S 4 0 N
  · exact (mem _).2 (Or.inl rfl)
  · intro l hl
    rcases (mem l).1 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro l hl l' hl' hne
    rw [← List.mem_inits] at hl'
    rcases (mem l).1 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.inits, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hl' <;>
      rcases hl' with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | simp [mem]
  · intro l₁ hl₁ l₂ hl₂ he
    rcases (mem l₁).1 hl₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (mem l₂).1 hl₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · refine ⟨fun l hl ↦ ?_, [0, u, x, a], (mem _).2 (by simp), rfl⟩
    rcases (mem l).1 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro l hl hleaf
    rcases (mem l).1 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ((mem _).2 (by simp)) (hleaf u)
    · exact absurd ((mem _).2 (by simp)) (hleaf x)
    · exact absurd ((mem _).2 (by simp)) (hleaf a)
    · exact ⟨_, fun v hv ↦ by simpa using hv, ha⟩
    · exact ⟨_, fun v hv ↦ by simpa using hv, hb⟩
    · exact absurd ((mem _).2 (by simp)) (hleaf c)
    · exact ⟨_, fun v hv ↦ by simpa using hv, hc⟩
    · exact ⟨_, fun v hv ↦ by simpa using hv, hd⟩
  · intro l hl hroot ⟨z, hz⟩
    have two {p q : List ℚ} (hpq : p ≠ q) (hp : p ∈ N.filter fun l' ↦ l <+: l' ∧
        l'.length = l.length + 1) (hq : q ∈ N.filter fun l' ↦ l <+: l' ∧
        l'.length = l.length + 1) :
        2 ≤ (N.filter fun l' ↦ l <+: l' ∧ l'.length = l.length + 1).card := by
      rw [← Finset.card_pair hpq]
      exact Finset.card_le_card (by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption)
    rcases (mem l).1 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hroot
    · exact two (p := [0, u, x]) (q := [0, u, y]) (by simp [hxy])
        (Finset.mem_filter.2 ⟨(mem _).2 (by simp), by simp⟩)
        (Finset.mem_filter.2 ⟨(mem _).2 (by simp), by simp⟩)
    · exact two (p := [0, u, x, a]) (q := [0, u, x, b]) (by simp [hab])
        (Finset.mem_filter.2 ⟨(mem _).2 (by simp), by simp⟩)
        (Finset.mem_filter.2 ⟨(mem _).2 (by simp), by simp⟩)
    · exfalso; rcases (mem _).1 hz with h | h | h | h | h | h | h | h <;> simp at h
    · exfalso; rcases (mem _).1 hz with h | h | h | h | h | h | h | h <;> simp at h
    · exact two (p := [0, u, y, c]) (q := [0, u, y, d]) (by simp [hcd.1])
        (Finset.mem_filter.2 ⟨(mem _).2 (by simp), by simp⟩)
        (Finset.mem_filter.2 ⟨(mem _).2 (by simp), by simp⟩)
    · exfalso; rcases (mem _).1 hz with h | h | h | h | h | h | h | h <;> simp at h
    · exfalso; rcases (mem _).1 hz with h | h | h | h | h | h | h | h <;> simp at h

/-- **Four-element sets with a four-move win are the symmetric ones.** If $S$ is a set of four
natural numbers, then, starting from the position where no number has been claimed, Maker wins
the $S$-game within $4$ moves if and only if $S$, viewed as a set of rationals, is symmetric.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Theorem 6
(`integers-2026-A40-thm-6`). -/
public theorem makerWinsWithin_four_iff_isSymmetric (S : Finset ℕ)
    (hS : S.card = 4) :
    MakerWinsWithin S 4 ∅ ∅ ↔ IsSymmetric (S.image fun s : ℕ => (s : ℚ)) := by
  constructor
  · intro h
    apply isSymmetric_of_makerWinsWithin_card S (by omega)
    simpa only [hS] using h
  · intro h
    have hcard : (S.image fun s : ℕ ↦ (s : ℚ)).card = 4 := by
      rw [card_image_of_injective _ Nat.cast_injective, hS]
    obtain ⟨F⟩ := fork_of_symmetric_four hcard h
    exact winsFour_of_fork S F.nodup F.left₀ F.left₁ F.right₀ F.right₁

end MetaMathlibExt.FastVanDerWaerdenGame
