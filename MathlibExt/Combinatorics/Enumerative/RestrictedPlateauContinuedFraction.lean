/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SmoothPlateauAreaDist
-- Restrict the existing last-return decomposition, including its inverse and area calculation.
import all MathlibExt.Combinatorics.Enumerative.SmoothPlateauAreaDist
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination

/-! # Restricted smooth words between two top letters

In the last-return decomposition, any join at a top letter of height at least two preserves
avoidance of adjacent ones. The only change to the continued fraction is therefore at height
one. See [Mansour and Shattuck, Lemma 10, p. 25](https://math.colgate.edu/~integers/z5/z5.pdf#page=25).
-/

namespace MetaMathlibExt

open Finset Polynomial

/-- **Area polynomial of restricted smooth words between two top letters.** For natural numbers
$m$ and $j$, let $\mathcal{T}^*_{m,j}$ be the set of words $w = w_1 \cdots w_m$ over
$\{1, \dots, j\}$ with $w_1 = w_m = j$, $w_{k+1} \le w_k + 1$ and $w_k \le w_{k+1} + 1$ for
$1 \le k < m$, and no two adjacent letters both equal to $1$ (so $\mathcal{T}^*_{0,j}$ is empty).
Then $t^*(m, j; q)$ is the polynomial $\sum_{w \in \mathcal{T}^*_{m,j}} q^{w_1 + \cdots + w_m}$ in
$\mathbb{Z}[q]$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 4, definition of $t^*(m, j; q)$. See
[§3, p. 18](https://math.colgate.edu/~integers/z5/z5.pdf#page=18) for the unrestricted word
class and its area statistic, and [§4, p. 25](https://math.colgate.edu/~integers/z5/z5.pdf#page=25)
for the restriction excluding adjacent ones. -/
@[expose] public noncomputable def restrictedSmoothPlateauAreaDist (m j : ℕ) : ℤ[X] :=
  areaDist (wordsEndingIn ((Fintype.piFinset fun _ : Fin m => Finset.Icc 1 j).filter fun w =>
    (∀ i : Fin m, i.val = 0 → w i = j) ∧
      ∀ i k : Fin m, k.val = i.val + 1 →
        w k ≤ w i + 1 ∧ w i ≤ w k + 1 ∧ ¬(w i = 1 ∧ w k = 1)) j)

namespace RestrictedPlateau

open SmoothPlateauAreaDist

private def Safe {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i k : Fin n, k.val = i.val + 1 → ¬(w i = 1 ∧ w k = 1)

private instance {n : ℕ} (w : Fin n → ℕ) : Decidable (Safe w) := by unfold Safe; infer_instance

private def words (m j : ℕ) := (plateauWords m j).filter Safe

private lemma area_sum (m j : ℕ) : restrictedSmoothPlateauAreaDist m j =
    ∑ w ∈ words m j, (X : ℤ[X]) ^ wordArea w := by
  unfold restrictedSmoothPlateauAreaDist areaDist
  congr 1; ext w
  simp only [words, plateauWords, wordsEndingIn, mem_filter, Fintype.mem_piFinset, mem_Icc, Safe]
  grind

private lemma safe_snoc {n j : ℕ} (hj : 2 ≤ j) (w : Fin n → ℕ) :
    Safe (Fin.snoc w j) ↔ Safe w := by
  constructor
  · intro h i k hk; simpa using h i.castSucc k.castSucc hk
  · intro h i k
    refine Fin.lastCases ?_ (fun a ↦ ?_) k <;> intro hk bad
    · have he := bad.2; rw [Fin.snoc_last] at he; omega
    · have ha := a.isLt
      have hi : i.val < n := by change a.val = i.val + 1 at hk; omega
      let b : Fin n := ⟨i.val, hi⟩
      have e : i = b.castSucc := Fin.ext rfl
      rw [e] at bad
      exact h b a hk (by simpa using bad)

private lemma safe_concat {p l n j : ℕ} (h : p + l = n) {u : Fin p → ℕ} {v : Fin l → ℕ}
    (hu : u ∈ plateauWords p j) (hj : 2 ≤ j) :
    Safe (concat h u v) ↔ Safe u ∧ Safe v := by
  subst n
  change Safe (Fin.append u v) ↔ _
  constructor
  · intro hs
    exact ⟨fun i k hk ↦ by simpa using hs (Fin.castAdd l i) (Fin.castAdd l k) hk,
      fun i k hk ↦ by
        simpa using hs (Fin.natAdd p i) (Fin.natAdd p k) (by simp [hk, Nat.add_assoc])⟩
  · rintro ⟨hs, ht⟩; intro i k
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
      refine Fin.addCases (fun c ↦ ?_) (fun d ↦ ?_) k <;> intro hk
    · simpa using hs a c hk
    · have hac := a.isLt
      have he : a.val + 1 = p := by change p + d.val = a.val + 1 at hk; omega
      simp only [Fin.append_left, Fin.append_right, plateau_last hu a he]; omega
    · change c.val = p + b.val + 1 at hk; have hc := c.isLt; omega
    · have he : d.val = b.val + 1 := by change p + d.val = p + b.val + 1 at hk; omega
      simpa using ht b d he

private lemma immediate {n j : ℕ} (hj : 2 ≤ j) :
    ∑ w ∈ (words (n + 2) j).filter (fun w ↦ trail w j = 0), (X : ℤ[X]) ^ wordArea w =
      X ^ j * restrictedSmoothPlateauAreaDist (n + 1) j := by
  rw [area_sum, mul_sum, eq_comm]
  refine sum_bij (fun w _ ↦ Fin.snoc w j) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw, safe⟩ := mem_filter.mp hw
    obtain ⟨hv, hf, _⟩ := mem_plateauWords.mp hw
    have hs := hv.snoc (a := j) ⟨by omega, le_rfl⟩ (fun i hi ↦ by
      rw [plateau_last hw i hi]; exact ⟨Nat.le_succ _, Nat.le_succ _⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_plateauWords.mpr ⟨hs, ?_,
      ⟨Fin.last (n + 1), rfl, Fin.snoc_last _ _⟩⟩, (safe_snoc hj _).mpr safe⟩, ?_⟩
    · intro i hi; rw [Fin.val_eq_zero_iff.mp hi, Fin.snoc_apply_zero]; exact hf 0 rfl
    · simpa using trail_eq (Fin.last n).castSucc (by simp)
        (by simpa using plateau_last hw (Fin.last n) rfl) (fun k hk hkn ↦ by simp at hk; omega)
  · intro u _ v _ h; exact Fin.snoc_left_injective _ h
  · intro w hw
    obtain ⟨hs, ht⟩ := mem_filter.mp hw
    obtain ⟨hw, safe⟩ := mem_filter.mp hs
    obtain ⟨hv, hf, _⟩ := mem_plateauWords.mp hw
    have hp := (trail_spec (hf 0 rfl)).1
    have idx : (⟨n - trail w j, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc :=
      Fin.ext (by simp [ht])
    rw [idx] at hp
    have back := snoc_eq_of_last (plateau_last hw (Fin.last (n + 1)) rfl)
    refine ⟨Fin.init w, mem_filter.mpr ⟨mem_plateauWords.mpr ⟨?_, fun i hi ↦ hf i.castSucc hi,
      ⟨Fin.last n, rfl, hp⟩⟩, (safe_snoc hj _).mp (by rw [back]; exact safe)⟩, back⟩
    exact ⟨fun i ↦ hv.bounds i.castSucc, fun i k h ↦ hv.step i.castSucc k.castSucc h⟩
  · intro w _; rw [wordArea_snoc, pow_add, mul_comm]

-- A nonempty last excursion stays below j. The ordinary cut and glue maps restrict
-- to the two safe words because the prefix ends in j and the closing letter is also j.
private lemma excursion {n l j : ℕ} (hj : 2 ≤ j) (hl : 1 ≤ l) (hln : l ≤ n) :
    ∑ w ∈ (words (n + 2) j).filter (fun w ↦ trail w j = l), (X : ℤ[X]) ^ wordArea w =
      X ^ j * (restrictedSmoothPlateauAreaDist l (j - 1) *
        restrictedSmoothPlateauAreaDist (n + 1 - l) j) := by
  let p := n + 1 - l
  have hp : 0 < p := by dsimp [p]; omega
  have h : p + l = n + 1 := by dsimp [p]; omega
  calc
    _ = ∑ uv ∈ words p j ×ˢ words l (j - 1),
        (X : ℤ[X]) ^ j * (X ^ wordArea uv.1 * X ^ wordArea uv.2) := by
      symm; refine Finset.sum_bij (fun uv _ ↦ Fin.snoc (concat h uv.1 uv.2) j) ?_ ?_ ?_ ?_
      · rintro ⟨u, v⟩ huv
        obtain ⟨hu, su⟩ := mem_filter.mp (mem_product.mp huv).1
        obtain ⟨hv, sv⟩ := mem_filter.mp (mem_product.mp huv).2
        obtain ⟨hg, ht⟩ := mem_filter.mp (glue_mem hj hp hl h hu hv)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg, (safe_snoc hj _).mpr
          ((safe_concat h hu hj).mpr ⟨su, sv⟩)⟩, ht⟩
      · intro uv _ xy _ heq; apply Prod.ext
        · funext i; simpa only [closed_left h] using congrFun heq ⟨i.val, by have := i.isLt; omega⟩
        · funext i
          simpa only [closed_right h] using congrFun heq ⟨p + i.val, by have := i.isLt; omega⟩
      · intro w hw
        obtain ⟨hs, ht⟩ := mem_filter.mp hw
        obtain ⟨hw, safe⟩ := mem_filter.mp hs
        obtain ⟨u, hu, v, hv, heq⟩ := cut_fiber hj hl hln hw ht
        have valid := (safe_concat h hu hj).mp ((safe_snoc hj _).mp (heq ▸ safe))
        exact ⟨(u, v), mem_product.mpr ⟨mem_filter.mpr ⟨hu, valid.1⟩, mem_filter.mpr ⟨hv, valid.2⟩⟩,
          heq⟩
      · intro uv _; rw [wordArea_snoc, wordArea_concat, pow_add, pow_add]; exact mul_comm _ _
    _ = _ := by
      rw [area_sum l, area_sum (n + 1 - l), ← mul_sum, Finset.sum_product]
      simp_rw [← mul_sum]; rw [← sum_mul]; exact congrArg (X ^ j * ·) (mul_comm _ _)

private lemma recurrence' (n j : ℕ) (hj : 2 ≤ j) :
    restrictedSmoothPlateauAreaDist (n + 2) j = X ^ j * restrictedSmoothPlateauAreaDist (n + 1) j +
      X ^ j * ∑ l ∈ Icc 1 n, restrictedSmoothPlateauAreaDist l (j - 1) *
        restrictedSmoothPlateauAreaDist (n + 1 - l) j := by
  have hmaps (w : Fin (n + 2) → ℕ) : trail w j ∈ range (n + 1) := mem_range.mpr (by
    have := trail_le w j; omega)
  have hrange : range (n + 1) = insert 0 (Icc 1 n) :=
    (Nat.range_succ_eq_Icc_zero n).trans (insert_Icc_succ_left_eq_Icc (Nat.zero_le n)).symm
  rw [area_sum, ← sum_fiberwise_of_maps_to (fun w _ ↦ hmaps w), hrange,
    sum_insert (by simp), immediate hj, mul_sum]
  congr 1; exact sum_congr rfl fun l hl ↦ excursion hj (mem_Icc.mp hl).1 (mem_Icc.mp hl).2

private lemma empty_word (j : ℕ) : restrictedSmoothPlateauAreaDist 0 j = 0 := by
  rw [area_sum, sum_eq_zero]; intro w hw
  obtain ⟨i, _⟩ := (mem_plateauWords.mp (mem_filter.mp hw).1).2.2
  exact i.elim0

private lemma singleton_word (j : ℕ) (hj : 1 ≤ j) :
    restrictedSmoothPlateauAreaDist 1 j = X ^ j := by
  rw [area_sum, ← length_one j hj, dist_eq_sum]
  congr 1; apply filter_true_of_mem; intro w _ i k hk; have := k.isLt; omega

private lemma no_long_ones (n : ℕ) : restrictedSmoothPlateauAreaDist (n + 2) 1 = 0 := by
  rw [area_sum, sum_eq_zero]; intro w hw
  obtain ⟨hp, hs⟩ := mem_filter.mp hw
  have ones (i) := (mem_plateauWords.mp hp).1.bounds i
  exact False.elim (hs 0 1 (by simp) ⟨le_antisymm (ones 0).2 (ones 0).1,
    le_antisymm (ones 1).2 (ones 1).1⟩)

private noncomputable abbrev ser (j : ℕ) :=
  PowerSeries.mk fun n ↦ restrictedSmoothPlateauAreaDist n j

private lemma series_base : ser 1 = PowerSeries.C X * PowerSeries.X := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_mk]
  rcases n with _ | (_ | n) <;> simp [empty_word, singleton_word, no_long_ones]

private lemma series_step (h : ℕ) : ser (h + 2) = PowerSeries.C (X ^ (h + 2)) * PowerSeries.X *
    (1 + ser (h + 2) + ser (h + 1) * ser (h + 2)) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [ser, empty_word, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add, map_add,
      PowerSeries.coeff_one]
    cases n with
    | zero => simp [ser, empty_word, singleton_word, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ n =>
      rw [coeff_product_of_zero restrictedSmoothPlateauAreaDist empty_word]
      simp only [ser, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false, zero_add, mul_add]
      exact recurrence' n (h + 2) (by omega)

end RestrictedPlateau

open RestrictedPlateau in
/-- **Continued fraction for the area series of restricted smooth words.** For $j \ge 1$, let
$t^*(m, j; q) = \sum_w q^{w_1 + \cdots + w_m}$, the sum over the words $w = w_1 \cdots w_m$ over
$\{1, \dots, j\}$ with $w_1 = w_m = j$ (there are none for $m = 0$), consecutive letters
differing by at most $1$ and no two adjacent letters equal to $1$, and let
$T^*_j(x; q) = \sum_{m \ge 0} t^*(m, j; q)\, x^m$. Define power series $K_k$ in $x$ over
$\mathbb{Z}[q]$ by $K_1 = 1$ and $K_k = 1 - q^k x - q^{2k-1} x^2 / K_{k-1}$ for $k \ge 2$ (each
$K_k$ has constant term $1$, so the divisions are defined). Then
$$T^*_j(x; q) = \frac{q^j x}{K_j}.$$
For example, $T^*_1 = qx$ and $T^*_2 = q^2 x / (1 - q^2 x - q^3 x^2)$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 10. See [§4, p. 25](https://math.colgate.edu/~integers/z5/z5.pdf#page=25)
for the continued fraction and its height-one case. -/
public theorem restrictedSmoothPlateauAreaDist_genFun (j : ℕ) (hj : 1 ≤ j) :
    PowerSeries.mk (fun m => restrictedSmoothPlateauAreaDist m j) =
      PowerSeries.C (X ^ j) * PowerSeries.X *
        PowerSeries.invOfUnit (capacityContinuedFractionDen 1 j) 1 := by
  exact continuedFraction_of_step ser 1 (by simp) (by simpa using series_base) series_step j hj

end MetaMathlibExt
