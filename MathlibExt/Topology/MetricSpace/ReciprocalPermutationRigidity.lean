/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Bi-Lipschitz permutations of the reciprocal sequence

Write the reciprocal points as $1/(n+1)$ and include their limit zero. Their spacings shrink
quadratically, but a two-sided Lipschitz bound forces the permutation of indices to have
bounded displacement. The order of the natural numbers is essential to this rigidity.
-/

public section

open Set Filter Topology

namespace Equiv.Perm

private lemma disp_of_inversions (e : Equiv.Perm ℕ) {B : ℕ}
    (h : ∀ i j : ℕ, i < j → e j < e i → j ≤ i + B) (n : ℕ) : e n ≤ n+B ∧ n ≤ e n+B := by
  constructor
  · have H := Finset.card_le_card_of_injOn (s := Finset.range (e n+1)) (t := Finset.range (n+B+1))
      e.symm (fun x hx ↦ by
        have hxn := Finset.mem_range.mp hx
        apply Finset.mem_range.mpr
        by_cases hx' : x = e n
        · simp [hx']
        · by_cases hh : n < e.symm x
          · have H := h n (e.symm x) hh (by rw [e.apply_symm_apply]; omega); omega
          · omega) e.symm.injective.injOn
    simpa using H
  · have H := Finset.card_le_card_of_injOn (s := Finset.range (n-B)) (t := Finset.range (e n)) e
      (fun x hx ↦ by
        have hxn := Finset.mem_range.mp hx
        apply Finset.mem_range.mpr
        by_contra! he
        have hne : e x ≠ e n := fun heq ↦ (show x ≠ n by omega) (e.injective heq)
        have := h x n (by omega) (by omega); omega) e.injective.injOn
    simp only [Finset.card_range] at H; omega

/-- **Index displacement is bounded exactly when inversion spans are bounded.**
A permutation $e$ of the natural numbers has bounded displacement, meaning both
$e(n)\le n + D$ and $n\le e(n)+D$ hold for a single $D$ and all $n$, if and only if the
index spans $j-i$ of all inversions $i<j$ with $e(j)<e(i)$ are bounded.

Source: proved here. -/
theorem bounded_displacement_iff_bounded_inversions (e : Equiv.Perm ℕ) :
    (∃ D : ℕ, ∀ n, e n ≤ n + D ∧ n ≤ e n + D) ↔
      ∃ B : ℕ, ∀ i j : ℕ, i < j → e j < e i → j ≤ i + B := by
  constructor
  · rintro ⟨D, h⟩; exact ⟨2*D, fun i j _ hij ↦ by have := (h i).1; have := (h j).2; omega⟩
  · rintro ⟨B,h⟩; exact ⟨B, disp_of_inversions e h⟩

private abbrev idx (g : ℕ → ℕ) (A : ℝ) := ∀ i j : ℕ, |(g i : ℝ) - g j| ≤ A * |(i : ℝ) - j|

private theorem displacement_of_idx (e : Equiv.Perm ℕ) {A : ℝ} (hA : 0 ≤ A) (h : idx e A)
    (h' : idx e.symm A) : ∃ D : ℕ, ∀ n, e n ≤ n + D ∧ n ≤ e n + D := by
  apply e.bounded_displacement_iff_bounded_inversions.mpr
  obtain ⟨B,hB⟩ := exists_nat_ge (A*A)
  refine ⟨B, fun i j hij he ↦ ?_⟩
  have hex : ∃ t : ℕ, e i ≤ e (j+t) := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp (e.injective.nat_tendsto_atTop.eventually_ge_atTop (e i))
    exact ⟨m, hm _ (by omega)⟩
  let t := Nat.find hex
  have ht : e i ≤ e (j+t) := Nat.find_spec hex
  have htpos : 0 < t := by
    by_contra! hn
    have hz : t = 0 := by omega
    exact he.not_ge (by simpa only [hz, Nat.add_zero] using ht)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
  have hpre : e (j+k) < e i := lt_of_not_ge (Nat.find_min hex (show k < t by omega))
  let m := j+k+1
  have hem : e i ≤ e m := by simpa [m, hk, Nat.add_assoc] using ht
  have hm : i ≤ m := by dsimp [m]; omega
  have hstep := h m (j+k)
  have hdist : |(m : ℝ) - (j+k : ℕ)| = 1 := by simp [m]
  rw [hdist, mul_one] at hstep
  have hgap : |(e m : ℝ) - e i| ≤ A := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hem))]
    linarith [le_abs_self ((e m : ℝ) - e (j+k)), (show (e (j+k) : ℝ) < e i by exact_mod_cast hpre)]
  have H := h' (e m) (e i)
  have hm' : (i : ℝ) ≤ m := by exact_mod_cast hm
  simp only [e.symm_apply_apply, abs_of_nonneg (sub_nonneg.mpr hm')] at H
  have H' := H.trans ((mul_le_mul_of_nonneg_left hgap hA).trans hB)
  have hmi : (m : ℝ) ≤ i + B := by linarith
  have : m ≤ i+B := by exact_mod_cast hmi
  dsimp [m] at this; omega

private lemma idx_of_disp {g : ℕ → ℕ} {D : ℕ} (h : ∀ n, g n ≤ n + D ∧ n ≤ g n + D) :
    idx g (2*(D : ℝ)+1) := by
  have hb (n : ℕ) : (g n : ℝ) ≤ n + D ∧ (n : ℝ) ≤ g n + D :=
    ⟨by exact_mod_cast (h n).1, by exact_mod_cast (h n).2⟩
  intro i j
  rcases eq_or_ne i j with rfl | hne
  · simp
  have hone : (1 : ℝ) ≤ |(i : ℝ)-j| := by
    rcases lt_or_gt_of_ne hne with hij | hij
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij.le))]
      linarith [show (i : ℝ)+1 ≤ j by exact_mod_cast hij]
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij.le))]
      linarith [show (j : ℝ)+1 ≤ i by exact_mod_cast hij]
  have hD := mul_le_mul_of_nonneg_left hone (show 0 ≤ 2*(D : ℝ) by positivity)
  apply abs_le.mpr
  constructor <;> linarith [(hb i).1, (hb i).2, (hb j).1, (hb j).2,
    le_abs_self ((i : ℝ)-j), neg_le_abs ((i : ℝ)-j)]

/-- **Bi-Lipschitz rigidity of permutations of the discrete half-line.**
A permutation of $\mathbb N$ and its inverse have a common finite Lipschitz bound for the
usual distance $|i-j|$ if and only if the displacement of every index is bounded by a
single constant.

Source: proved here. -/
theorem bilipschitz_indices_iff_bounded_displacement (e : Equiv.Perm ℕ) :
    (∃ A : ℝ, 0 ≤ A ∧ (∀ i j : ℕ, |(e i : ℝ) - e j| ≤ A * |(i : ℝ) - j|) ∧
      ∀ i j : ℕ, |(e.symm i : ℝ) - e.symm j| ≤ A * |(i : ℝ) - j|) ↔
      ∃ D : ℕ, ∀ n, e n ≤ n + D ∧ n ≤ e n + D := by
  constructor
  · rintro ⟨A,hA,h,h'⟩; exact displacement_of_idx e hA h h'
  · rintro ⟨D,h⟩
    have hinv (n : ℕ) : e.symm n ≤ n + D ∧ n ≤ e.symm n + D := by
      simpa only [e.apply_symm_apply, and_comm] using h (e.symm n)
    exact ⟨_, by positivity, idx_of_disp h, idx_of_disp hinv⟩

end Equiv.Perm

namespace Real

/-- **Reciprocal sequence with its limit point.**
Index the real points $1,1/2,1/3,\ldots$ by $n=0,1,2,\ldots$ and give the additional
index the value zero.

Source: proved here. -/
@[expose] noncomputable def reciprocalPoint : Option ℕ → ℝ
  | none => 0
  | some n => 1 / ((n : ℝ) + 1)

end Real

namespace Equiv.Perm

open Real

private abbrev den (i : ℕ) : ℝ := (i : ℝ) + 1
private lemma dpos (i : ℕ) : 0 < den i := by dsimp [den]; positivity

private abbrev recLip (g : ℕ → ℕ) (C : ℝ) := ∀ i j : Option ℕ,
  |reciprocalPoint (i.map g) - reciprocalPoint (j.map g)| ≤
    C * |reciprocalPoint i - reciprocalPoint j|

private lemma gap (i j : ℕ) : |reciprocalPoint (some i) - reciprocalPoint (some j)| =
    |(i : ℝ) - j| / (den i * den j) := by
  have he : reciprocalPoint (some i) - reciprocalPoint (some j) =
      ((j : ℝ) - i) / (den i * den j) := by
    change 1 / den i - 1 / den j = _
    field_simp [(dpos i).ne', (dpos j).ne']; ring
  rw [he, abs_div, abs_of_pos (mul_pos (dpos i) (dpos j)), abs_sub_comm (j : ℝ)]

private lemma radial {g : ℕ → ℕ} {C : ℝ} (h : recLip g C) (i : ℕ) : den i ≤ C * den (g i) := by
  have H := h (some i) none
  change |1 / den (g i) - 0| ≤ C * |1 / den i - 0| at H
  simp only [sub_zero, abs_of_pos (one_div_pos.mpr (dpos _)), mul_one_div] at H
  simpa only [one_mul] using (div_le_div_iff₀ (dpos _) (dpos _)).mp H

private lemma idx_from_gap {g : ℕ → ℕ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (h : recLip g C)
    (hb : ∀ i, den (g i) ≤ M * den i) : idx g (C * M ^ 2) := by
  intro i j
  have hpair := h (some i) (some j)
  simp only [Option.map_some, gap, ← mul_div_assoc] at hpair
  have H := (div_le_div_iff₀ (mul_pos (dpos _) (dpos _)) (mul_pos (dpos _) (dpos _))).mp hpair
  have hp := mul_le_mul (hb i) (hb j) (dpos _).le (mul_nonneg hM (dpos _).le)
  apply (mul_le_mul_iff_left₀ (mul_pos (dpos i) (dpos j))).mp
  calc |(g i : ℝ) - g j| * (den i * den j) ≤ _ := H
    _ ≤ (C * |(i : ℝ) - j|) * ((M * den i) * (M * den j)) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hC (abs_nonneg _))
    _ = _ := by ring

private lemma rec_of_disp {g : ℕ → ℕ} {D : ℕ} (hd : ∀ n, g n ≤ n + D ∧ n ≤ g n + D) :
    recLip g ((2*(D : ℝ)+1) * ((D : ℝ)+1)^2) := by
  let A := 2*(D : ℝ)+1
  let M := (D : ℝ)+1
  have ha : 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hm : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hp (i : ℕ) : den i ≤ M * den (g i) := by
    dsimp [den, M]
    nlinarith [show (i : ℝ) ≤ g i + D by exact_mod_cast (hd i).2,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (Nat.cast_nonneg (α := ℝ) (g i))]
  have hM' : M ≤ A * M^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg M),
      mul_nonneg (sub_nonneg.mpr hm) (le_trans zero_le_one hm)]
  have rad (i : ℕ) : 1 / den (g i) ≤ (A*M^2) * (1 / den i) := by
    rw [mul_one_div, div_le_div_iff₀ (dpos _) (dpos _), one_mul]
    exact (hp i).trans (mul_le_mul_of_nonneg_right hM' (dpos _).le)
  intro i j
  cases i with
  | none =>
    cases j with
    | none => simp [reciprocalPoint]
    | some j =>
      change |0 - 1 / den (g j)| ≤ (A*M^2) * |0 - 1 / den j|
      simpa only [zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr (dpos _))] using rad j
  | some i =>
    cases j with
    | none =>
      change |1 / den (g i) - 0| ≤ (A*M^2) * |1 / den i - 0|
      simpa only [sub_zero, abs_of_pos (one_div_pos.mpr (dpos _))] using rad i
    | some j =>
      simp only [Option.map_some, gap, ← mul_div_assoc]
      apply (div_le_div_iff₀ (mul_pos (dpos _) (dpos _)) (mul_pos (dpos _) (dpos _))).mpr
      have hidx : |(g i : ℝ) - g j| ≤ A * |(i : ℝ) - j| := idx_of_disp hd i j
      have hden := mul_le_mul (hp i) (hp j) (dpos _).le
        (mul_nonneg (by positivity : 0 ≤ M) (dpos _).le)
      calc |(g i : ℝ) - g j| * (den i * den j) ≤
          (A * |(i : ℝ) - j|) * ((M * den (g i)) * (M * den (g j))) :=
            mul_le_mul hidx hden (mul_pos (dpos _) (dpos _)).le (by positivity)
        _ = _ := by dsimp [A,M]; ring

/-- **Bi-Lipschitz permutations of the compact reciprocal sequence.**
Let $e$ permute the natural numbers, and send $1/(n+1)$ to $1/(e(n)+1)$ while fixing zero.
This map and its inverse are Lipschitz for the usual real distance exactly when the index
displacements $|e(n)-n|$ are bounded.

Source: proved here. -/
theorem bilipschitz_reciprocal_iff_bounded_displacement (e : Equiv.Perm ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ i j : Option ℕ,
      |reciprocalPoint (i.map e) - reciprocalPoint (j.map e)| ≤
        C * |reciprocalPoint i - reciprocalPoint j| ∧
      |reciprocalPoint (i.map e.symm) - reciprocalPoint (j.map e.symm)| ≤
        C * |reciprocalPoint i - reciprocalPoint j|) ↔
      ∃ D : ℕ, ∀ n, e n ≤ n + D ∧ n ≤ e n + D := by
  constructor
  · rintro ⟨C,hC,h⟩
    have h₁ : recLip e C := fun i j ↦ (h i j).1
    have h₂ : recLip e.symm C := fun i j ↦ (h i j).2
    apply displacement_of_idx e (A := C * C^2) (by positivity)
    · exact idx_from_gap hC hC h₁ (fun i ↦ by simpa using radial h₂ (e i))
    · exact idx_from_gap hC hC h₂ (fun i ↦ by simpa using radial h₁ (e.symm i))
  · rintro ⟨D,h⟩
    have hi (n : ℕ) : e.symm n ≤ n + D ∧ n ≤ e.symm n + D := by
      simpa only [e.apply_symm_apply, and_comm] using h (e.symm n)
    exact ⟨_, by positivity, fun i j ↦ ⟨rec_of_disp h i j, rec_of_disp hi i j⟩⟩

end Equiv.Perm
