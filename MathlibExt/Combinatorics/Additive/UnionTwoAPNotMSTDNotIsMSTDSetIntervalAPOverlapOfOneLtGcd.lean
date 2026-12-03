/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions
import MathlibExt.Combinatorics.Additive.RealProgressionFinsetFacts
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPNatOfTwoMulSubOneLe

/-!
# An interval and an overlapping progression whose denominators share a factor are not MSTD

For natural numbers `n ≥ 3` and `m ≥ 2`, let `x = s₁ + p₁/q₁` and `d = s₂ + p₂/q₂`, reading
fractions with denominator zero as zero. Suppose `p₁, p₂ > 0`, `gcd(p₁, q₁) = gcd(p₂, q₂) = 1`,
`gcd(q₁, q₂) > 1`, and `x < n - 1 < d`. Then `A = I_n ∪ J(x, m, d)` has at least as
many differences as sums.

Write `I = I_n` and `J = J(x, m, d)`. Since `A + A = (A + I) ∪ (J + J)` and translating by
`-(n - 1)` takes `A + I` to `A - I`, it suffices to find at least `|J + J|` differences
outside `A - I`. In every case the proof uses `-i*d` for `1 ≤ i ≤ m`. If `x ∉ {0, 1}`, it
also uses `-(x + i*d)` for `1 ≤ i ≤ m` and `1 - (x + i*d)` for `2 ≤ i ≤ m`.

The starts `x = 0` and `x = 1` are possible only when `q₁ = 0`. Then `q₂ ≥ 2` and `d` is
not an integer. For `x = 1` the proof uses shifts `0` and `2` instead of `0` and `1`. For
`x = 0` it uses shifts `1` and `2`, both with `2 ≤ i ≤ m`, and the extra difference `1 - d`.

## References

* Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions with
  Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 21.
  https://math.colgate.edu/~integers/aa58/aa58.pdf
-/

namespace MetaMathlibExt

open scoped Pointwise

private theorem not_isMSTDSet_of_extra_differences (n : ℕ) (J E : Finset ℝ)
    (hE : E ⊆ (realIntervalSet n ∪ J) - (realIntervalSet n ∪ J))
    (hdisj : Disjoint ((realIntervalSet n ∪ J) - realIntervalSet n) E)
    (hcard : (J + J).card ≤ E.card) : ¬ IsMSTDSet (realIntervalSet n ∪ J) := by
  let I := realIntervalSet n
  let A := I ∪ J
  have hI : I ⊆ A := Finset.subset_union_left
  have hJ : J ⊆ A := Finset.subset_union_right
  have hsum : A + A = (A + I) ∪ (J + J) := by
    have hJI : I + J ⊆ A + I := by
      rw [add_comm I J]
      exact Finset.add_subset_add hJ (by simp)
    have hAJ : A + J = (I + J) ∪ (J + J) := Finset.union_add
    change A + (I ∪ J) = _
    rw [Finset.add_union, hAJ, ← Finset.union_assoc, Finset.union_eq_left.mpr hJI]
  have hupper := Finset.card_union_le (A + I) (J + J)
  have hAI : (A + I).card = (A - I).card := card_add_realIntervalSet_eq_card_sub A n
  rw [hAI] at hupper
  have hsub : (A - I) ∪ E ⊆ A - A := Finset.union_subset
    (Finset.sub_subset_sub (fun _ h => h) hI) hE
  have hlower := Finset.card_le_card hsub
  have hdisj' : Disjoint (A - I) E := hdisj
  rw [Finset.card_union_of_disjoint hdisj'] at hlower
  change ¬ (A - A).card < (A + A).card
  rw [hsum]
  omega

private noncomputable def shiftedDiffs (c x d : ℝ) (lo m : ℕ) : Finset ℝ :=
  (Finset.Icc lo m).image fun i : ℕ => c - (x + i * d)

private noncomputable def stepDiffs (d : ℝ) (m : ℕ) : Finset ℝ :=
  (Finset.Icc 1 m).image fun i : ℕ => -(i * d)

private theorem card_shiftedDiffs (c x d : ℝ) (lo m : ℕ) (hd : d ≠ 0) :
    (shiftedDiffs c x d lo m).card = m + 1 - lo := by
  have hinj : Function.Injective (fun i : ℕ => c - (x + (i : ℝ) * d)) := by
    intro i j h
    have h2 : (i : ℝ) * d = (j : ℝ) * d := by linarith [h]
    exact_mod_cast mul_right_cancel₀ hd h2
  unfold shiftedDiffs
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]

private theorem card_stepDiffs (d : ℝ) (m : ℕ) (hd : d ≠ 0) :
    (stepDiffs d m).card = m := by
  have hinj : Function.Injective (fun i : ℕ => -((i : ℝ) * d)) := by
    intro i j h
    have h2 : (i : ℝ) * d = (j : ℝ) * d := by linarith [h]
    exact_mod_cast mul_right_cancel₀ hd h2
  unfold stepDiffs
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel]

private theorem mem_sub_of_mem_shiftedDiffs (n m : ℕ) (x d c : ℝ) (lo : ℕ)
    (hc : c ∈ realIntervalSet n) (y : ℝ) (hy : y ∈ shiftedDiffs c x d lo m) :
    y ∈ (realIntervalSet n ∪ realAPSet x m d) - (realIntervalSet n ∪ realAPSet x m d) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  have him : i ≤ m := (Finset.mem_Icc.mp hi).2
  exact Finset.mem_sub.mpr ⟨c, Finset.mem_union_left _ hc,
    x + i * d, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨i, him, rfl⟩), rfl⟩

private theorem mem_sub_of_mem_stepDiffs (n m : ℕ) (x d : ℝ) (y : ℝ)
    (hy : y ∈ stepDiffs d m) :
    y ∈ (realIntervalSet n ∪ realAPSet x m d) - (realIntervalSet n ∪ realAPSet x m d) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  have him : i ≤ m := (Finset.mem_Icc.mp hi).2
  exact Finset.mem_sub.mpr ⟨x,
    Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨0, Nat.zero_le m, by simp⟩),
    x + i * d, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨i, him, rfl⟩), by ring⟩

private theorem lt_of_mem_shiftedDiffs (n m : ℕ) (x d c : ℝ) (lo : ℕ) (hx0 : 0 ≤ x)
    (hd0 : 0 < d) (hbound : c + (n : ℝ) - 1 < (lo : ℝ) * d) (y : ℝ)
    (hy : y ∈ shiftedDiffs c x d lo m) : y < 1 - (n : ℝ) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  have hlo : (lo : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  have hid : (lo : ℝ) * d ≤ (i : ℝ) * d := mul_le_mul_of_nonneg_right hlo hd0.le
  have hxd : (lo : ℝ) * d ≤ x + (i : ℝ) * d := by linarith [hx0]
  linarith [hbound, hxd]

private theorem lt_of_mem_stepDiffs (n m : ℕ) (d : ℝ) (hdn : (n : ℝ) - 1 < d)
    (hd0 : 0 < d) (y : ℝ) (hy : y ∈ stepDiffs d m) : y < 1 - (n : ℝ) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  have hid : d ≤ (i : ℝ) * d := le_mul_of_one_le_left hd0.le hi1
  linarith [hdn, hid]

private theorem le_of_mem_sub_left (n m : ℕ) (x d : ℝ) (hx0 : 0 ≤ x) (hd0 : 0 < d)
    (y : ℝ) (hy : y ∈ (realIntervalSet n ∪ realAPSet x m d) - realIntervalSet n) :
    1 - (n : ℝ) ≤ y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
  obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp hb
  have hi_le : (i : ℝ) ≤ (n : ℝ) - 1 := by
    have hin : i + 1 ≤ n := by omega
    have hcast : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hin
    linarith
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp ha
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    linarith [hi_le, hj0]
  · obtain ⟨k, _, rfl⟩ := mem_realAPSet_iff.mp ha
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd0.le
    linarith [hi_le, hx0, hk0]

private theorem disjoint_sub_shifted (n m : ℕ) (x d c : ℝ) (lo : ℕ) (hx0 : 0 ≤ x)
    (hd0 : 0 < d) (hbound : c + (n : ℝ) - 1 < (lo : ℝ) * d) :
    Disjoint ((realIntervalSet n ∪ realAPSet x m d) - realIntervalSet n)
      (shiftedDiffs c x d lo m) := by
  rw [Finset.disjoint_left]
  intro y hyU hyS
  have h1 := lt_of_mem_shiftedDiffs n m x d c lo hx0 hd0 hbound y hyS
  have h2 := le_of_mem_sub_left n m x d hx0 hd0 y hyU
  linarith [h1, h2]

private theorem disjoint_sub_step (n m : ℕ) (x d : ℝ) (hx0 : 0 ≤ x) (hd0 : 0 < d)
    (hdn : (n : ℝ) - 1 < d) :
    Disjoint ((realIntervalSet n ∪ realAPSet x m d) - realIntervalSet n)
      (stepDiffs d m) := by
  rw [Finset.disjoint_left]
  intro y hyU hyS
  have h1 := lt_of_mem_stepDiffs n m d hdn hd0 y hyS
  have h2 := le_of_mem_sub_left n m x d hx0 hd0 y hyU
  linarith [h1, h2]

private theorem disjoint_shifted_shifted (c c' x d : ℝ) (lo lo' m : ℕ)
    (hne : ∀ i j : ℕ, (c - c') ≠ ((i : ℝ) - j) * d) :
    Disjoint (shiftedDiffs c x d lo m) (shiftedDiffs c' x d lo' m) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j, _, h⟩ := Finset.mem_image.mp hy'
  have heq : (c - c') = ((i : ℝ) - j) * d := by rw [sub_mul]; linarith [h]
  exact hne i j heq

private theorem disjoint_step_shifted (c x d : ℝ) (lo m : ℕ)
    (hne : ∀ i j : ℕ, (x - c) ≠ ((i : ℝ) - j) * d) :
    Disjoint (shiftedDiffs c x d lo m) (stepDiffs d m) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j, _, h⟩ := Finset.mem_image.mp hy'
  have heq : (x - c) = ((j : ℝ) - i) * d := by rw [sub_mul]; linarith [h]
  exact hne j i heq

private theorem ne_sub_mul_of_ne (x d c : ℝ) (n : ℕ) (hx0 : 0 ≤ x)
    (hxx : x < (n : ℝ) - 1) (hdn : (n : ℝ) - 1 < d) (hnR : (3 : ℝ) ≤ n)
    (hx_ne : x ≠ c) (hc0 : (0 : ℝ) ≤ c) (hc2 : c ≤ 2) (i j : ℕ) :
    (x - c) ≠ ((i : ℝ) - j) * d := by
  intro hcon
  have hd2 : (2 : ℝ) < d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  rcases lt_trichotomy i j with hij | hij | hij
  · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hle : (i : ℝ) - (j : ℝ) ≤ -1 := by linarith
    have hmul : ((i : ℝ) - (j : ℝ)) * d ≤ (-1) * d :=
      mul_le_mul_of_nonneg_right hle hd0.le
    linarith [hcon, hmul, hd2, hx0, hc2]
  · have hij' : (i : ℝ) = (j : ℝ) := by exact_mod_cast hij
    rw [hij', sub_self, zero_mul] at hcon
    exact hx_ne (by linarith)
  · have hij' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hij
    have hge1 : (1 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by linarith
    have hge : d ≤ ((i : ℝ) - (j : ℝ)) * d := by
      have hmul := mul_le_mul_of_nonneg_right hge1 hd0.le
      simpa using hmul
    linarith [hcon, hge, hdn, hxx, hc0]

private theorem ne_int_of_rat_form (s p q : ℕ) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (k : ℤ) : (s : ℝ) + (p : ℝ) / q ≠ k := by
  intro h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hfrac : (p : ℝ) / q = (k : ℝ) - s := by linarith [h]
  have hp_eq : (p : ℝ) = ((k : ℝ) - s) * q := by
    rw [← hfrac, div_mul_cancel₀ _ hq0]
  have hint : (p : ℤ) = (k - s) * q := by exact_mod_cast hp_eq
  have hdivZ : (q : ℤ) ∣ (p : ℤ) := ⟨k - s, by rw [hint]; ring⟩
  have hdiv : q ∣ p := Int.natCast_dvd_natCast.mp hdivZ
  have h1 : Nat.gcd p q = 1 := hc
  have hdiv2 : q ∣ Nat.gcd p q := Nat.dvd_gcd hdiv dvd_rfl
  rw [h1] at hdiv2
  have hq1 : q = 1 := Nat.dvd_one.mp hdiv2
  omega

private theorem not_isMSTD_of_ne_zero_one (n m : ℕ) (x d : ℝ) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hx0 : 0 ≤ x) (hx_ne0 : x ≠ 0) (hx_ne1 : x ≠ 1) (hxx : x < (n : ℝ) - 1)
    (hdn : (n : ℝ) - 1 < d) : ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : 0 < d := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd0
  have hd2 : (2 : ℝ) < d := by linarith
  have hb0 : (0 : ℝ) + n - 1 < ((1 : ℕ) : ℝ) * d := by
    have h1eq : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1eq, one_mul]
    linarith [hdn]
  have hb1 : (1 : ℝ) + n - 1 < ((2 : ℕ) : ℝ) * d := by
    have h2eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2eq]
    linarith [hdn, hnR]
  have hne01 : ∀ i j : ℕ, ((0 : ℝ) - 1) ≠ ((i : ℝ) - j) * d := by
    intro i j hcon
    rcases lt_or_ge i j with hij | hij
    · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      have hle : (i : ℝ) - (j : ℝ) ≤ -1 := by linarith
      have hmul : ((i : ℝ) - (j : ℝ)) * d ≤ (-1) * d :=
        mul_le_mul_of_nonneg_right hle hd0.le
      linarith [hcon, hmul, hd2]
    · have hij' : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hij
      have hnn : (0 : ℝ) ≤ ((i : ℝ) - (j : ℝ)) * d :=
        mul_nonneg (by linarith) hd0.le
      linarith [hcon, hnn]
  have hD01 : Disjoint (shiftedDiffs 0 x d 1 m) (shiftedDiffs 1 x d 2 m) :=
    disjoint_shifted_shifted 0 1 x d 1 2 m hne01
  have hD0Q : Disjoint (shiftedDiffs 0 x d 1 m) (stepDiffs d m) :=
    disjoint_step_shifted 0 x d 1 m
      (ne_sub_mul_of_ne x d 0 n hx0 hxx hdn hnR hx_ne0 le_rfl (by norm_num))
  have hD1Q : Disjoint (shiftedDiffs 1 x d 2 m) (stepDiffs d m) :=
    disjoint_step_shifted 1 x d 2 m
      (ne_sub_mul_of_ne x d 1 n hx0 hxx hdn hnR hx_ne1 (by norm_num) (by norm_num))
  have hDQ : Disjoint (shiftedDiffs 0 x d 1 m ∪ shiftedDiffs 1 x d 2 m)
      (stepDiffs d m) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hD0Q, hD1Q⟩
  have hE : shiftedDiffs 0 x d 1 m ∪ shiftedDiffs 1 x d 2 m ∪ stepDiffs d m ⊆
      (realIntervalSet n ∪ realAPSet x m d) - (realIntervalSet n ∪ realAPSet x m d) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact mem_sub_of_mem_shiftedDiffs n m x d 0 1
          (mem_realIntervalSet.mpr ⟨0, by omega, by simp⟩) y hy
      · exact mem_sub_of_mem_shiftedDiffs n m x d 1 2
          (mem_realIntervalSet.mpr ⟨1, by omega, by simp⟩) y hy
    · exact mem_sub_of_mem_stepDiffs n m x d y hy
  have hdisj : Disjoint ((realIntervalSet n ∪ realAPSet x m d) - realIntervalSet n)
      (shiftedDiffs 0 x d 1 m ∪ shiftedDiffs 1 x d 2 m ∪ stepDiffs d m) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨disjoint_sub_shifted n m x d 0 1 hx0 hd0 hb0,
      disjoint_sub_shifted n m x d 1 2 hx0 hd0 hb1⟩,
      disjoint_sub_step n m x d hx0 hd0 hdn⟩
  have hcard : (realAPSet x m d + realAPSet x m d).card ≤
      (shiftedDiffs 0 x d 1 m ∪ shiftedDiffs 1 x d 2 m ∪ stepDiffs d m).card := by
    rw [card_realAPSet_add_self x m d hd_ne, Finset.card_union_of_disjoint hDQ,
      Finset.card_union_of_disjoint hD01, card_shiftedDiffs 0 x d 1 m hd_ne,
      card_shiftedDiffs 1 x d 2 m hd_ne, card_stepDiffs d m hd_ne]
    omega
  exact not_isMSTDSet_of_extra_differences n (realAPSet x m d)
    (shiftedDiffs 0 x d 1 m ∪ shiftedDiffs 1 x d 2 m ∪ stepDiffs d m) hE hdisj hcard

private theorem not_isMSTD_of_start_one (n m : ℕ) (d : ℝ) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hdn : (n : ℝ) - 1 < d) : ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet 1 m d) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : 0 < d := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd0
  have hd2 : (2 : ℝ) < d := by linarith
  have hx0 : (0 : ℝ) ≤ 1 := by norm_num
  have hxx : (1 : ℝ) < (n : ℝ) - 1 := by linarith
  have hb0 : (0 : ℝ) + n - 1 < ((1 : ℕ) : ℝ) * d := by
    have h1eq : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1eq, one_mul]
    linarith [hdn]
  have hb2 : (2 : ℝ) + n - 1 < ((2 : ℕ) : ℝ) * d := by
    have h2eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2eq]
    linarith [hdn, hnR]
  have hne02 : ∀ i j : ℕ, ((0 : ℝ) - 2) ≠ ((i : ℝ) - j) * d := by
    intro i j hcon
    rcases lt_or_ge i j with hij | hij
    · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      have hle : (i : ℝ) - (j : ℝ) ≤ -1 := by linarith
      have hmul : ((i : ℝ) - (j : ℝ)) * d ≤ (-1) * d :=
        mul_le_mul_of_nonneg_right hle hd0.le
      linarith [hcon, hmul, hd2]
    · have hij' : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hij
      have hnn : (0 : ℝ) ≤ ((i : ℝ) - (j : ℝ)) * d :=
        mul_nonneg (by linarith) hd0.le
      linarith [hcon, hnn]
  have hD02 : Disjoint (shiftedDiffs 0 1 d 1 m) (shiftedDiffs 2 1 d 2 m) :=
    disjoint_shifted_shifted 0 2 1 d 1 2 m hne02
  have hD0Q : Disjoint (shiftedDiffs 0 1 d 1 m) (stepDiffs d m) :=
    disjoint_step_shifted 0 1 d 1 m
      (ne_sub_mul_of_ne 1 d 0 n hx0 hxx hdn hnR (by norm_num) le_rfl (by norm_num))
  have hD2Q : Disjoint (shiftedDiffs 2 1 d 2 m) (stepDiffs d m) :=
    disjoint_step_shifted 2 1 d 2 m
      (ne_sub_mul_of_ne 1 d 2 n hx0 hxx hdn hnR (by norm_num) (by norm_num) le_rfl)
  have hDQ : Disjoint (shiftedDiffs 0 1 d 1 m ∪ shiftedDiffs 2 1 d 2 m)
      (stepDiffs d m) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hD0Q, hD2Q⟩
  have hE : shiftedDiffs 0 1 d 1 m ∪ shiftedDiffs 2 1 d 2 m ∪ stepDiffs d m ⊆
      (realIntervalSet n ∪ realAPSet 1 m d) - (realIntervalSet n ∪ realAPSet 1 m d) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact mem_sub_of_mem_shiftedDiffs n m 1 d 0 1
          (mem_realIntervalSet.mpr ⟨0, by omega, by simp⟩) y hy
      · exact mem_sub_of_mem_shiftedDiffs n m 1 d 2 2
          (mem_realIntervalSet.mpr ⟨2, by omega, by simp⟩) y hy
    · exact mem_sub_of_mem_stepDiffs n m 1 d y hy
  have hdisj : Disjoint ((realIntervalSet n ∪ realAPSet 1 m d) - realIntervalSet n)
      (shiftedDiffs 0 1 d 1 m ∪ shiftedDiffs 2 1 d 2 m ∪ stepDiffs d m) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨disjoint_sub_shifted n m 1 d 0 1 hx0 hd0 hb0,
      disjoint_sub_shifted n m 1 d 2 2 hx0 hd0 hb2⟩,
      disjoint_sub_step n m 1 d hx0 hd0 hdn⟩
  have hcard : (realAPSet 1 m d + realAPSet 1 m d).card ≤
      (shiftedDiffs 0 1 d 1 m ∪ shiftedDiffs 2 1 d 2 m ∪ stepDiffs d m).card := by
    rw [card_realAPSet_add_self 1 m d hd_ne, Finset.card_union_of_disjoint hDQ,
      Finset.card_union_of_disjoint hD02, card_shiftedDiffs 0 1 d 1 m hd_ne,
      card_shiftedDiffs 2 1 d 2 m hd_ne, card_stepDiffs d m hd_ne]
    omega
  exact not_isMSTDSet_of_extra_differences n (realAPSet 1 m d)
    (shiftedDiffs 0 1 d 1 m ∪ shiftedDiffs 2 1 d 2 m ∪ stepDiffs d m) hE hdisj hcard

private theorem not_isMSTD_of_start_zero (n m : ℕ) (d : ℝ) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hdn : (n : ℝ) - 1 < d) (hdint : ∀ k : ℤ, d ≠ k) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet 0 m d) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : 0 < d := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd0
  have hd2 : (2 : ℝ) < d := by linarith
  have hx0 : (0 : ℝ) ≤ 0 := le_rfl
  have hxx : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hb1 : (1 : ℝ) + n - 1 < ((2 : ℕ) : ℝ) * d := by
    have h2eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2eq]
    linarith [hdn, hnR]
  have hb2 : (2 : ℝ) + n - 1 < ((2 : ℕ) : ℝ) * d := by
    have h2eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2eq]
    linarith [hdn, hnR]
  have hne12 : ∀ i j : ℕ, ((1 : ℝ) - 2) ≠ ((i : ℝ) - j) * d := by
    intro i j hcon
    rcases lt_or_ge i j with hij | hij
    · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      have hle : (i : ℝ) - (j : ℝ) ≤ -1 := by linarith
      have hmul : ((i : ℝ) - (j : ℝ)) * d ≤ (-1) * d :=
        mul_le_mul_of_nonneg_right hle hd0.le
      linarith [hcon, hmul, hd2]
    · have hij' : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hij
      have hnn : (0 : ℝ) ≤ ((i : ℝ) - (j : ℝ)) * d :=
        mul_nonneg (by linarith) hd0.le
      linarith [hcon, hnn]
  have hD12 : Disjoint (shiftedDiffs 1 0 d 2 m) (shiftedDiffs 2 0 d 2 m) :=
    disjoint_shifted_shifted 1 2 0 d 2 2 m hne12
  have hD1Q : Disjoint (shiftedDiffs 1 0 d 2 m) (stepDiffs d m) :=
    disjoint_step_shifted 1 0 d 2 m
      (ne_sub_mul_of_ne 0 d 1 n hx0 hxx hdn hnR (by norm_num) (by norm_num)
        (by norm_num))
  have hD2Q : Disjoint (shiftedDiffs 2 0 d 2 m) (stepDiffs d m) :=
    disjoint_step_shifted 2 0 d 2 m
      (ne_sub_mul_of_ne 0 d 2 n hx0 hxx hdn hnR (by norm_num) (by norm_num) le_rfl)
  have hD1 : Disjoint (stepDiffs d m) (shiftedDiffs 1 0 d 2 m) := hD1Q.symm
  have hD2 : Disjoint (stepDiffs d m ∪ shiftedDiffs 1 0 d 2 m)
      (shiftedDiffs 2 0 d 2 m) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hD2Q.symm, hD12⟩
  have hDQ1 : Disjoint (stepDiffs d m) ({1 - d} : Finset ℝ) := by
    rw [Finset.disjoint_left]
    intro y hyQ hy1
    obtain rfl := Finset.mem_singleton.mp hy1
    obtain ⟨j, hj, h⟩ := Finset.mem_image.mp hyQ
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have h2 : (j : ℝ) * d = d - 1 := by linarith [h]
    have h3 : d ≤ (j : ℝ) * d := le_mul_of_one_le_left hd0.le hj1
    linarith [h2, h3]
  have hDN1 : Disjoint (shiftedDiffs 1 0 d 2 m) ({1 - d} : Finset ℝ) := by
    rw [Finset.disjoint_left]
    intro y hyS hy1
    obtain rfl := Finset.mem_singleton.mp hy1
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hyS
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have h2 : (i : ℝ) * d = d := by linarith [h]
    have h3 : (2 : ℝ) * d ≤ (i : ℝ) * d := mul_le_mul_of_nonneg_right hi2 hd0.le
    linarith [h2, h3, hd0]
  have hDN2 : Disjoint (shiftedDiffs 2 0 d 2 m) ({1 - d} : Finset ℝ) := by
    rw [Finset.disjoint_left]
    intro y hyS hy1
    obtain rfl := Finset.mem_singleton.mp hy1
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hyS
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have h2 : (i : ℝ) * d = 1 + d := by linarith [h]
    have h3 : (2 : ℝ) * d ≤ (i : ℝ) * d := mul_le_mul_of_nonneg_right hi2 hd0.le
    linarith [h2, h3, hd2]
  have hD3 : Disjoint (stepDiffs d m ∪ shiftedDiffs 1 0 d 2 m ∪ shiftedDiffs 2 0 d 2 m)
      ({1 - d} : Finset ℝ) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨hDQ1, hDN1⟩, hDN2⟩
  have mem1d : (1 - d) ∈ (realIntervalSet n ∪ realAPSet 0 m d) -
      (realIntervalSet n ∪ realAPSet 0 m d) :=
    Finset.mem_sub.mpr ⟨1, Finset.mem_union_left _
      (mem_realIntervalSet.mpr ⟨1, by omega, by simp⟩), d, Finset.mem_union_right _
      (mem_realAPSet_iff.mpr ⟨1, by omega, by simp⟩), by ring⟩
  have nmem1d : (1 - d) ∉ (realIntervalSet n ∪ realAPSet 0 m d) - realIntervalSet n := by
    intro hcon
    obtain ⟨a, ha, b, hb, heq⟩ := Finset.mem_sub.mp hcon
    obtain ⟨j, hj, rfl⟩ := mem_realIntervalSet.mp hb
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨p, _, rfl⟩ := mem_realIntervalSet.mp ha
      apply hdint (1 - p + j)
      push_cast
      linarith [heq]
    · obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp ha
      have hsum : (i : ℝ) * d + d = 1 + (j : ℝ) := by linarith [heq]
      have hnn : (0 : ℝ) ≤ (i : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd0.le
      have h1lt : (n : ℝ) < (j : ℝ) + 2 := by linarith [hsum, hnn, hdn]
      have h2le : (j : ℝ) + 1 ≤ (n : ℝ) := by
        have hjn : j + 1 ≤ n := by omega
        exact_mod_cast hjn
      have hj_eq : j + 1 = n := by
        have h1n : n < j + 2 := by exact_mod_cast h1lt
        have h2n : j + 1 ≤ n := by exact_mod_cast h2le
        omega
      have hjR : (j : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hj_eq
      have hi0 : i = 0 := by
        by_contra hi0
        have hi1n : 1 ≤ i := Nat.pos_of_ne_zero hi0
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1n
        have hge : d ≤ (i : ℝ) * d := le_mul_of_one_le_left hd0.le hi1
        linarith [hsum, hjR, hge, hdn, hnR]
      subst hi0
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_sub] at heq
      apply hdint n
      rw [Int.cast_natCast]
      linarith [heq, hjR]
  have hE : stepDiffs d m ∪ shiftedDiffs 1 0 d 2 m ∪ shiftedDiffs 2 0 d 2 m ∪ {1 - d} ⊆
      (realIntervalSet n ∪ realAPSet 0 m d) - (realIntervalSet n ∪ realAPSet 0 m d) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · rcases Finset.mem_union.mp hy with hy | hy
        · exact mem_sub_of_mem_stepDiffs n m 0 d y hy
        · exact mem_sub_of_mem_shiftedDiffs n m 0 d 1 2
            (mem_realIntervalSet.mpr ⟨1, by omega, by simp⟩) y hy
      · exact mem_sub_of_mem_shiftedDiffs n m 0 d 2 2
          (mem_realIntervalSet.mpr ⟨2, by omega, by simp⟩) y hy
    · obtain rfl := Finset.mem_singleton.mp hy
      exact mem1d
  have hdisj : Disjoint ((realIntervalSet n ∪ realAPSet 0 m d) - realIntervalSet n)
      (stepDiffs d m ∪ shiftedDiffs 1 0 d 2 m ∪ shiftedDiffs 2 0 d 2 m ∪ {1 - d}) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact disjoint_sub_step n m 0 d hx0 hd0 hdn
    · exact disjoint_sub_shifted n m 0 d 1 2 hx0 hd0 hb1
    · exact disjoint_sub_shifted n m 0 d 2 2 hx0 hd0 hb2
    · rw [Finset.disjoint_left]
      intro y hyU hy1
      obtain rfl := Finset.mem_singleton.mp hy1
      exact nmem1d hyU
  have hcard : (realAPSet 0 m d + realAPSet 0 m d).card ≤
      (stepDiffs d m ∪ shiftedDiffs 1 0 d 2 m ∪ shiftedDiffs 2 0 d 2 m ∪ {1 - d}).card := by
    rw [card_realAPSet_add_self 0 m d hd_ne, Finset.card_union_of_disjoint hD3,
      Finset.card_union_of_disjoint hD2, Finset.card_union_of_disjoint hD1,
      card_stepDiffs d m hd_ne, card_shiftedDiffs 1 0 d 2 m hd_ne,
      card_shiftedDiffs 2 0 d 2 m hd_ne, Finset.card_singleton]
    omega
  exact not_isMSTDSet_of_extra_differences n (realAPSet 0 m d)
    (stepDiffs d m ∪ shiftedDiffs 1 0 d 2 m ∪ shiftedDiffs 2 0 d 2 m ∪ {1 - d})
    hE hdisj hcard

-- The proof does not need `hp₁` or `hp₂`; the argument keeps the wanted statement's signature.
set_option linter.unusedVariables false in
/-- **An interval and an overlapping progression whose denominators share a factor are not MSTD.**
Let $n \ge 3$ and $m \ge 2$ be natural numbers, and let $s_1, s_2, p_1, p_2, q_1, q_2$ be natural
numbers with $p_1 > 0$, $p_2 > 0$, $\gcd(p_1, q_1) = \gcd(p_2, q_2) = 1$ and $\gcd(q_1, q_2) > 1$.
Let $x = s_1 + p_1/q_1$ and $d = s_2 + p_2/q_2$, where a fraction with denominator $0$ is read as
$0$, and suppose that $x < n - 1 < d$. Write $I_n = \{0, 1, \dots, n - 1\}$ and
$J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then $I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 21
(`integers-2026-A58-lem-21`). -/
public theorem not_isMSTDSet_intervalAP_overlap_of_one_lt_gcd (n m : ℕ) (x d : ℝ)
    (s₁ s₂ p₁ p₂ q₁ q₂ : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hc₁ : Nat.Coprime p₁ q₁) (hc₂ : Nat.Coprime p₂ q₂)
    (hl : 1 < Nat.gcd q₁ q₂) (hx : x = s₁ + (p₁ : ℝ) / q₁) (hd : d = s₂ + (p₂ : ℝ) / q₂)
    (hx₁ : x < (n : ℝ) - 1) (hdn : (n : ℝ) - 1 < d) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact add_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hq1_ne_one : q₁ ≠ 1 := by
    rintro rfl
    rw [Nat.gcd_one_left] at hl
    omega
  by_cases hq1 : q₁ = 0
  · have hx_nat : x = s₁ := by simpa [hq1] using hx
    have hq2_ge : 2 ≤ q₂ := by
      have h := hl
      rw [hq1, Nat.gcd_zero_left] at h
      omega
    by_cases hs0 : s₁ = 0
    · have hx0' : x = 0 := by simp [hx_nat, hs0]
      rw [hx0']
      have hdint : ∀ k : ℤ, d ≠ k := fun k h =>
        ne_int_of_rat_form s₂ p₂ q₂ hq2_ge hc₂ k (hd.symm.trans h)
      exact not_isMSTD_of_start_zero n m d hn hm hdn hdint
    · by_cases hs1 : s₁ = 1
      · have hx1' : x = 1 := by simp [hx_nat, hs1]
        rw [hx1']
        exact not_isMSTD_of_start_one n m d hn hm hdn
      · have hx_ne0 : x ≠ 0 := by rw [hx_nat]; exact_mod_cast hs0
        have hx_ne1 : x ≠ 1 := by rw [hx_nat]; exact_mod_cast hs1
        exact not_isMSTD_of_ne_zero_one n m x d hn hm hx0 hx_ne0 hx_ne1 hx₁ hdn
  · have hq1_ge : 2 ≤ q₁ := by omega
    have hx_ne0 : x ≠ 0 := by
      intro h
      exact ne_int_of_rat_form s₁ p₁ q₁ hq1_ge hc₁ 0 (by rw [← hx, h]; simp)
    have hx_ne1 : x ≠ 1 := by
      intro h
      exact ne_int_of_rat_form s₁ p₁ q₁ hq1_ge hc₁ 1 (by rw [← hx, h]; simp)
    exact not_isMSTD_of_ne_zero_one n m x d hn hm hx0 hx_ne0 hx_ne1 hx₁ hdn
end MetaMathlibExt
