/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound

/-!
# Power saving for continuous Turán numbers

The continuous Turán number of every finite planar pattern is bounded by a power strictly
below quadratic. A count of discrete rectangles and the mean inequality give the discrete
bound, which transfers through the comparison with the continuous Turán number.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 3.6
  (`integers-2024-A1-cor-3-6`).
-/

namespace MetaMathlibExt

open Finset in
private theorem count_subsets (s : Finset ℕ) (r : ℕ) (R : ℕ → Prop) [DecidablePred R] :
    ((s.filter R).powersetCard r) = (s.powersetCard r).filter (fun I => ∀ x ∈ I, R x) := by
  ext I
  simp only [mem_powersetCard, mem_filter]
  constructor
  · rintro ⟨hI, hc⟩
    exact ⟨⟨fun x hx => (mem_filter.mp (hI hx)).1, hc⟩,
      fun x hx => (mem_filter.mp (hI hx)).2⟩
  · rintro ⟨⟨hI, hc⟩, hR⟩
    exact ⟨fun x hx => mem_filter.mpr ⟨hI hx, hR x hx⟩, hc⟩

open Finset in
private theorem count_rectangles (s t : Finset ℕ) (r : ℕ) (R : ℕ → ℕ → Prop)
    [DecidableRel R] :
    (∑ y ∈ t, ((s.filter fun x => R x y).card).choose r) =
      ∑ I ∈ s.powersetCard r, (t.filter fun y => ∀ x ∈ I, R x y).card := by
  simp_rw [← card_powersetCard, count_subsets, card_eq_sum_ones, sum_filter]
  rw [sum_comm]

open Finset in
private theorem count_rectangles_le (s t : Finset ℕ) (r k : ℕ) (R : ℕ → ℕ → Prop)
    [DecidableRel R]
    (h : ∀ I ∈ s.powersetCard r, (t.filter fun y => ∀ x ∈ I, R x y).card ≤ k) :
    (∑ y ∈ t, ((s.filter fun x => R x y).card).choose r) ≤ k * s.card ^ r := by
  rw [count_rectangles]
  calc
    _ ≤ ∑ I ∈ s.powersetCard r, k := sum_le_sum h
    _ = k * s.card.choose r := by simp [mul_comm]
    _ ≤ k * s.card ^ r := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

open Finset in
private theorem shifted_degree (r d : ℕ) :
    (d : ℝ) ≤ ((d + 1 - r : ℕ) : ℝ) + r := by
  exact_mod_cast (show d ≤ (d + 1 - r) + r by omega)

open Finset in
private theorem sum_shifted_powers_le (s t : Finset ℕ) (r k : ℕ) (R : ℕ → ℕ → Prop)
    [DecidableRel R]
    (h : ∀ I ∈ s.powersetCard r, (t.filter fun y => ∀ x ∈ I, R x y).card ≤ k) :
    (∑ y ∈ t, (((s.filter fun x => R x y).card + 1 - r : ℕ) : ℝ) ^ r) ≤
      (r.factorial : ℝ) * k * (s.card : ℝ) ^ r := by
  calc
    _ ≤ ∑ y ∈ t, (r.factorial : ℝ) * (((s.filter fun x => R x y).card).choose r : ℝ) := by
      apply sum_le_sum
      intro y hy
      simpa [mul_comm] using
        (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mp
          (Nat.pow_le_choose r ((s.filter fun x => R x y).card))
    _ = (r.factorial : ℝ) * (∑ y ∈ t, (((s.filter fun x => R x y).card).choose r : ℝ)) := by
      rw [mul_sum]
    _ ≤ (r.factorial : ℝ) * (k * (s.card : ℝ) ^ r) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast count_rectangles_le s t r k R h
    _ = _ := by ring

open Finset in
private theorem sum_degrees_le (n r k : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (R : ℕ → ℕ → Prop) [DecidableRel R]
    (h : ∀ I ∈ (range n).powersetCard r,
      ((range n).filter fun y => ∀ x ∈ I, R x y).card ≤ k) :
    (∑ y ∈ range n, (((range n).filter fun x => R x y).card : ℝ)) ≤
      (((r.factorial : ℝ) * k) ^ (r : ℝ)⁻¹ + r) *
        (n : ℝ) ^ (2 - (r : ℝ)⁻¹) := by
  let b (y : ℕ) : ℝ := (((range n).filter fun x => R x y).card + 1 - r : ℕ)
  let C : ℝ := (r.factorial : ℝ) * k
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 ≤ (n : ℝ) := by positivity
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < r := by positivity
  have hb (y : ℕ) : 0 ≤ b y := by dsimp [b]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp : (∑ y ∈ range n, b y) ^ (r : ℝ) ≤ C * (n : ℝ) ^ (2 * (r : ℝ) - 1) := by
    calc
      _ ≤ (n : ℝ) ^ ((r : ℝ) - 1) * ∑ y ∈ range n, b y ^ (r : ℝ) := by
        simpa only [card_range] using
          Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (range n) hr₁ (fun y _ => hb y)
      _ ≤ (n : ℝ) ^ ((r : ℝ) - 1) * (C * (n : ℝ) ^ (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [b, C, card_range, Real.rpow_natCast, mul_assoc] using
          sum_shifted_powers_le (range n) (range n) r k R h
      _ = _ := by
        rw [← mul_assoc, mul_comm ((n : ℝ) ^ ((r : ℝ) - 1)) C, mul_assoc,
          ← Real.rpow_add (by positivity : (0 : ℝ) < n)]
        congr 2
        ring
  have hs : (∑ y ∈ range n, b y) ≤ C ^ (r : ℝ)⁻¹ *
      (n : ℝ) ^ (2 - (r : ℝ)⁻¹) := by
    have hh := (Real.le_rpow_inv_iff_of_pos (sum_nonneg fun y _ => hb y)
      (mul_nonneg hC (by positivity)) hr₀).mpr hp
    rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hn₀] at hh
    have he : (2 * (r : ℝ) - 1) * (r : ℝ)⁻¹ = 2 - (r : ℝ)⁻¹ := by
      field_simp
    rwa [he] at hh
  have he : (1 : ℝ) ≤ 2 - (r : ℝ)⁻¹ := by
    have hi : (r : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hr₀).mpr hr₁
    linarith
  have hnP : (n : ℝ) ≤ (n : ℝ) ^ (2 - (r : ℝ)⁻¹) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ he
  calc
    _ ≤ ∑ y ∈ range n, (b y + (r : ℝ)) :=
      sum_le_sum fun y _ => shifted_degree r _
    _ = (∑ y ∈ range n, b y) + (r : ℝ) * n := by
      simp [sum_add_distrib, mul_comm]
    _ ≤ C ^ (r : ℝ)⁻¹ * (n : ℝ) ^ (2 - (r : ℝ)⁻¹) +
        (r : ℝ) * (n : ℝ) ^ (2 - (r : ℝ)⁻¹) :=
      add_le_add hs (mul_le_mul_of_nonneg_left hnP (by positivity))
    _ = _ := by rw [add_mul]

open Finset in
private theorem cellsContainPattern_of_rectangle {P : Set (ℝ × ℝ)} (X Y : Finset ℝ)
    (hP : P ⊆ (X : Set ℝ) ×ˢ (Y : Set ℝ)) (I J : Finset ℕ)
    (hX : X.card ≤ I.card) (hY : Y.card ≤ J.card) {A : Set (ℕ × ℕ)}
    (hA : ∀ x ∈ I, ∀ y ∈ J, (x, y) ∈ A) :
    CellsContainPattern A P := by
  classical
  let f (x : ℝ) : ℕ := if hx : x ∈ X then
    I.orderEmbOfCardLe hX ((X.orderIsoOfFin rfl).symm ⟨x, hx⟩) else 0
  let g (y : ℝ) : ℕ := if hy : y ∈ Y then
    J.orderEmbOfCardLe hY ((Y.orderIsoOfFin rfl).symm ⟨y, hy⟩) else 0
  have hf : StrictMonoOn f (X : Set ℝ) := by
    intro x hx y hy hxy
    change x ∈ X at hx
    change y ∈ X at hy
    simp only [f, dite_eq_left hx, dite_eq_left hy]
    apply (I.orderEmbOfCardLe hX).strictMono
    exact (X.orderIsoOfFin rfl).symm.strictMono hxy
  have hg : StrictMonoOn g (Y : Set ℝ) := by
    intro x hx y hy hxy
    change x ∈ Y at hx
    change y ∈ Y at hy
    simp only [g, dite_eq_left hx, dite_eq_left hy]
    apply (J.orderEmbOfCardLe hY).strictMono
    exact (Y.orderIsoOfFin rfl).symm.strictMono hxy
  refine ⟨f, g, hf.mono ?_, hg.mono ?_, ?_⟩
  · rintro x ⟨p, hp, rfl⟩
    exact (hP hp).1
  · rintro y ⟨p, hp, rfl⟩
    exact (hP hp).2
  · intro p hp
    have hpX : p.1 ∈ X := (hP hp).1
    have hpY : p.2 ∈ Y := (hP hp).2
    apply hA
    · simpa only [f, dite_eq_left hpX] using I.orderEmbOfCardLe_mem hX
        ((X.orderIsoOfFin rfl).symm ⟨p.1, hpX⟩)
    · simpa only [g, dite_eq_left hpY] using J.orderEmbOfCardLe_mem hY
        ((Y.orderIsoOfFin rfl).symm ⟨p.2, hpY⟩)

open Finset in
private theorem common_neighbors_le {P : Set (ℝ × ℝ)} (X Y : Finset ℝ)
    (hP : P ⊆ (X : Set ℝ) ×ˢ (Y : Set ℝ)) (n : ℕ) (A : Finset (ℕ × ℕ))
    (hfree : ¬ CellsContainPattern (A : Set (ℕ × ℕ)) P) :
    ∀ I ∈ (range n).powersetCard X.card,
      ((range n).filter fun y => ∀ x ∈ I, (x, y) ∈ A).card ≤ Y.card := by
  classical
  intro I hI
  have hIc := (mem_powersetCard.mp hI).2
  apply le_of_lt
  apply lt_of_not_ge
  intro hJ
  obtain ⟨J, hJsub, hJc⟩ := exists_subset_card_eq hJ
  apply hfree
  refine cellsContainPattern_of_rectangle X Y hP I J hIc.ge hJc.ge ?_
  intro x hx y hy
  exact (mem_filter.mp (hJsub hy)).2 x hx

open Finset in
private theorem card_eq_sum_degrees (n : ℕ) (A : Finset (ℕ × ℕ))
    (hA : A ⊆ range n ×ˢ range n) :
    (A.card : ℝ) = ∑ y ∈ range n,
      (((range n).filter fun x => (x, y) ∈ A).card : ℝ) := by
  have hfib (y : ℕ) : (A.filter fun a => a.2 = y).card =
      ((range n).filter fun x => (x, y) ∈ A).card := by
    apply card_bij (fun a _ => a.1)
    · intro a ha
      obtain ⟨ha, hay⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_product.mp (hA ha)).1, by simpa [← hay] using ha⟩
    · intro a ha b hb hab
      exact Prod.ext hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    · intro x hx
      exact ⟨(x, y), mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩, rfl⟩
  have hcard : A.card = ∑ y ∈ range n, (A.filter fun a => a.2 = y).card :=
    card_eq_sum_card_fiberwise fun a ha => (mem_product.mp (hA ha)).2
  exact_mod_cast (hcard.trans (sum_congr rfl fun y _ => hfib y))

open Finset in
private theorem patternEx_isBigO_rpow {P : Set (ℝ × ℝ)} (X Y : Finset ℝ)
    (hP : P ⊆ (X : Set ℝ) ×ˢ (Y : Set ℝ)) (hX : 1 ≤ X.card) :
    (fun n : ℕ => (patternEx n P : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - (X.card : ℝ)⁻¹)) := by
  classical
  let C : ℝ := (((X.card.factorial : ℝ) * Y.card) ^ (X.card : ℝ)⁻¹ + X.card)
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : 0 ≤ C * (n : ℝ) ^ (2 - (X.card : ℝ)⁻¹) := by positivity
  calc
    (patternEx n P : ℝ) ≤
        (⌊C * (n : ℝ) ^ (2 - (X.card : ℝ)⁻¹)⌋₊ : ℕ) := by
      apply Nat.cast_le.mpr
      apply csSup_le'
      rintro _ ⟨A, hA, rfl, hfree⟩
      apply (Nat.le_floor_iff hbound).mpr
      rw [card_eq_sum_degrees n A hA]
      exact sum_degrees_le n X.card Y.card hn hX (fun x y => (x, y) ∈ A)
        (common_neighbors_le X Y hP n A hfree)
    _ ≤ C * (n : ℝ) ^ (2 - (X.card : ℝ)⁻¹) := Nat.floor_le hbound

/-- **Power saving for continuous Turán numbers of finite planar patterns.** Let
$P \subseteq \mathbb{R}^2$ be finite. Then there is a real number $\varepsilon > 0$ such that the
continuous Turán number satisfies $\operatorname{opx}(n, P) = O(n^{2 - \varepsilon})$ as the
natural number $n$ tends to infinity.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 3.6
(`integers-2024-A1-cor-3-6`). -/
public theorem exists_opx_isBigO_rpow {P : Set (ℝ × ℝ)} (hP : P.Finite) :
    ∃ ε : ℝ, 0 < ε ∧
      (fun n : ℕ => opx n P) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (2 - ε)) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, by norm_num, ?_⟩
    simpa only [opx_empty] using
      (Asymptotics.isBigO_zero (fun n : ℕ => (n : ℝ) ^ (2 - (1 : ℝ))) Filter.atTop)
  · let X := (hP.image Prod.fst).toFinset
    let Y := (hP.image Prod.snd).toFinset
    have hsub : P ⊆ (X : Set ℝ) ×ˢ (Y : Set ℝ) := by
      intro p hp
      exact ⟨by simpa [X] using Set.mem_image_of_mem Prod.fst hp,
        by simpa [Y] using Set.mem_image_of_mem Prod.snd hp⟩
    have hX : 1 ≤ X.card := by
      apply Finset.card_pos.mpr
      obtain ⟨p, hp⟩ := hne
      exact ⟨p.1, by simpa [X] using Set.mem_image_of_mem Prod.fst hp⟩
    refine ⟨(X.card : ℝ)⁻¹, inv_pos.mpr ?_, ?_⟩
    · exact_mod_cast (show 0 < X.card from hX)
    · exact (opx_isBigO_patternEx hP).trans (patternEx_isBigO_rpow X Y hsub hX)

end MetaMathlibExt
