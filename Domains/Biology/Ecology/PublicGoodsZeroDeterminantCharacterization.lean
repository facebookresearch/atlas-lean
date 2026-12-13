/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-determinant strategies of the linear public goods game

In the iterated linear public goods game of `n ≥ 2` players, with `a_j = r c (j + 1) / n - c` and
`b_j = r c j / n`, Hilbe, Wu, Traulsen and Nowak characterize the zero-determinant strategies
without their parameters: a memory-one strategy `p = (p_{S,j})` is one exactly when
`p_{C,j}` and `p_{D,j}` are affine in `j` with a common slope, with an exception.

## Main results

* `publicGoods_zeroDeterminant_characterization`: the theorem.

## Implementation notes

`LinearConditions n p`, the source's equalities, is an undocumented part of the statement.
For a vector satisfying them, the slope `d = p_{C,1} - p_{C,0}` and `p_{C,0} - p_{D,0}` are, for a
zero-determinant strategy, `c (φ / (n - 1) - φ (1 - s) r / n)` and
`1 + c (φ (1 - s)(1 - r / n) - φ)`, and `p_{D,0} = φ (1 - s) l`. This linear system in
`(φ, φ (1 - s))` has determinant `c² (1 - r) / (n - 1) ≠ 0`, so it has one solution `(u, v)`.
The vector is a zero-determinant strategy exactly when `u ≠ 0` and `p_{D,0} = 0` if `v = 0`; the
second condition always holds for a strategy, since `v = 0` gives `p_{C,n-1} = 1 + p_{D,0}`.
When `1 < r < n`, `u = 0` holds only for the strategy that repeats its own last move.

## References

* C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, *Evolutionary performance of zero-determinant
  strategies in multiplayer games*, J. Theor. Biol. 374 (2015), 115–124, Section 2.2, Eq. (5)
  and Fig. 2, and Appendix A.3, Proposition 1. https://doi.org/10.1016/j.jtbi.2015.03.032
-/

@[expose] public section

namespace Domains.Biology.Ecology.PublicGoodsZeroDeterminantCharacterization

open Finset
open Domains.Biology.Ecology.IteratedMultiplayerDilemma
open Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy

variable {n : ℕ}

-- The source's equalities: `p_{S,j+1} - p_{S,j} = p_{S,j} - p_{S,j-1}` for `S ∈ {C, D}` and
-- `1 ≤ j ≤ n - 2`, and `p_{C,j+1} - p_{D,j+1} = p_{C,j} - p_{D,j}` for `0 ≤ j ≤ n - 2`.
@[nolint docBlame]
def LinearConditions (n : ℕ) (p : Bool → ℕ → ℝ) : Prop :=
  (∀ S j, 1 ≤ j → j + 2 ≤ n → p S (j + 1) - p S j = p S j - p S (j - 1)) ∧
    ∀ j, j + 2 ≤ n → p true (j + 1) - p false (j + 1) = p true j - p false j

-- The linear system for `(u, v) = (φ, φ (1 - s))`.
private def Solves (n : ℕ) (r c : ℝ) (p : Bool → ℕ → ℝ) (u v : ℝ) : Prop :=
  p true 1 - p true 0 = c * (u / ((n : ℝ) - 1) - v * r / n) ∧
    p true 0 - p false 0 = 1 + c * (v * (1 - r / n) - u)

private theorem cast_facts (hn : 2 ≤ n) : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 ∧ (0 : ℝ) < n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by linarith, by linarith, by linarith⟩

theorem linearConditions_iff (hn : 2 ≤ n) {p : Bool → ℕ → ℝ} :
    LinearConditions n p ↔ ∃ d : ℝ, ∀ S, ∀ j < n, p S j = p S 0 + j * d := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨p true 1 - p true 0, ?_⟩
    have key : ∀ j, (j < n → ∀ S, p S j = p S 0 + j * (p true 1 - p true 0)) ∧
        (j + 1 < n → ∀ S, p S (j + 1) = p S 0 + ((j + 1 : ℕ) : ℝ) * (p true 1 - p true 0)) := by
      intro j
      induction j with
      | zero =>
        refine ⟨fun _ S => by simp, fun _ S => ?_⟩
        cases S
        · have := h2 0 (by omega)
          simp only [zero_add, Nat.cast_one, one_mul] at this ⊢
          linarith
        · simp
      | succ j ih =>
        refine ⟨fun hj => ih.2 hj, fun hj S => ?_⟩
        have e := h1 S (j + 1) (by omega) (by omega)
        have a := ih.1 (by omega) S
        have b := ih.2 (by omega) S
        simp only [Nat.add_sub_cancel] at e
        push_cast at b ⊢
        linear_combination e + 2 * b - a
    intro S j hj
    exact (key j).1 hj S
  · rintro ⟨d, hd⟩
    refine ⟨fun S j hj1 hj2 => ?_, fun j hj => ?_⟩
    · rw [hd S (j + 1) (by omega), hd S j (by omega), hd S (j - 1) (by omega), Nat.cast_sub hj1]
      push_cast
      ring
    · rw [hd true (j + 1) (by omega), hd false (j + 1) (by omega), hd true j (by omega),
        hd false j (by omega)]
      ring

section Formulas

variable {r c : ℝ} {p : Bool → ℕ → ℝ} {l s φ : ℝ}

private theorem formula_true
    (hp : IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ) {j : ℕ}
    (hj : j < n) : p true j = 1 + φ * ((1 - s) * (l - (r * c * (j + 1) / n - c)) -
      ((n : ℝ) - j - 1) / ((n : ℝ) - 1) * c) := by
  rw [(hp.2.2 j hj).1]
  simp only [publicGoodsA, publicGoodsB]
  push_cast
  ring

private theorem formula_false
    (hp : IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ) {j : ℕ}
    (hj : j < n) :
    p false j = φ * ((1 - s) * (l - r * c * j / n) + (j : ℝ) / ((n : ℝ) - 1) * c) := by
  rw [(hp.2.2 j hj).2]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [publicGoodsB]
  · simp only [publicGoodsA, publicGoodsB]
    rw [Nat.cast_sub (Nat.succ_le_of_lt hj0)]
    push_cast
    ring

private theorem affine_of_zd (hn : 2 ≤ n)
    (hp : IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ) :
    ∀ S, ∀ j < n, p S j = p S 0 + j * (φ * c * (1 / ((n : ℝ) - 1) - (1 - s) * r / n)) := by
  obtain ⟨hn0, hn1, -⟩ := cast_facts hn
  intro S j hj
  cases S
  · rw [formula_false hp hj, formula_false hp (by omega : 0 < n)]
    push_cast
    field_simp
    ring
  · rw [formula_true hp hj, formula_true hp (by omega : 0 < n)]
    push_cast
    field_simp
    ring

private theorem solves_of_zd (hn : 2 ≤ n)
    (hp : IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ) :
    Solves n r c p φ (φ * (1 - s)) ∧ p false 0 = φ * (1 - s) * l := by
  obtain ⟨hn0, hn1, -⟩ := cast_facts hn
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [formula_true hp h1, formula_true hp h0]
    push_cast
    field_simp
    ring
  · rw [formula_true hp h0, formula_false hp h0]
    push_cast
    field_simp
    ring
  · rw [formula_false hp h0]
    push_cast
    ring

end Formulas

section System

variable {r c : ℝ} {p : Bool → ℕ → ℝ}

private theorem solves_keys (hn : 2 ≤ n) {u v : ℝ} (hS : Solves n r c p u v) :
    c * (1 - r) * v = ((n : ℝ) - 1) * (p true 1 - p true 0) + (p true 0 - p false 0 - 1) ∧
      c * n * (1 - r) * u = ((n : ℝ) - 1) * (((n : ℝ) - r) * (p true 1 - p true 0) +
        r * (p true 0 - p false 0 - 1)) := by
  obtain ⟨hn0, hn1, -⟩ := cast_facts hn
  constructor
  · rw [hS.1, hS.2]
    field_simp
    ring
  · rw [hS.1, hS.2]
    field_simp
    ring

private theorem solves_unique (hn : 2 ≤ n) (hc : c ≠ 0) (hr : r ≠ 1) {u v u' v' : ℝ}
    (hS : Solves n r c p u v) (hS' : Solves n r c p u' v') : u = u' ∧ v = v' := by
  obtain ⟨hn0, -, -⟩ := cast_facts hn
  have h1r : (1 : ℝ) - r ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
  obtain ⟨kv, ku⟩ := solves_keys hn hS
  obtain ⟨kv', ku'⟩ := solves_keys hn hS'
  exact ⟨mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc hn0) h1r) (ku.trans ku'.symm),
    mul_left_cancel₀ (mul_ne_zero hc h1r) (kv.trans kv'.symm)⟩

private theorem solves_exists (hn : 2 ≤ n) (hc : c ≠ 0) (hr : r ≠ 1) :
    ∃ u v, Solves n r c p u v := by
  obtain ⟨hn0, hn1, -⟩ := cast_facts hn
  have h1r : (1 : ℝ) - r ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
  refine ⟨((n : ℝ) - 1) * (((n : ℝ) - r) * (p true 1 - p true 0) +
      r * (p true 0 - p false 0 - 1)) / (c * n * (1 - r)),
    (((n : ℝ) - 1) * (p true 1 - p true 0) + (p true 0 - p false 0 - 1)) / (c * (1 - r)),
    ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

end System

section Converse

variable {r c : ℝ} {p : Bool → ℕ → ℝ}

-- Under the conditions, the entries are affine in `j` with the slope `p_{C,1} - p_{C,0}`.
private theorem affine_of_conditions (hn : 2 ≤ n) (h : LinearConditions n p) :
    ∀ S, ∀ j < n, p S j = p S 0 + j * (p true 1 - p true 0) := by
  obtain ⟨d, hd⟩ := (linearConditions_iff hn).1 h
  have h1 := hd true 1 (by omega)
  have : d = p true 1 - p true 0 := by
    rw [h1]
    push_cast
    ring
  rw [← this]
  exact hd

-- For a strategy, `v = 0` forces `p_{D,0} = 0`.
private theorem pD0_eq_zero (hn : 2 ≤ n)
    (hp01 : ∀ S, ∀ j < n, p S j ∈ Set.Icc (0 : ℝ) 1) (h : LinearConditions n p) {u v : ℝ}
    (hS : Solves n r c p u v) (hv : v = 0) : p false 0 = 0 := by
  obtain ⟨kv, -⟩ := solves_keys hn hS
  rw [hv, mul_zero] at kv
  have haff := affine_of_conditions hn h true (n - 1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at haff
  have hle := (hp01 true (n - 1) (by omega)).2
  have hge := (hp01 false 0 (by omega)).1
  linarith

private theorem zd_iff_of_solves (hn : 2 ≤ n) (hc : c ≠ 0) (hr : r ≠ 1)
    (hp01 : ∀ S, ∀ j < n, p S j ∈ Set.Icc (0 : ℝ) 1) (h : LinearConditions n p) {u v : ℝ}
    (hS : Solves n r c p u v) :
    (∃ l s φ, IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ) ↔
      u ≠ 0 ∧ (v = 0 → p false 0 = 0) := by
  obtain ⟨hn0, hn1, -⟩ := cast_facts hn
  constructor
  · rintro ⟨l, s, φ, hp⟩
    obtain ⟨hS', hpf⟩ := solves_of_zd hn hp
    obtain ⟨rfl, rfl⟩ := solves_unique hn hc hr hS hS'
    exact ⟨hp.2.1, fun hv => by rw [hpf, hv, zero_mul]⟩
  · rintro ⟨hu, hv⟩
    have haff := affine_of_conditions hn h
    set s := 1 - v / u with hs
    set l := if v = 0 then 0 else p false 0 / v with hl
    have hφs : u * (1 - s) = v := by
      rw [hs]
      field_simp
      ring
    have hvl : v * l = p false 0 := by
      by_cases hv0 : v = 0
      · rw [hl]
        simp only [hv0, ↓reduceIte, mul_zero]
        exact (hv hv0).symm
      · rw [hl]
        simp only [hv0, ↓reduceIte]
        field_simp
    have hc1 : ((n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹ = 1 := mul_inv_cancel₀ hn1
    refine ⟨l, s, u, hp01, hu, fun j hj => ⟨?_, ?_⟩⟩
    · rw [haff true j hj]
      simp only [publicGoodsA, publicGoodsB]
      push_cast
      linear_combination hS.2 + (j : ℝ) * hS.1 + (c * u) * hc1 - hvl -
        (l - (r * c * (j + 1) / n - c)) * hφs
    · rw [haff false j hj]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [Nat.cast_zero, zero_mul, add_zero, zero_div, publicGoodsB, mul_zero,
          sub_zero]
        linear_combination -hvl - l * hφs
      · simp only [publicGoodsA, publicGoodsB]
        rw [Nat.cast_sub (Nat.succ_le_of_lt hj0)]
        push_cast
        linear_combination (j : ℝ) * hS.1 - hvl - (l - r * c * j / n) * hφs

-- In the public goods game proper, `u = 0` only for the strategy repeating its last move.
private theorem zd_iff_not_repeat (hn : 2 ≤ n) (hc : c ≠ 0) (hr1 : 1 < r) (hrn : r < n)
    (hp01 : ∀ S, ∀ j < n, p S j ∈ Set.Icc (0 : ℝ) 1) :
    (∃ l s φ, IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ) ↔
      LinearConditions n p ∧ ¬ ∀ j < n, p true j = 1 ∧ p false j = 0 := by
  obtain ⟨hn0, hn1, hnpos⟩ := cast_facts hn
  have hr : r ≠ 1 := hr1.ne'
  constructor
  · rintro ⟨l, s, φ, hp⟩
    refine ⟨(linearConditions_iff hn).2 ⟨_, affine_of_zd hn hp⟩, fun hrep => ?_⟩
    have h0 : Solves n r c p 0 0 := by
      obtain ⟨a1, -⟩ := hrep 1 (by omega)
      obtain ⟨a0, b0⟩ := hrep 0 (by omega)
      refine ⟨?_, ?_⟩ <;> simp [a1, a0, b0]
    obtain ⟨hS', -⟩ := solves_of_zd hn hp
    exact hp.2.1 (solves_unique hn hc hr h0 hS').1.symm
  · rintro ⟨h, hrep⟩
    obtain ⟨u, v, hS⟩ := solves_exists (p := p) hn hc hr
    refine (zd_iff_of_solves hn hc hr hp01 h hS).2 ⟨fun hu => hrep ?_,
      pD0_eq_zero hn hp01 h hS⟩
    have haff := affine_of_conditions hn h
    have hd : p true 1 - p true 0 = -(c * v) * r / n := by
      rw [hS.1, hu]
      ring
    have hq : p true 0 - p false 0 = 1 + (c * v) * (1 - r / n) := by
      rw [hS.2, hu]
      ring
    have hlast : p true (n - 1) = p false 0 + 1 + (c * v) * (1 - r) := by
      rw [haff true (n - 1) (by omega), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hd]
      have : p true 0 = p false 0 + 1 + (c * v) * (1 - r / n) := by linarith
      rw [this]
      field_simp
      ring
    have hrn' : 0 < 1 - r / n := by
      have : r / n < 1 := (div_lt_one hnpos).2 hrn
      linarith
    have hT0 := (hp01 true 0 (by omega)).2
    have hTl := (hp01 true (n - 1) (by omega)).2
    have hF0 := (hp01 false 0 (by omega)).1
    have hw : c * v = 0 := by
      rcases lt_trichotomy (c * v) 0 with hneg | h0 | hpos
      · have : 0 < (c * v) * (1 - r) := mul_pos_of_neg_of_neg hneg (by linarith)
        linarith
      · exact h0
      · have : 0 < (c * v) * (1 - r / n) := mul_pos hpos hrn'
        linarith
    rw [hw] at hd hq
    simp only [neg_zero, zero_mul, zero_div, add_zero] at hd hq
    intro j hj
    have hpf : p false 0 = 0 := by linarith
    rw [haff true j hj, haff false j hj, hd, mul_zero, add_zero, add_zero]
    constructor <;> linarith

end Converse

section Reactive

-- The reactive strategy `(p_2, p_1, p_0)` of three players.
private def reactive (v : Fin 3 → ℝ) : Bool → ℕ → ℝ :=
  fun _ j => if j = 0 then v 2 else if j = 1 then v 1 else v 0

private theorem convex_plane :
    Convex ℝ {v : Fin 3 → ℝ | (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) ∧ v 0 - v 1 = v 1 - v 2} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hx.1 i).1, (hy.1 i).1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hx.1 i).2, (hy.1 i).2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * hx.2 + b * hy.2

private theorem plane_eq_convexHull :
    {v : Fin 3 → ℝ | (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) ∧ v 0 - v 1 = v 1 - v 2} =
      convexHull ℝ {![0, 0, 0], ![1, 1 / 2, 0], ![1, 1, 1], ![0, 1 / 2, 1]} := by
  apply Set.Subset.antisymm
  · rintro v ⟨hv, hpl⟩
    set a := v 0
    set b := v 2
    have ha := hv 0
    have hb := hv 2
    let w : Fin 4 → ℝ := ![(1 - a) * (1 - b), a * (1 - b), a * b, (1 - a) * b]
    let z : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 1 / 2, 0], ![1, 1, 1], ![0, 1 / 2, 1]]
    have hmem := (convex_convexHull ℝ
      ({![0, 0, 0], ![1, 1 / 2, 0], ![1, 1, 1], ![0, 1 / 2, 1]} : Set (Fin 3 → ℝ))).sum_mem
      (t := Finset.univ) (w := w) (z := z)
      (fun i _ => by
        fin_cases i <;> simp only [w] <;> simp <;> nlinarith [ha.1, ha.2, hb.1, hb.2])
      (by simp [w, Fin.sum_univ_four]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [z]))
    convert hmem using 1
    funext k
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, w, z]
    fin_cases k <;> simp <;> linarith
  · refine convexHull_min ?_ convex_plane
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      exact ⟨fun i => by fin_cases i <;> norm_num, by norm_num⟩

private theorem plane_segments (v : Fin 3 → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1)
    (hpl : v 0 - v 1 = v 1 - v 2) :
    (v 2 = 0 ↔ v ∈ segment ℝ ![0, 0, 0] ![1, 1 / 2, 0]) ∧
      (v 0 = 1 ↔ v ∈ segment ℝ ![1, 1 / 2, 0] ![1, 1, 1]) := by
  refine ⟨⟨fun h2 => ⟨1 - v 0, v 0, by linarith [(hv 0).2], (hv 0).1, by ring, ?_⟩, ?_⟩,
    ⟨fun h0 => ⟨1 - v 2, v 2, by linarith [(hv 2).2], (hv 2).1, by ring, ?_⟩, ?_⟩⟩
  · funext k
    fin_cases k <;> simp <;> linarith
  · rintro ⟨a, b, -, -, -, rfl⟩
    simp
  · funext k
    fin_cases k <;> simp <;> linarith
  · rintro ⟨a, b, -, -, hab, rfl⟩
    simpa using hab

private theorem reactive_zd_iff {r c : ℝ} (hc : c ≠ 0) (hr1 : 1 < r) (hr3 : r < 3)
    (v : Fin 3 → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) :
    (∃ l s φ, IsZeroDeterminant 3 (publicGoodsA 3 r c) (publicGoodsB 3 r c) (reactive v) l s φ) ↔
      v 0 - v 1 = v 1 - v 2 := by
  have h01 : ∀ S, ∀ j < 3, reactive v S j ∈ Set.Icc (0 : ℝ) 1 := by
    intro S j hj
    interval_cases j <;> simp [reactive, hv]
  rw [zd_iff_not_repeat (by norm_num) hc hr1 (by exact_mod_cast hr3) h01]
  constructor
  · rintro ⟨⟨h1, -⟩, -⟩
    have := h1 true 1 le_rfl (by norm_num)
    simp only [reactive] at this
    norm_num at this
    linarith
  · intro hpl
    refine ⟨⟨fun S j hj1 hj2 => ?_, fun j hj => by simp [reactive]⟩, fun hrep => ?_⟩
    · obtain rfl : j = 1 := by omega
      simp only [reactive]
      norm_num
      linarith
    · obtain ⟨h1, h2⟩ := hrep 0 (by norm_num)
      simp only [reactive, ↓reduceIte] at h1 h2
      linarith

end Reactive

-- The memory-one strategies, restricted to `j < n`, whose entries are affine in `j` with a common
-- slope: a subspace of dimension `3`.
private theorem exists_subspace (hn : 2 ≤ n) :
    ∃ V : Submodule ℝ (Bool × Fin n → ℝ), Module.finrank ℝ V = 3 ∧
      (∀ w, w ∈ V ↔ ∃ α β d : ℝ, ∀ S (j : Fin n), w (S, j) = (if S then α else β) + (j : ℝ) * d) ∧
      ∀ (r c : ℝ) (p : Bool → ℕ → ℝ) (l s φ : ℝ),
        IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ →
          (fun x : Bool × Fin n => p x.1 x.2) ∈ V := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Bool × Fin n → ℝ) :=
    { toFun := fun w x => (if x.1 then w 0 else w 1) + ((x.2 : ℕ) : ℝ) * w 2
      map_add' := fun w w' => by
        funext x
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun a w => by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hinj : Function.Injective L := by
    intro w w' h
    have e0 := congrFun h (true, ⟨0, by omega⟩)
    have e1 := congrFun h (false, ⟨0, by omega⟩)
    have e2 := congrFun h (true, ⟨1, by omega⟩)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Bool.false_eq_true] at e0 e1 e2
    funext i
    fin_cases i <;> simp <;> push_cast at e0 e1 e2 <;> linarith
  refine ⟨LinearMap.range L, ?_, fun w => ⟨?_, ?_⟩, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  · rintro ⟨y, rfl⟩
    exact ⟨y 0, y 1, y 2, fun S j => rfl⟩
  · rintro ⟨α, β, d, h⟩
    refine ⟨![α, β, d], funext fun x => ?_⟩
    rw [h x.1 x.2]
    rfl
  · intro r c p l s φ hp
    refine ⟨![p true 0, p false 0, φ * c * (1 / ((n : ℝ) - 1) - (1 - s) * r / n)],
      funext fun x => ?_⟩
    obtain ⟨S, j⟩ := x
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [affine_of_zd hn hp S j j.2]
    cases S <;> simp

/-- **Linear characterization of zero-determinant strategies in public goods games.** In the
iterated linear public goods game of `n ≥ 2` players, with contribution `c` and factor `r`, a
cooperator with `j` cooperating co-players gets $a_j = rc(j + 1)/n - c$ and a defector
$b_j = rcj/n$ (`publicGoodsA`, `publicGoodsB`). A memory-one strategy is
$p = (p_{S,j})_{S \in \{C, D\},\, 0 \le j \le n - 1}$; it is a zero-determinant strategy if it is
one for some baseline $l$, slope $s$ and convergence factor $\phi$ (`IsZeroDeterminant`). The
*conditions* are
$p_{S,j+1} - p_{S,j} = p_{S,j} - p_{S,j-1}$ for $S \in \{C, D\}$ and $1 \le j \le n - 2$, and
$p_{C,j+1} - p_{D,j+1} = p_{C,j} - p_{D,j}$ for $0 \le j \le n - 2$.

1. If $p$ is a zero-determinant strategy with parameters $l$, $s$ and $\phi$, it satisfies the
   conditions, $p_{S,j} = p_{S,0} + j\,\phi c\,[\frac{1}{n-1} - (1 - s)\frac{r}{n}]$ for every
   $S$ and $j$, $p_{C,1} - p_{C,0} = c\,[\frac{\phi}{n-1} - \phi(1 - s)\frac{r}{n}]$,
   $p_{C,0} - p_{D,0} = 1 + c\,[\phi(1 - s)(1 - \frac{r}{n}) - \phi]$ and
   $p_{D,0} = \phi(1 - s) l$.
2. A vector satisfies the conditions exactly when $p_{C,j}$ and $p_{D,j}$ are affine in $j$ with
   a common slope: $p_{S,j} = p_{S,0} + j d$ for some $d$.
3. Let $c \ne 0$ and $r \ne 1$, and let $p$ have entries in $[0, 1]$ and satisfy the conditions.
   The system $p_{C,1} - p_{C,0} = c\,[\frac{u}{n-1} - v\frac{r}{n}]$,
   $p_{C,0} - p_{D,0} = 1 + c\,[v(1 - \frac{r}{n}) - u]$ has exactly one solution $(u, v)$; for
   it, $p$ is a zero-determinant strategy if and only if $u \ne 0$ and, when $v = 0$,
   $p_{D,0} = 0$; and $v = 0$ implies $p_{D,0} = 0$.
4. Let $c \ne 0$ and $1 < r < n$. A vector with entries in $[0, 1]$ is a zero-determinant strategy
   if and only if it satisfies the conditions and is not the strategy $p_{C,j} = 1$,
   $p_{D,j} = 0$, which repeats its own last move.
5. The vectors $(p_{S,j})_{S \in \{C, D\},\, 0 \le j \le n - 1}$ form a space of dimension $2n$,
   in which the vectors whose entries are affine in $j$ with a common slope form a subspace of
   dimension $3$ containing every zero-determinant strategy.
6. A zero-determinant strategy with baseline $0$ has $p_{D,0} = 0$, and one with baseline $rc - c$
   has $p_{C,n-1} = 1$.
7. For $n = 3$, $c \ne 0$ and $1 < r < 3$, write a reactive strategy, $p_{C,j} = p_{D,j} = p_j$, as
   $(p_2, p_1, p_0) \in [0, 1]^3$. It is a zero-determinant strategy if and only if
   $p_2 - p_1 = p_1 - p_0$. The points of $[0, 1]^3$ satisfying this form the convex hull of
   ALLD $(0, 0, 0)$, proportional Tit-for-Tat $(1, \frac12, 0)$, ALLC $(1, 1, 1)$ and
   anti-Tit-for-Tat $(0, \frac12, 1)$; among them, those with $p_0 = 0$ form the segment from
   ALLD to proportional Tit-for-Tat, and those with $p_2 = 1$ the segment from proportional
   Tit-for-Tat to ALLC.

Here a memory-one strategy is `p : Bool → ℕ → ℝ`, with `true` for `C` and only the entries with
`j < n` used; the conditions are `LinearConditions n p`; the space of clause 5 is
`Bool × Fin n → ℝ`, of the entries with `j < n`; and the reactive strategy $(p_2, p_1, p_0)$ is
`v : Fin 3 → ℝ` with `v 0 = p_2`, `v 1 = p_1` and `v 2 = p_0`.

Source's version: Hilbe, Wu, Traulsen and Nowak state that the conditions characterize the
zero-determinant strategies of the public goods game with $c > 0$ and $1 < r < n$, and prove the
converse by solving for $l$, $s$ and $\phi$, whose formulas divide by quantities that vanish
when $u = 0$ or $v = 0$; clauses 3 and 4 state what happens there, and are derived here. For
reactive strategies of three players they note that extortionate strategies have $p_0 = 0$ and
generous ones $p_2 = 1$; clause 6, for any strategy, is derived here.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, *Evolutionary performance of
zero-determinant strategies in multiplayer games*, J. Theor. Biol. 374 (2015), 115–124,
Section 2.2, Eq. (5) and Fig. 2, and Appendix A.3, Proposition 1 and Eqs. (19)–(25), read in
PMC4425415. -/
theorem publicGoods_zeroDeterminant_characterization (hn : 2 ≤ n) :
    (∀ (r c : ℝ) (p : Bool → ℕ → ℝ) (l s φ : ℝ),
      IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ →
        LinearConditions n p ∧
        (∀ S, ∀ j < n, p S j = p S 0 + j * (φ * c * (1 / ((n : ℝ) - 1) - (1 - s) * r / n))) ∧
        p true 1 - p true 0 = c * (φ / ((n : ℝ) - 1) - φ * (1 - s) * r / n) ∧
        p true 0 - p false 0 = 1 + c * (φ * (1 - s) * (1 - r / n) - φ) ∧
        p false 0 = φ * (1 - s) * l) ∧
    (∀ p : Bool → ℕ → ℝ, LinearConditions n p ↔ ∃ d : ℝ, ∀ S, ∀ j < n, p S j = p S 0 + j * d) ∧
    (∀ r c : ℝ, c ≠ 0 → r ≠ 1 → ∀ p : Bool → ℕ → ℝ,
      (∀ S, ∀ j < n, p S j ∈ Set.Icc (0 : ℝ) 1) → LinearConditions n p →
      let IsSolution := fun u v : ℝ =>
        p true 1 - p true 0 = c * (u / ((n : ℝ) - 1) - v * r / n) ∧
          p true 0 - p false 0 = 1 + c * (v * (1 - r / n) - u)
      (∃ u v, IsSolution u v) ∧ (∀ u v u' v', IsSolution u v → IsSolution u' v' → u = u' ∧ v = v') ∧
        ∀ u v, IsSolution u v →
          ((∃ l s φ, IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ) ↔
            u ≠ 0 ∧ (v = 0 → p false 0 = 0)) ∧ (v = 0 → p false 0 = 0)) ∧
    (∀ r c : ℝ, c ≠ 0 → 1 < r → r < n → ∀ p : Bool → ℕ → ℝ,
      (∀ S, ∀ j < n, p S j ∈ Set.Icc (0 : ℝ) 1) →
        ((∃ l s φ, IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ) ↔
          LinearConditions n p ∧ ¬ ∀ j < n, p true j = 1 ∧ p false j = 0)) ∧
    Module.finrank ℝ (Bool × Fin n → ℝ) = 2 * n ∧
    (∃ V : Submodule ℝ (Bool × Fin n → ℝ), Module.finrank ℝ V = 3 ∧
      (∀ w, w ∈ V ↔ ∃ α β d : ℝ, ∀ S (j : Fin n), w (S, j) = (if S then α else β) + (j : ℝ) * d) ∧
      ∀ (r c : ℝ) (p : Bool → ℕ → ℝ) (l s φ : ℝ),
        IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p l s φ →
          (fun x : Bool × Fin n => p x.1 x.2) ∈ V) ∧
    (∀ (r c : ℝ) (p : Bool → ℕ → ℝ) (s φ : ℝ),
      IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p 0 s φ → p false 0 = 0) ∧
    (∀ (r c : ℝ) (p : Bool → ℕ → ℝ) (s φ : ℝ),
      IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p (r * c - c) s φ →
        p true (n - 1) = 1) ∧
    (∀ r c : ℝ, c ≠ 0 → 1 < r → r < 3 → ∀ v : Fin 3 → ℝ, (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) →
      ((∃ l s φ, IsZeroDeterminant 3 (publicGoodsA 3 r c) (publicGoodsB 3 r c)
          (fun _ j => if j = 0 then v 2 else if j = 1 then v 1 else v 0) l s φ) ↔
        v 0 - v 1 = v 1 - v 2)) ∧
    {v : Fin 3 → ℝ | (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) ∧ v 0 - v 1 = v 1 - v 2} =
      convexHull ℝ {![0, 0, 0], ![1, 1 / 2, 0], ![1, 1, 1], ![0, 1 / 2, 1]} ∧
    ∀ v : Fin 3 → ℝ, (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) → v 0 - v 1 = v 1 - v 2 →
      (v 2 = 0 ↔ v ∈ segment ℝ ![0, 0, 0] ![1, 1 / 2, 0]) ∧
        (v 0 = 1 ↔ v ∈ segment ℝ ![1, 1 / 2, 0] ![1, 1, 1]) := by
  obtain ⟨hn0, hn1, -⟩ := cast_facts hn
  refine ⟨fun r c p l s φ hp => ?_, fun p => linearConditions_iff hn,
    fun r c hc hr p hp01 h => ?_, fun r c hc hr1 hrn p hp01 => zd_iff_not_repeat hn hc hr1 hrn hp01,
    ?_, exists_subspace hn, fun r c p s φ hp => ?_, fun r c p s φ hp => ?_,
    fun r c hc hr1 hr3 v hv => reactive_zd_iff hc hr1 hr3 v hv, plane_eq_convexHull,
    fun v hv hpl => plane_segments v hv hpl⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := solves_of_zd hn hp
    exact ⟨(linearConditions_iff hn).2 ⟨_, affine_of_zd hn hp⟩, affine_of_zd hn hp,
      by rw [h1], h2, h3⟩
  · exact ⟨solves_exists hn hc hr, fun u v u' v' hS hS' => solves_unique hn hc hr hS hS',
      fun u v hS => ⟨zd_iff_of_solves hn hc hr hp01 h hS, pD0_eq_zero hn hp01 h hS⟩⟩
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
  · rw [(solves_of_zd hn hp).2, mul_zero]
  · rw [formula_true hp (by omega), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp
    ring

end Domains.Biology.Ecology.PublicGoodsZeroDeterminantCharacterization
