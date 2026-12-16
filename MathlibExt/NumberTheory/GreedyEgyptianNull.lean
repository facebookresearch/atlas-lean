/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-term competitors for greedy Egyptian underapproximations

The reciprocal residual after replacing the first denominator $i$ by $i+1$ and choosing a
second denominator $b$ is $A b/(A-b)$, where $A=i(i+1)$. In a short window about $0.52 A$,
consecutive reciprocal residuals differ by a number separated from the integers; one of each
pair thus leaves a substantial interval on which the greedy pair can be improved.

## References

* V. Kovač, [*On eventually greedy best underapproximations by Egyptian fractions*](https://arxiv.org/abs/2406.07218v3),
  J. Number Theory 268 (2025), 39–48, §2, Lemma 3, and §3, Theorem 1, preprint pp. 3–7.
* UnsolvedMath Contributors, record UM-30006764 (`EP-206`), ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted

@[expose] public section

open Set MeasureTheory

/-- The sum `∑_{m ∈ S} 1/m` of the unit fractions with denominators in `S`. -/
noncomputable def unitFractionSum (S : Finset ℕ) : ℝ :=
  ∑ m ∈ S, (1 : ℝ) / m

/-- `q` is the best `n`-term Egyptian underapproximation `R_n(x)` of `x`: `q < x` is a sum of `n`
distinct unit fractions and no sum of `n` distinct unit fractions below `x` is larger. -/
def IsBestUnderapprox (x : ℝ) (n : ℕ) (q : ℝ) : Prop :=
  (∃ S : Finset ℕ, S.card = n ∧ 0 ∉ S ∧ unitFractionSum S = q) ∧ q < x ∧
    ∀ S : Finset ℕ, S.card = n → 0 ∉ S → unitFractionSum S < x → unitFractionSum S ≤ q

/-- `x` has eventually greedy best Egyptian underapproximations (Erdős and Graham; Kovač's
formulation): there are `0 < m 0 < m 1 < ⋯` and `n₀` such that `∑_{k < n} 1 / m k = R_n(x)` for
all `n ≥ n₀`, so from `n₀` on `R_{n+1}(x)` is `R_n(x)` plus one new unit fraction. -/
def HasEventuallyGreedyBestUnderapprox (x : ℝ) : Prop :=
  ∃ m : ℕ → ℕ, StrictMono m ∧ 0 < m 0 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    IsBestUnderapprox x n (∑ k ∈ Finset.range n, (1 : ℝ) / m k)

/-- Erdős Problem 206, stated for a set of positive measure: the set of `x > 0` with eventually
greedy best Egyptian underapproximations has positive Lebesgue measure. -/
def eventuallyGreedyOnPositiveMeasure : Prop :=
  ∃ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), HasEventuallyGreedyBestUnderapprox x


open scoped ENNReal

private noncomputable def param (a b : ℝ) := a * b / (a - b)

private theorem param_sub (a b c : ℝ) (hb : b < a) (hc : c < a) :
    param a c - param a b = a ^ 2 * (c - b) / ((a - c) * (a - b)) := by
  unfold param
  field_simp [sub_ne_zero.mpr hb.ne', sub_ne_zero.mpr hc.ne']
  ring

private theorem param_gap {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hbc : b + 1 ≤ c)
    (hc : c < a) : param a b + 1 ≤ param a c := by
  have hb' : b < a := by linarith
  have he := param_sub a b c hb' hc
  have hd : 0 < (a - c) * (a - b) := mul_pos (sub_pos.mpr hc) (sub_pos.mpr hb')
  have hle : (a - c) * (a - b) ≤ a * a := mul_le_mul (by linarith) (by linarith) (by linarith) ha.le
  have he' : 1 ≤ a ^ 2 * (c - b) / ((a - c) * (a - b)) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg (sq_nonneg a) (by linarith : 0 ≤ c - b - 1)]
  linarith

private theorem param_bounds {a b : ℝ} (ha : 0 < a) (hb : a ≤ 2 * b) (hc : 3 * b ≤ 2 * a) :
    a ≤ param a b ∧ param a b ≤ 2 * a := by
  have hd : 0 < a - b := by linarith
  exact ⟨(le_div_iff₀ hd).mpr (by nlinarith [mul_nonneg ha.le (by linarith : 0 ≤ 2 * b - a)]),
    (div_le_iff₀ hd).mpr (by nlinarith [mul_nonneg ha.le (by linarith : 0 ≤ 2 * a - 3 * b)])⟩

private theorem param_step {a b : ℝ} (ha : 10000 ≤ a) (hb : 52 * a ≤ 100 * b)
    (hc : 100 * (b + 1) ≤ 53 * a) :
    4 + 1 / 4 ≤ param a (b + 1) - param a b ∧ param a (b + 1) - param a b ≤ 4 + 3 / 4 := by
  rw [param_sub a b (b + 1) (by linarith) (by linarith)]
  have d : 0 < (a - (b + 1)) * (a - b) := mul_pos (by linarith) (by linarith)
  have hupper : (a - (b + 1)) * (a - b) ≤ (48 * a / 100) * (48 * a / 100) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hlower : (47 * a / 100) * (47 * a / 100) ≤ (a - (b + 1)) * (a - b) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  constructor
  · apply (le_div_iff₀ d).mpr
    nlinarith [sq_nonneg a]
  · apply (div_le_iff₀ d).mpr
    nlinarith [sq_nonneg a]

private theorem frac_pair {x y : ℝ} (h : 4 + 1 / 4 ≤ y - x) (h' : y - x ≤ 4 + 3 / 4) :
    1 / 4 ≤ x - (⌊x⌋ : ℤ) ∨ 1 / 4 ≤ y - (⌊y⌋ : ℤ) := by
  by_contra! hbad
  have h₁ : ((⌊x⌋ + 4 : ℤ) : ℝ) < ⌊y⌋ := by push_cast; linarith [Int.floor_le x]
  have h₂ : ((⌊y⌋ : ℤ) : ℝ) < ((⌊x⌋ + 5 : ℤ) : ℝ) := by push_cast; linarith [Int.floor_le y]
  have := (Int.cast_lt.mp h₁ : ⌊x⌋ + 4 < ⌊y⌋)
  have := (Int.cast_lt.mp h₂ : ⌊y⌋ < ⌊x⌋ + 5)
  omega

private theorem param_competitor {i b : ℝ} (hi : 0 < i) (hb : 0 < b) (_h : b < i * (i + 1)) :
    1 / i + 1 / param (i * (i + 1)) b = 1 / (i + 1) + 1 / b := by
  unfold param
  field_simp [show i + 1 ≠ 0 by linarith, sub_ne_zero.mpr _h.ne']
  ring

/-- A pair of nearby second denominators supplies a reciprocal residual with a large
fractional part, an explicit cardinality - free version of the paired estimate in §2. -/
private theorem good_pair {i l : ℕ} (hi : 1000 ≤ i)
    (hl : 26 * (i * (i + 1)) ≤ 100 * l) (hr : 100 * (2 * l + 2) ≤ 53 * (i * (i + 1))) :
    ∃ b : ℕ, (b = 2 * l ∨ b = 2 * l + 1) ∧
      1 / 4 ≤ param (i * (i + 1)) b - (⌊param (i * (i + 1)) b⌋ : ℤ) := by
  let a := (i : ℝ) * ((i : ℝ) + 1)
  have hi' : (1000 : ℝ) ≤ i := by exact_mod_cast hi
  have hl' : 26 * a ≤ 100 * (l : ℝ) := by dsimp [a]; exact_mod_cast hl
  have hr' : 100 * (2 * (l : ℝ) + 2) ≤ 53 * a := by dsimp [a]; exact_mod_cast hr
  have ha : 10000 ≤ a := by dsimp [a]; nlinarith
  obtain ⟨h₁, h₂⟩ := param_step (a := a) (b := 2 * (l : ℝ)) ha (by linarith) (by linarith)
  rcases frac_pair h₁ h₂ with h | h
  · exact ⟨2 * l, Or.inl rfl, by push_cast; exact h⟩
  · exact ⟨2 * l + 1, Or.inr rfl, by push_cast; exact h⟩

private def goodTwo (i : ℕ) (y : ℝ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ 1 / (i : ℝ) + 1 / j < y ∧
    ∀ a b : ℕ, i < a → a < b → 1 / (a : ℝ) + 1 / b < y →
      1 / (a : ℝ) + 1 / b ≤ 1 / (i : ℝ) + 1 / j

private theorem gap_to_floor {a x : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) (hx' : x ≤ 2 * a)
    (hf : 1 / 4 ≤ x - (⌊x⌋ : ℤ)) : 1 / x + 1 / (20 * a ^ 2) ≤ 1 / (⌊x⌋ : ℤ) := by
  have hF : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hp : (0 : ℝ) < ⌊x⌋ := by exact_mod_cast (show (0 : ℤ) < ⌊x⌋ by omega)
  have hprod : x * (⌊x⌋ : ℤ) ≤ (2 * a) * (2 * a) :=
    mul_le_mul hx' ((Int.floor_le x).trans hx') hp.le (by linarith)
  have hf' : 5 * a ^ 2 ≤ (x - (⌊x⌋ : ℤ)) * (20 * a ^ 2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ x - (⌊x⌋ : ℤ) - 1 / 4) (sq_nonneg a)]
  have hxpos : 0 < x := by linarith
  have hapos : 0 < a := by linarith
  field_simp
  nlinarith

private theorem local_failure {i b : ℕ} (hi : 1000 ≤ i) (hib : i + 1 < b)
    (ha : (i : ℝ) * (i + 1) ≤ 2 * b) (hb : 3 * (b : ℝ) ≤ 2 * ((i : ℝ) * (i + 1)))
    (hf : 1 / 4 ≤ param (i * (i + 1)) b - (⌊param (i * (i + 1)) b⌋ : ℤ)) :
    ∀ y ∈ Ioc (1 / ((i : ℝ) + 1) + 1 / b)
        (1 / ((i : ℝ) + 1) + 1 / b + 1 / (20 * ((i : ℝ) * (i + 1)) ^ 2)),
      y ∈ Ioc (1 / (i : ℝ)) (1 / ((i : ℝ) - 1)) ∧ ¬ goodTwo i y := by
  let a : ℝ := (i : ℝ) * (i + 1)
  let x := param a b
  have hi' : (1000 : ℝ) ≤ i := by exact_mod_cast hi
  have hai : (i : ℝ) ≤ a := by dsimp [a]; nlinarith
  have hia : 1 ≤ a := by linarith
  have hba : (b : ℝ) < a := by change 3 * (b : ℝ) ≤ 2 * a at hb; linarith
  have bp : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨hx, hx'⟩ := param_bounds (show 0<a by linarith) ha hb
  change a ≤ x at hx
  change x ≤ 2 * a at hx'
  have comp : 1 / ((i : ℝ) + 1) + 1 / b = 1 / (i : ℝ) + 1 / x :=
    (param_competitor (by linarith) bp hba).symm
  have ht := gap_to_floor hia hx hx' hf
  have hxpos : 0 < x := by linarith
  have hFloor : (i : ℝ) * ((i : ℝ) - 1) ≤ (⌊x⌋ : ℤ) := by
    have h := Int.lt_floor_add_one x
    dsimp [a] at hai hx
    linarith
  have hip : 0 < (i : ℝ) * ((i : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  intro y hy
  rw [comp] at hy
  have hyL := hy.1
  have hyU : y ≤ 1 / (i : ℝ) + 1 / (⌊x⌋ : ℤ) := by linarith [hy.2]
  constructor
  · constructor
    · linarith [one_div_pos.mpr hxpos]
    · calc y ≤ 1 / (i : ℝ) + 1 / (⌊x⌋ : ℤ) := hyU
           _ ≤ 1 / (i : ℝ) + 1 / ((i : ℝ) * (i - 1)) := by gcongr
           _ = 1 / ((i : ℝ) - 1) := by field_simp [show (i : ℝ) - 1 ≠ 0 by linarith]; ring
  · rintro ⟨j, hj, hj', hall⟩
    have hjp : (0 : ℝ) < j := by exact_mod_cast hj
    have hFp : (0 : ℝ) < ⌊x⌋ := hip.trans_le hFloor
    have hfj : (⌊x⌋ : ℤ) < (j : ℤ) := by
      have : 1 / (j : ℝ) < 1 / (⌊x⌋ : ℤ) := by linarith
      exact_mod_cast ((one_div_lt_one_div hjp hFp).mp this)
    have hxj : x < (j : ℝ) := Int.floor_lt.mp hfj
    have H := hall (i + 1) b (by omega) hib (by push_cast; rwa [comp])
    push_cast at H
    rw [comp] at H
    linarith [(one_div_lt_one_div hjp hxpos).mpr hxj]

private noncomputable def cell (i : ℕ) := Ioc (1 / (i : ℝ)) (1 / ((i : ℝ) - 1))

-- A deliberately coarse constant lets us use a fixed length for all the holes.
private theorem holes (i : ℕ) (hi : 1000 ≤ i) (s : ℝ) : ∃ H : Set ℝ,
    MeasurableSet H ∧ (∀ y ∈ H, y - s ∈ cell i ∧ ¬ goodTwo i (y - s)) ∧
    ENNReal.ofReal (1 / (40000 * ((i : ℝ) * (i + 1)))) ≤ volume H := by
  classical
  let A := i * (i + 1)
  let a := (i : ℝ) * (i + 1)
  have eA : (A : ℝ) = a := by simp [A, a]
  have hA : 1000000 ≤ A := by dsimp [A]; nlinarith
  have hp : (0 : ℝ) < a := by rw [← eA]; positivity
  let n := A / 1000
  let L := fun e : Fin n => 26 * A / 100 + 1 + e.val
  have hL (e : Fin n) : 26 * A ≤ 100 * L e ∧ 100 * (2 * L e + 2) ≤ 53 * A := by
    have he := e.isLt
    dsimp [L, n] at *
    omega
  choose b hb hf using fun e : Fin n => good_pair (i := i) hi (hL e).1 (hL e).2
  have window (e : Fin n) : i + 1 < b e ∧ a ≤ 2 * (b e : ℝ) ∧ 3 * (b e : ℝ) ≤ 2 * a := by
    have hl := hL e
    have big : 100 * (i + 2) ≤ 26 * A := by dsimp [A]; nlinarith
    have hb' := hb e
    have t : i + 1 < b e ∧ A ≤ 2 * b e ∧ 3 * b e ≤ 2 * A := by omega
    rw [← eA]; exact_mod_cast t
  let q := fun e : Fin n => 1 / ((i : ℝ) + 1) + 1 / (b e : ℝ)
  let h := 1 / (20 * a ^ 2)
  let J := fun e : Fin n => Ioc (s + q e) (s + q e + h)
  have hsep {u v : Fin n} (huv : u < v) : q v + h ≤ q u := by
    have hLlt : L u < L v := by dsimp [L]; exact Nat.add_lt_add_left huv _
    have hb' : b u < b v := by have := hb u; have := hb v; omega
    have H1 : (0 : ℝ) < b u := by exact_mod_cast (by have := (window u).1; omega : 0 < b u)
    have H2 : (0 : ℝ) < b v := by exact_mod_cast (by omega : 0 < b v)
    have H3 : (b u : ℝ) + 1 ≤ b v := by exact_mod_cast hb'
    have H4 : (b u : ℝ) * b v ≤ a * a := mul_le_mul (by linarith [(window u).2.2])
      (by linarith [(window v).2.2]) H2.le hp.le
    have aux : 1 / (b v : ℝ) + h ≤ 1 / (b u : ℝ) := by
      dsimp [h]; field_simp
      nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ (b v : ℝ) - b u - 1 by linarith)]
    dsimp [q]; linarith
  have hd : Pairwise (Function.onFun Disjoint J) := by
    intro u v hne
    rcases lt_or_gt_of_ne hne with hv | hv
    · exact Set.disjoint_left.mpr fun _ h₁ h₂ => by
        have := hsep hv; have := h₁.1; have := h₂.2; linarith
    · exact Set.disjoint_left.mpr fun _ h₁ h₂ => by
        have := hsep hv; have := h₂.1; have := h₁.2; linarith
  refine ⟨⋃ e, J e, MeasurableSet.iUnion (fun _ => measurableSet_Ioc), ?_, ?_⟩
  · rintro y ⟨_, ⟨e, rfl⟩, hy⟩
    obtain ⟨h₁, h₂, h₃⟩ := window e
    apply local_failure hi h₁ h₂ h₃ (hf e)
    change y - s ∈ Ioc (q e) (q e + h)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · have hj (e : Fin n) : volume (J e) = ENNReal.ofReal h := by
      simp [J, Real.volume_Ioc]
    rw [measure_iUnion hd (fun _ => measurableSet_Ioc)]
    simp only [hj, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    apply ENNReal.ofReal_le_ofReal
    have hc : A ≤ 2000 * n := by dsimp [n]; omega
    have hc' : a ≤ 2000 * (n : ℝ) := by rw [← eA]; exact_mod_cast hc
    change 1 / (40000 * a) ≤ (n : ℝ) * (1 / (20 * a ^ 2))
    field_simp
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hc')]

open Filter Metric
open scoped Topology

private noncomputable def pref (d : ℕ → ℕ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1 / (d k : ℝ)

private noncomputable def leftEnd (s : ℝ) (d : ℕ → ℕ) (n : ℕ) := s + pref d n + 1 / (d n : ℝ)
private noncomputable def rightEnd (s : ℝ) (d : ℕ → ℕ) (n : ℕ) :=
  s + pref d n + 1 / ((d n : ℝ) - 1)

private structure Chain (s x : ℝ) (d : ℕ → ℕ) : Prop where
  large : ∀ n, 1000 ≤ d n
  mono : StrictMono d
  growth : ∀ n, d n * (d n - 1) < d (n + 1)
  digit : ∀ n, x ∈ Ioc (leftEnd s d n) (rightEnd s d n)
  best : ∀ n, goodTwo (d n) (x - (s + pref d n))

private def chainSet (s : ℝ) : Set ℝ := {x | ∃ d, Chain s x d}

private theorem nest {s x d} (h : Chain s x d) (n : ℕ) :
    Ioc (leftEnd s d (n + 1)) (rightEnd s d (n + 1)) ⊆ Ioc (leftEnd s d n) (rightEnd s d n) := by
  have h₀ : 1 ≤ d n := (by have := h.large n; omega)
  have h₁ : 1 ≤ d (n + 1) := (by have := h.large (n + 1); omega)
  have hp : 1 < (d n : ℝ) := by exact_mod_cast (by have := h.large n; omega : 1 < d n)
  have hg : (d n : ℝ) * ((d n : ℝ) - 1) ≤ (d (n + 1) : ℝ) - 1 := by
    have H : d n * (d n - 1) ≤ d (n + 1) - 1 := by have := h.growth n; omega
    exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_sub h₀, Nat.cast_sub h₁, Nat.cast_one]
      using (Nat.cast_le (α := ℝ)).mpr H : (d n : ℝ) * ((d n : ℝ) - 1) ≤ (d (n + 1) : ℝ) - 1)
  apply Set.Ioc_subset_Ioc
  · simp only [leftEnd, pref, Finset.sum_range_succ]
    linarith [one_div_nonneg.mpr (Nat.cast_nonneg (d (n + 1)) : (0 : ℝ) ≤ d (n + 1))]
  · have hsub := one_div_le_one_div_of_le (mul_pos (by linarith : 0 < (d n : ℝ)) (by linarith)) hg
    have he : 1 / (d n : ℝ) + 1 / ((d n : ℝ) * ((d n : ℝ) - 1)) = 1 / ((d n : ℝ) - 1) := by
      field_simp [show (d n : ℝ) ≠ 0 by linarith, show (d n : ℝ) - 1 ≠ 0 by linarith]; ring
    simp only [rightEnd, pref, Finset.sum_range_succ]; linarith

private theorem digit_unique {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) {z : ℝ}
    (h : z ∈ cell i) (h' : z ∈ cell j) : i = j := by
  have aux {u v : ℕ} (hu : 2 ≤ u) (huv : u < v) : 1 / ((v : ℝ) - 1) ≤ 1 / (u : ℝ) := by
    have e : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast huv
    exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < u)) (by linarith)
  rcases lt_trichotomy i j with H|H|H
  · exact False.elim ((not_lt_of_ge (aux hi H)) (h'.2.trans_lt' h.1))
  · exact H
  · exact False.elim ((not_lt_of_ge (aux hj H)) (h.2.trans_lt' h'.1))

private theorem shared {s x y d e} (h : Chain s x d) (h' : Chain s y e) (n : ℕ)
    (hy : y ∈ Ioc (leftEnd s d n) (rightEnd s d n)) : ∀ k ≤ n, d k = e k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    apply digit_unique ((by have := h.large 0; omega)) ((by have := h'.large 0; omega))
      (z := y - s)
    · simpa [cell, leftEnd, rightEnd, pref, Set.mem_Ioc, lt_sub_iff_add_lt,
        sub_le_iff_le_add, add_comm] using hy
    · simpa [cell, leftEnd, rightEnd, pref, Set.mem_Ioc, lt_sub_iff_add_lt,
        sub_le_iff_le_add, add_comm] using h'.digit 0
  | succ n ih =>
    have hprev := ih (nest h n hy)
    have he : pref d (n + 1) = pref e (n + 1) :=
      Finset.sum_congr rfl fun k hk => by rw [hprev k (by have := Finset.mem_range.mp hk; omega)]
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hk|rfl
    · exact hprev k (by omega)
    apply digit_unique (by have := h.large (n + 1); omega) (by have := h'.large (n + 1); omega)
      (z := y - (s + pref d (n + 1)))
    · exact ⟨by have := hy.1; unfold leftEnd at this; linarith,
        by have := hy.2; unfold rightEnd at this; linarith⟩
    · rw [he]; exact ⟨by have := (h'.digit (n + 1)).1; unfold leftEnd at this; linarith,
        by have := (h'.digit (n + 1)).2; unfold rightEnd at this; linarith⟩

private theorem chainSet_null (s : ℝ) : volume (chainSet s) = 0 := by
  classical
  let E := chainSet s
  by_contra hne
  obtain ⟨x, hx, hden⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume E 1)
  obtain ⟨d, hd⟩ := hx
  let L := leftEnd s d
  let R := rightEnd s d
  let r := fun n => (R n - L n) / 2
  let w := fun n => (R n + L n) / 2
  have hp (n) : 1 < (d n : ℝ) := by exact_mod_cast (by have := hd.large n; omega : 1 < d n)
  have hr (n) : 0 < r n := by have := hd.digit n; dsimp [r, L, R]; linarith [this.1, this.2]
  have len (n) : (R n - L n) = 1 / ((d n : ℝ) * ((d n : ℝ) - 1)) := by
    dsimp [L, R, leftEnd, rightEnd]; field_simp [show (d n : ℝ) ≠ 0 by linarith [hp n],
      show (d n : ℝ) - 1 ≠ 0 by linarith [hp n]]; ring
  have hrad : Tendsto r atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall hr⟩
    have ht : Tendsto (fun n => 1 / ((d n : ℝ) - 1)) atTop (𝓝 0) := by
      simp_rw [one_div]; apply tendsto_inv_atTop_zero.comp
      apply Filter.tendsto_atTop.mpr
      intro a
      have hh : Tendsto (fun n => (d n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hd.mono.tendsto_atTop
      filter_upwards [hh.eventually_ge_atTop (a + 1)] with n hn using by dsimp at *; linarith
    apply squeeze_zero (fun n => (hr n).le) _ ht
    intro n; dsimp [r, L, R, leftEnd, rightEnd]
    have := one_div_pos.mpr (by linarith [hp n] : 0 < (d n : ℝ) - 1)
    have := one_div_pos.mpr (by linarith [hp n] : 0 < (d n : ℝ))
    linarith
  have ball (n) : closedBall (w n) (r n) = Icc (L n) (R n) := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> dsimp [w, r] <;> ring
  have hdens := hden w r hrad (.of_forall fun n => by
    rw [one_mul, ball]; exact ⟨(hd.digit n).1.le, (hd.digit n).2⟩)
  simp_rw [ball] at hdens
  have bound (n) : volume (E ∩ Icc (L n) (R n)) / volume (Icc (L n) (R n)) ≤
      ENNReal.ofReal (199999 / 200000) := by
    obtain ⟨H, hm, hprop, hsize⟩ := holes (d n) (hd.large n) (s + pref d n)
    have Hsub : H ⊆ Ioc (L n) (R n) := fun y hy => by
      obtain ⟨ha, hb⟩ := (hprop y hy).1
      exact ⟨by dsimp [L, leftEnd]; linarith, by dsimp [R, rightEnd]; linarith⟩
    have hdis : Disjoint (E ∩ Icc (L n) (R n)) H := by
      apply Set.disjoint_left.mpr; rintro y ⟨⟨e, he⟩, _⟩ hy
      have eqs := shared hd he n (Hsub hy)
      have p : pref d n = pref e n := Finset.sum_congr rfl fun k hk => by
        rw [eqs k (by have := Finset.mem_range.mp hk; omega)]
      exact (hprop y hy).2 (by rw [eqs n le_rfl, p]; exact he.best n)
    have hrl : L n < R n := (hd.digit n).1.trans_le (hd.digit n).2
    have hdp : (0 : ℝ) < d n := by linarith [hp n]
    have hvol : volume (Icc (L n) (R n)) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hs := measure_ne_top_of_subset (Hsub.trans Ioc_subset_Icc_self) hvol
    have ht := measure_ne_top_of_subset (inter_subset_right (s := E)) hvol
    have hmass := measureReal_mono (μ := volume)
      (Set.union_subset (inter_subset_right (s := E)) (Hsub.trans Ioc_subset_Icc_self)) hvol
    rw [measureReal_union hdis hm ht hs,
      Real.volume_real_Icc_of_le (by linarith [hr n] : L n ≤ R n)] at hmass
    have hpos : 0 < 1 / (40000 * ((d n : ℝ) * (d n + 1))) := by positivity
    have hhole := ENNReal.toReal_mono hs hsize
    rw [ENNReal.toReal_ofReal hpos.le] at hhole
    change _ ≤ volume.real H at hhole
    have hfrac : (R n - L n) / 200000 ≤ 1 / (40000 * ((d n : ℝ) * (d n + 1))) := by
      rw [len]; have hai := hp n; have hb : (1000 : ℝ) ≤ d n := by exact_mod_cast hd.large n
      field_simp [show 0 < (d n : ℝ) - 1 by linarith]; nlinarith
    rw [← ofReal_measureReal ht, Real.volume_Icc, ← ENNReal.ofReal_div_of_pos (by linarith [hr n])]
    apply ENNReal.ofReal_le_ofReal; apply (div_le_iff₀ (by linarith [hr n])).mpr; linarith
  have hbad := le_of_tendsto hdens (.of_forall bound)
  norm_num at hbad


private def initial (m : ℕ → ℕ) (n : ℕ) := (Finset.range n).image m

private lemma initial_card {m : ℕ → ℕ} (h : StrictMono m) (n : ℕ) : (initial m n).card = n := by
  rw [initial, Finset.card_image_of_injective _ h.injective, Finset.card_range]

private lemma initial_sum {m : ℕ → ℕ} (h : StrictMono m) (n : ℕ) :
    unitFractionSum (initial m n) = pref m n := by
  unfold unitFractionSum initial pref
  rw [Finset.sum_image h.injective.injOn]

private lemma initial_omit {m : ℕ → ℕ} {n a : ℕ} (h : ∀ i < n, m i < a) : a ∉ initial m n := by
  rintro ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  exact (h _ (Finset.mem_range.mp hi)).false

private lemma best_single {m : ℕ → ℕ} {x : ℝ} {n a : ℕ} (hm : StrictMono m) (h0 : 0 < m 0)
    (h : IsBestUnderapprox x (n + 1) (pref m (n + 1))) (ha : ∀ i < n, m i < a)
    (hp : 0 < a) (hlt : pref m n + 1 / (a : ℝ) < x) : m n ≤ a := by
  have hnot := initial_omit ha
  have hne : 0 ∉ initial m n := by
    rintro he; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    exact (h0.trans_le (hm.monotone (Nat.zero_le i))).ne' hi
  have he : unitFractionSum (insert a (initial m n)) = 1 / (a : ℝ) + pref m n := by
    rw [unitFractionSum, Finset.sum_insert hnot, ← initial_sum hm]; rfl
  have hle := h.2.2 (insert a (initial m n)) (by
    rw [Finset.card_insert_of_notMem hnot, initial_card hm])
    (by simp [hp.ne, hne]) (by rw [he]; linarith)
  simp only [he, pref, Finset.sum_range_succ] at hle
  change 1 / (a : ℝ) + pref m n ≤ pref m n + 1 / (m n : ℝ) at hle
  exact_mod_cast le_of_one_div_le_one_div (by exact_mod_cast hp : (0 : ℝ)<a)
    (by linarith : 1 / (a : ℝ) ≤ 1 / (m n : ℝ))

private lemma best_double {m : ℕ → ℕ} {x : ℝ} {n : ℕ} (hm : StrictMono m) (h0 : 0 < m 0)
    (h : IsBestUnderapprox x (n + 2) (pref m (n + 2))) : goodTwo (m n) (x - pref m n) := by
  have hval : pref m (n + 2) = pref m n + 1 / (m n : ℝ) + 1 / (m (n + 1) : ℝ) := by
    simp only [pref, Finset.sum_range_succ]
  refine ⟨m (n + 1), h0.trans_le (hm.monotone (Nat.zero_le _)), by linarith [h.2.1], ?_⟩
  intro a b ha hab hlt
  have ha' := initial_omit (m := m) (n := n) (fun i hi ↦ (hm hi).trans ha)
  have hb' := initial_omit (m := m) (n := n) (fun i hi ↦ ((hm hi).trans ha).trans hab)
  have hba : b ∉ insert a (initial m n) := by simp [hab.ne', hb']
  have hne : 0 ∉ initial m n := by
    rintro he; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    exact (h0.trans_le (hm.monotone (Nat.zero_le i))).ne' hi
  have he : unitFractionSum (insert b (insert a (initial m n))) =
      1 / (b : ℝ) + (1 / (a : ℝ) + pref m n) := by
    rw [unitFractionSum, Finset.sum_insert hba, Finset.sum_insert ha', ← initial_sum hm]; rfl
  have hle := h.2.2 (insert b (insert a (initial m n))) (by
    rw [Finset.card_insert_of_notMem hba, Finset.card_insert_of_notMem ha', initial_card hm])
    (by simp [hne, (Nat.zero_lt_of_lt ha).ne, (Nat.zero_lt_of_lt hab).ne]) (by rw [he]; linarith)
  rw [he, hval] at hle
  linarith

private theorem into_chain {x : ℝ} (hx : HasEventuallyGreedyBestUnderapprox x) :
    ∃ s : ℚ, x ∈ chainSet (s : ℝ) := by
  obtain ⟨m, hm, h0, N, H⟩ := hx
  change ∀ n ≥ N, IsBestUnderapprox x n (pref m n) at H
  have hsum : Summable (fun i ↦ 1 / (m i : ℝ)) := by
    apply summable_of_sum_range_le (c := x) (fun _ ↦ by positivity)
    intro n
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_max_left n N))
      (fun _ _ _ ↦ by positivity)).trans (H _ (Nat.le_max_right n N)).2.1.le
  obtain ⟨b, hb, gap⟩ : ∃ b ≥ max N 1000, m b + 1 < m (b + 1) := by
    by_contra! hn
    let B := max N 1000
    have he (i : ℕ) : m (B + i) = m B + i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h₁ := hn (B + i) (Nat.le_add_right ..)
        have h₂ := hm (Nat.lt_succ_self (B + i))
        change m (B + i) < m ((B + i) + 1) at h₂
        change m ((B + i) + 1) = _
        omega
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff (k := m B)).mp
    apply ((summable_nat_add_iff (k := B)).mpr hsum).congr
    exact fun i ↦ by simp only [add_comm i B, he, Nat.add_comm i (m B)]
  let k := b + 1
  have hN : N ≤ k := by dsimp [k]; omega
  have hlarge (n : ℕ) : 1000 ≤ m (k + n) := by have := hm.id_le (k + n); dsimp [k] at *; omega
  have bounds (n : ℕ) (hgap : m (b + n) + 1 < m (k + n)) :
      x ∈ Ioc (pref m (k + n) + 1 / (m (k + n) : ℝ)) (pref m (k + n) + 1 / ((m (k + n) : ℝ) - 1)) ∧
      m (k + n) * (m (k + n) - 1) < m (k + (n + 1)) := by
    let l := k + n
    have hi := hlarge n
    change 1000 ≤ m l at hi
    have hi' : 1 < (m l : ℝ) := by exact_mod_cast (by omega : 1 < m l)
    have hl₁ := H (l + 1) (by dsimp [l]; omega)
    have hl₂ := H (l + 2) (by dsimp [l]; omega)
    have hlo := hl₁.2.1
    simp only [pref, Finset.sum_range_succ] at hlo
    change pref m l + 1 / (m l : ℝ) < x at hlo
    have hup : x ≤ pref m l + 1 / ((m l : ℝ) - 1) := by
      by_contra! hf
      have he := best_single hm h0 hl₁ (a := m l - 1) (by
        intro i hil
        have : i ≤ b + n := by dsimp [l, k] at hil; omega
        have := hm.monotone this
        change m (b + n) + 1 < m l at hgap
        omega) (by omega) (by simpa [Nat.cast_sub (by omega : 1 ≤ m l)] using hf)
      omega
    have hh := hl₂.2.1
    simp only [pref, Finset.sum_range_succ] at hh
    change pref m l + 1 / (m l : ℝ) + 1 / (m (l + 1) : ℝ) < x at hh
    have hid : 1 / ((m l : ℝ) - 1) - 1 / (m l : ℝ) = 1 / ((m l : ℝ) * ((m l : ℝ) - 1)) := by
      field_simp [show (m l : ℝ) ≠ 0 by linarith, show (m l : ℝ) - 1 ≠ 0 by linarith]; ring
    have hg := lt_of_one_div_lt_one_div
      (by exact_mod_cast h0.trans_le (hm.monotone (Nat.zero_le (l + 1))) : (0 : ℝ)<m (l + 1))
      (by linarith : 1 / (m (l + 1) : ℝ) < 1 / ((m l : ℝ) * ((m l : ℝ) - 1)))
    refine ⟨⟨hlo, hup⟩, ?_⟩
    exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m l), Nat.cast_one]
      using hg : ((m l * (m l - 1) : ℕ) : ℝ) < (m (l + 1) : ℝ))
  have gap' (n : ℕ) : m (b + n) + 1 < m (k + n) := by
    induction n with
    | zero => simpa [k] using gap
    | succ n ih =>
      have hg := (bounds n ih).2
      have hl := hlarge n
      have hmul := Nat.mul_le_mul_left (m (k + n)) (show 2 ≤ m (k + n) - 1 by omega)
      have he : b + (n + 1) = k + n := by dsimp [k]; omega
      rw [he]; omega
  let d := fun i ↦ m (k + i)
  let s : ℚ := ∑ i ∈ Finset.range k, 1 / (m i : ℚ)
  have hs : (s : ℝ) = pref m k := by simp [s, pref]
  have he (n : ℕ) : pref m (k + n) = (s : ℝ) + pref d n := by rw [hs]; exact Finset.sum_range_add ..
  refine ⟨s, d, hlarge, fun _ _ hij ↦ hm (Nat.add_lt_add_left hij k),
    fun n ↦ (bounds n (gap' n)).2, ?_, ?_⟩
  · intro n
    simpa only [leftEnd, rightEnd,← he] using (bounds n (gap' n)).1
  · intro n
    rw [← he]; exact best_double hm h0 (H _ (by omega))

/--
Resolved false: Kovač proved (Theorem 1) that the set of `x > 0` with eventually greedy best
Egyptian underapproximations has Lebesgue measure zero; so it does not have positive measure, and
almost every `x` fails the property. erdosproblems.com/206 lists the problem as disproved.

Source: T. F. Bloom, Erdős Problems, Problem #206, https://www.erdosproblems.com/206 (status DISPROVED
(LEAN)); resolution: V. Kovač, On eventually greedy best underapproximations by Egyptian fractions,
J. Number Theory 268 (2025), 39-48, arXiv:2406.07218, Theorem 1: the set of positive reals with
eventually greedy best Egyptian underapproximations has Lebesgue measure zero,
https://doi.org/10.1016/j.jnt.2024.09.004.
-/
public theorem eventuallyGreedyOnPositiveMeasure_refuted :
    ¬ eventuallyGreedyOnPositiveMeasure := by
  apply Filter.not_frequently.mpr
  apply ae_restrict_of_ae
  apply ae_iff.mpr
  apply measure_mono_null (t := ⋃ s : ℚ, chainSet (s:ℝ)) _
    (measure_iUnion_null (fun s : ℚ ↦ chainSet_null (s:ℝ)))
  intro x hx
  obtain ⟨s,hs⟩ := into_chain (not_not.mp hx)
  exact Set.mem_iUnion.mpr ⟨s,hs⟩

end
end MathlibExt.NumberTheory.EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted
