/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DeathBirthMoran
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.DeriveFintype

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic absorption time of the Moran process on the double star

The double-star model and its absorption-time equations use Birth-death updating.
The lower bound compares every solution, for `k ≥ 1` and `r > 1`, with a potential
whose internal-star drift vanishes and whose bridge drift is bounded.

Sources: Leslie Ann Goldberg, John Lapinskas and David Richerby, *Phase Transitions
of the Moran Process and Algorithmic Consequences*, arXiv:1804.02293, Theorem 44
(Section 5), https://doi.org/10.48550/arXiv.1804.02293. Published version: Random
Structures & Algorithms 56 (2019) 597–647, https://doi.org/10.1002/rsa.20890.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.DoubleStarAbsorptionWanted

open Finset
open Domains.Biology.Ecology.DeathBirthMoran (fitness replace)

/-- The vertex set of the double star `D_k`: the centres `x₁` (`center1`) and `x₂`
(`center2`), the `k` leaves `L₁` (`leaf1`) joined to `x₁`, and the `k` leaves `L₂`
(`leaf2`) joined to `x₂`. Thus `|V(D_k)| = 2 * k + 2`. -/
inductive DoubleStar (k : ℕ) : Type
  | center1 : DoubleStar k
  | center2 : DoubleStar k
  | leaf1 : Fin k → DoubleStar k
  | leaf2 : Fin k → DoubleStar k
deriving DecidableEq, Fintype

/-- The neighbours of a vertex in `D_k`: each leaf is joined only to its centre, and
each centre is joined to the other centre and to its `k` leaves. -/
def neighbors (k : ℕ) : DoubleStar k → Finset (DoubleStar k)
  | .center1 => {DoubleStar.center2} ∪ univ.image DoubleStar.leaf1
  | .center2 => {DoubleStar.center1} ∪ univ.image DoubleStar.leaf2
  | .leaf1 _ => {DoubleStar.center1}
  | .leaf2 _ => {DoubleStar.center2}

/-- Total fitness `∑ i, fᵢ` of the population when the mutants occupy `S`. -/
def totalFitness (k : ℕ) (r : ℝ) (S : Finset (DoubleStar k)) : ℝ :=
  ∑ i, fitness r S i

/-- `t` solves the **absorption-time equations** of the Moran process (Birth-death
updating) on `D_k` with mutant fitness `r`: `t ∅ = 0` and `t univ = 0` (fixation and
extinction are absorbing, so no further steps are taken), and for every other mutant
set `S`, `t S = 1 + ∑ i, ∑ j ∈ neighbors k i, (fᵢ / ∑ f) * (1 / deg i) * t (replace S i j)`,
where `i` ranges over all vertices (the reproducer is chosen with probability
proportional to fitness) and `j` over the neighbours of `i` (the offspring is placed
on a uniformly random neighbour). -/
def IsAbsorptionTimeFunction (k : ℕ) (r : ℝ) (t : Finset (DoubleStar k) → ℝ) : Prop :=
  t ∅ = 0 ∧ t univ = 0 ∧ ∀ S : Finset (DoubleStar k), S ≠ ∅ → S ≠ univ →
    t S = 1 + ∑ i, ∑ j ∈ neighbors k i,
      fitness r S i / totalFitness k r S * ((neighbors k i).card : ℝ)⁻¹ * t (replace S i j)

private def vertexEquiv (k : ℕ) : DoubleStar k ≃ (Fin k ⊕ Fin k) ⊕ Bool where
  toFun
    | .center1 => .inr false
    | .center2 => .inr true
    | .leaf1 j => .inl (.inl j)
    | .leaf2 j => .inl (.inr j)
  invFun
    | .inr false => .center1
    | .inr true => .center2
    | .inl (.inl j) => .leaf1 j
    | .inl (.inr j) => .leaf2 j
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (j | j) | (_ | _) <;> rfl

private theorem sum_vertices (k : ℕ) (f : DoubleStar k → ℝ) :
    ∑ v, f v = f .center1 + f .center2 + ∑ j, f (.leaf1 j) + ∑ j, f (.leaf2 j) := by
  rw [Fintype.sum_equiv (vertexEquiv k) f (fun v => f ((vertexEquiv k).symm v))
    (fun v => by cases v <;> rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, vertexEquiv, Equiv.coe_fn_symm_mk]
  ring

private theorem card_vertices (k : ℕ) : Fintype.card (DoubleStar k) = 2 * k + 2 := by
  rw [Fintype.card_congr (vertexEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

private def weight (k : ℕ) (a b : ℝ) (side : Bool) : DoubleStar k → ℝ
  | .center1 => if side then 1 else b
  | .center2 => if side then b else 1
  | .leaf1 _ => if side then 1 else a
  | .leaf2 _ => if side then a else 1

private noncomputable def q (k : ℕ) (a b : ℝ) (side : Bool)
    (S : Finset (DoubleStar k)) : ℝ := ∏ v ∈ S, weight k a b side v

private noncomputable def separation (k : ℕ) (a b : ℝ)
    (S : Finset (DoubleStar k)) : ℝ :=
  (1 + a ^ k * b) * (q k a b false S + q k a b true S) -
    2 * q k a b false S * q k a b true S - 2 * a ^ k * b

private theorem weight_bounds (k : ℕ) (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (side : Bool) (v : DoubleStar k) :
    0 < weight k a b side v ∧ weight k a b side v ≤ 1 := by
  cases side <;> cases v <;> simp [weight, ha, ha1.le, hb, hb1.le]

private theorem q_univ (k : ℕ) (a b : ℝ) (side : Bool) :
    q k a b side univ = a ^ k * b := by
  unfold q
  rw [Fintype.prod_equiv (vertexEquiv k) (weight k a b side)
    (fun v => weight k a b side ((vertexEquiv k).symm v)) (fun v => by cases v <;> rfl)]
  cases side <;>
    simp [Fintype.prod_sum_type, vertexEquiv, weight, mul_comm]

private theorem q_bounds (k : ℕ) (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (side : Bool) (S : Finset (DoubleStar k)) :
    a ^ k * b ≤ q k a b side S ∧ q k a b side S ≤ 1 := by
  have hw := weight_bounds k a b ha ha1 hb hb1 side
  have hlo : q k a b side univ ≤ q k a b side S := by
    exact Finset.prod_le_prod_of_subset_of_le_one₀ (subset_univ S)
      (fun v _ => (hw v).1.le) (fun v _ _ => (hw v).2)
  rw [q_univ] at hlo
  exact ⟨hlo, Finset.prod_le_one₀ (fun v _ => (hw v).1.le) (fun v _ => (hw v).2)⟩

private theorem q_replace (k : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (side : Bool) (S : Finset (DoubleStar k)) (i j : DoubleStar k) :
    q k a b side (replace S i j) = q k a b side S *
      (if i ∈ S then (if j ∈ S then 1 else weight k a b side j)
       else (if j ∈ S then (weight k a b side j)⁻¹ else 1)) := by
  have hw : weight k a b side j ≠ 0 := by
    cases side <;> cases j <;> simp [weight, ha.ne', hb.ne']
  unfold q replace
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [hi, hj, insert_eq_of_mem hj]
  · simp [hi, hj, prod_insert, mul_comm]
  · simp only [hi, hj, ite_false, ite_true]
    apply (eq_mul_inv_iff_mul_eq₀ hw).2
    exact prod_erase_mul S (weight k a b side) hj
  · simp [hi, hj]

private def center (k : ℕ) (side : Bool) : DoubleStar k :=
  if side then .center2 else .center1

private def leaf (k : ℕ) (side : Bool) (j : Fin k) : DoubleStar k :=
  if side then .leaf2 j else .leaf1 j

private theorem q_unchanged (k : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (side : Bool) (S : Finset (DoubleStar k)) (i j : DoubleStar k)
    (hj : weight k a b side j = 1) : q k a b side (replace S i j) = q k a b side S := by
  rw [q_replace k a b ha hb, hj]
  split_ifs <;> simp

private theorem separation_diff (k : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (side : Bool) (S : Finset (DoubleStar k)) (i j : DoubleStar k)
    (hj : weight k a b (!side) j = 1) :
    separation k a b (replace S i j) - separation k a b S =
      (1 + a ^ k * b - 2 * q k a b (!side) S) *
        (q k a b side (replace S i j) - q k a b side S) := by
  have he := q_unchanged k a b ha hb (!side) S i j hj
  cases side <;> simp only [Bool.not_false, Bool.not_true] at he ⊢
  · unfold separation
    rw [he]
    ring
  · unfold separation
    rw [he]
    ring

private theorem star_pair (k : ℕ) (r a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h1 : r * (b - 1) + (a⁻¹ - 1) / (k + 1 : ℝ) = 0)
    (h2 : (b⁻¹ - 1) + r * (a - 1) / (k + 1 : ℝ) = 0)
    (side : Bool) (S : Finset (DoubleStar k)) (m : Fin k) :
    fitness r S (leaf k side m) *
        (separation k a b (replace S (leaf k side m) (center k side)) - separation k a b S) +
      fitness r S (center k side) / (k + 1 : ℝ) *
        (separation k a b (replace S (center k side) (leaf k side m)) -
          separation k a b S) = 0 := by
  have hc : weight k a b side (center k side) = b := by cases side <;> rfl
  have hl : weight k a b side (leaf k side m) = a := by cases side <;> rfl
  have hco : weight k a b (!side) (center k side) = 1 := by cases side <;> rfl
  have hlo : weight k a b (!side) (leaf k side m) = 1 := by cases side <;> rfl
  rw [separation_diff k a b ha hb side S _ _ hco,
    separation_diff k a b ha hb side S _ _ hlo,
    q_replace k a b ha hb, q_replace k a b ha hb, hc, hl]
  by_cases hm : leaf k side m ∈ S <;> by_cases hn : center k side ∈ S <;>
    simp only [fitness, hm, hn, ite_true, ite_false]
  · ring
  · linear_combination (1 + a ^ k * b - 2 * q k a b (!side) S) * q k a b side S * h1
  · linear_combination (1 + a ^ k * b - 2 * q k a b (!side) S) * q k a b side S * h2
  · ring

private theorem degree (k : ℕ) (v : DoubleStar k) :
    (neighbors k v).card = match v with
      | .center1 | .center2 => k + 1
      | .leaf1 _ | .leaf2 _ => 1 := by
  cases v <;> simp [neighbors,
    card_image_of_injective univ (fun _ _ h => DoubleStar.leaf1.inj h),
    card_image_of_injective univ (fun _ _ h => DoubleStar.leaf2.inj h)]

private theorem neighbor_sum (k : ℕ) (f : DoubleStar k → DoubleStar k → ℝ) :
    (∑ i, ∑ j ∈ neighbors k i, f i j) =
      f .center1 .center2 + f .center2 .center1 +
        ∑ m, (f (.leaf1 m) .center1 + f .center1 (.leaf1 m)) +
        ∑ m, (f (.leaf2 m) .center2 + f .center2 (.leaf2 m)) := by
  rw [sum_vertices]
  have h1 : Disjoint ({DoubleStar.center2} : Finset (DoubleStar k))
      (univ.image DoubleStar.leaf1) := by
    simp
  have h2 : Disjoint ({DoubleStar.center1} : Finset (DoubleStar k))
      (univ.image DoubleStar.leaf2) := by
    simp
  simp only [neighbors, sum_singleton, sum_union h1, sum_union h2,
    sum_image (fun _ _ _ _ h => DoubleStar.leaf1.inj h),
    sum_image (fun _ _ _ _ h => DoubleStar.leaf2.inj h), sum_add_distrib]
  ring

private theorem fitness_bounds (k : ℕ) (r : ℝ) (hr : 1 < r)
    (S : Finset (DoubleStar k)) :
    (2 * k + 2 : ℝ) ≤ totalFitness k r S ∧
      ∀ v, 0 ≤ fitness r S v ∧ fitness r S v ≤ r := by
  have hf (v : DoubleStar k) : 1 ≤ fitness r S v ∧ fitness r S v ≤ r := by
    unfold fitness
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  refine ⟨?_, fun v => ⟨by linarith [(hf v).1], (hf v).2⟩⟩
  have h := sum_le_sum (fun v (_ : v ∈ (univ : Finset (DoubleStar k))) => (hf v).1)
  simpa [totalFitness, card_vertices, Nat.cast_add, Nat.cast_mul] using h

private theorem transition_sum (k : ℕ) (r : ℝ) (hr : 1 < r)
    (S : Finset (DoubleStar k)) :
    (∑ i, ∑ _j ∈ neighbors k i,
      fitness r S i / totalFitness k r S * ((neighbors k i).card : ℝ)⁻¹) = 1 := by
  have hF : totalFitness k r S ≠ 0 := by
    have h := (fitness_bounds k r hr S).1
    have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hd (i : DoubleStar k) : ((neighbors k i).card : ℝ) ≠ 0 := by
    rw [degree]
    cases i <;> simp only [Nat.cast_add, Nat.cast_one, ne_eq] <;> positivity
  simp_rw [sum_const, nsmul_eq_mul]
  simp only [mul_left_comm ((neighbors k _).card : ℝ), mul_inv_cancel₀ (hd _), mul_one]
  rw [← sum_div]
  exact div_self hF

private theorem transition_const (k : ℕ) (r : ℝ) (hr : 1 < r)
    (S : Finset (DoubleStar k)) (x : ℝ) :
    (∑ i, ∑ _j ∈ neighbors k i,
      fitness r S i / totalFitness k r S * ((neighbors k i).card : ℝ)⁻¹ * x) = x := by
  calc
    _ = (∑ i, ∑ _j ∈ neighbors k i,
        fitness r S i / totalFitness k r S * ((neighbors k i).card : ℝ)⁻¹) * x := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [sum_mul]
    _ = x := by rw [transition_sum k r hr S, one_mul]

private theorem weight_parameters (k : ℕ) (r : ℝ) (hr : 1 < r) :
    let a := (k + 1 + r) / (r * ((k + 1) * r + 1))
    let b := ((k + 1) * r + 1) / (r * (k + 1 + r))
    0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      r * (b - 1) + (a⁻¹ - 1) / (k + 1 : ℝ) = 0 ∧
      (b⁻¹ - 1) + r * (a - 1) / (k + 1 : ℝ) = 0 := by
  dsimp
  have hk : 0 < (k + 1 : ℝ) := by positivity
  have hr0 : 0 < r := by linarith
  have hnum : 0 < (k + 1 : ℝ) + r := by positivity
  have hnum' : 0 < (k + 1 : ℝ) * r + 1 := by positivity
  have hsq : 0 < r ^ 2 - 1 := by nlinarith
  refine ⟨by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · apply (div_lt_one (mul_pos hr0 hnum')).2
    nlinarith [mul_pos hk hsq]
  · apply (div_lt_one (mul_pos hr0 hnum)).2
    nlinarith
  · rw [inv_div]
    field_simp
    ring
  · rw [inv_div]
    field_simp
    ring

private theorem separation_nonneg (k : ℕ) (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (S : Finset (DoubleStar k)) :
    0 ≤ separation k a b S := by
  have h1 := q_bounds k a b ha ha1 hb hb1 false S
  have h2 := q_bounds k a b ha ha1 hb hb1 true S
  have hp := mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h2.1)
  have hp' := mul_nonneg (sub_nonneg.mpr h2.2) (sub_nonneg.mpr h1.1)
  unfold separation
  nlinarith

private theorem bridge_delta (k : ℕ) (r a b : ℝ) (hr : 1 < r)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (h2 : (b⁻¹ - 1) + r * (a - 1) / (k + 1 : ℝ) = 0)
    (side : Bool) (S : Finset (DoubleStar k)) :
    |separation k a b (replace S (center k (!side)) (center k side)) - separation k a b S| ≤
      (1 - a ^ k * b) * (r * (1 - a) / (k + 1 : ℝ)) := by
  have he : b⁻¹ - 1 = r * (1 - a) / (k + 1 : ℝ) := by linear_combination h2
  have hB : 0 ≤ b⁻¹ - 1 := by rw [he]; positivity
  have hsmall : 1 - b ≤ b⁻¹ - 1 := by
    have hmul := mul_inv_cancel₀ hb.ne'
    nlinarith [mul_nonneg (sub_nonneg.mpr hb1.le) hB]
  have hq := q_bounds k a b ha ha1 hb hb1 side S
  have hqo := q_bounds k a b ha ha1 hb hb1 (!side) S
  have hq0 : 0 ≤ q k a b side S :=
    (mul_pos (pow_pos ha k) hb).le.trans hq.1
  have hc : weight k a b side (center k side) = b := by cases side <;> rfl
  have hco : weight k a b (!side) (center k side) = 1 := by cases side <;> rfl
  have hcoef : |1 + a ^ k * b - 2 * q k a b (!side) S| ≤ 1 - a ^ k * b := by
    apply abs_le.mpr
    constructor <;> linarith
  have hdelta : |q k a b side (replace S (center k (!side)) (center k side)) - q k a b side S| ≤
      b⁻¹ - 1 := by
    rw [q_replace k a b ha hb, hc]
    by_cases hi : center k (!side) ∈ S <;> by_cases hj : center k side ∈ S <;>
      simp only [hi, hj, ite_true, ite_false, mul_one, sub_self, abs_zero]
    · exact hB
    · apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hb1.le)]
    · apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg hq0 hB]
    · exact hB
  rw [separation_diff k a b ha hb side S _ _ hco, abs_mul]
  calc
    _ ≤ (1 - a ^ k * b) * (b⁻¹ - 1) :=
      mul_le_mul hcoef hdelta (abs_nonneg _) (by linarith [hqo.1, hqo.2])
    _ = _ := by rw [he]

private theorem raw_drift (k : ℕ) (r a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h1 : r * (b - 1) + (a⁻¹ - 1) / (k + 1 : ℝ) = 0)
    (h2 : (b⁻¹ - 1) + r * (a - 1) / (k + 1 : ℝ) = 0)
    (S : Finset (DoubleStar k)) :
    (∑ i, ∑ j ∈ neighbors k i, fitness r S i * ((neighbors k i).card : ℝ)⁻¹ *
      (separation k a b (replace S i j) - separation k a b S)) =
      (fitness r S .center1 *
          (separation k a b (replace S .center1 .center2) - separation k a b S) +
        fitness r S .center2 *
          (separation k a b (replace S .center2 .center1) - separation k a b S)) / (k + 1 : ℝ) := by
  rw [neighbor_sum]
  simp only [degree, Nat.cast_add, Nat.cast_one, inv_one, mul_one]
  have hleaf1 (m : Fin k) := star_pair k r a b ha hb h1 h2 false S m
  have hleaf2 (m : Fin k) := star_pair k r a b ha hb h1 h2 true S m
  simp only [center, leaf, Bool.false_eq_true, ite_false, ite_true] at hleaf1 hleaf2
  simp only [div_eq_mul_inv, mul_assoc] at hleaf1 hleaf2 ⊢
  simp only [hleaf1, hleaf2, sum_const_zero, add_zero]
  ring

private theorem normalized_drift (k : ℕ) (r a b : ℝ) (hr : 1 < r)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (h1 : r * (b - 1) + (a⁻¹ - 1) / (k + 1 : ℝ) = 0)
    (h2 : (b⁻¹ - 1) + r * (a - 1) / (k + 1 : ℝ) = 0)
    (S : Finset (DoubleStar k)) :
    -((1 - a ^ k * b) * r ^ 2 * (1 - a)) / (k + 1 : ℝ) ^ 3 ≤
      ∑ i, ∑ j ∈ neighbors k i, fitness r S i / totalFitness k r S *
        ((neighbors k i).card : ℝ)⁻¹ *
          (separation k a b (replace S i j) - separation k a b S) := by
  let A := 1 - a ^ k * b
  let B := r * (1 - a) / (k + 1 : ℝ)
  let H := A * r ^ 2 * (1 - a)
  let d1 := separation k a b (replace S .center1 .center2) - separation k a b S
  let d2 := separation k a b (replace S .center2 .center1) - separation k a b S
  have hD : 0 < (k + 1 : ℝ) := by positivity
  have hr0 : 0 < r := by linarith
  have hA : 0 ≤ A := by
    have hp := mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le ha1.le : a ^ k ≤ 1) hb.le
    dsimp [A]
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hF := (fitness_bounds k r hr S).1
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hF0 : 0 < totalFitness k r S := by linarith
  have hd1 : - (A * B) ≤ d1 := by
    exact (abs_le.mp (bridge_delta k r a b hr ha ha1 hb hb1 h2 true S)).1
  have hd2 : - (A * B) ≤ d2 := by
    exact (abs_le.mp (bridge_delta k r a b hr ha ha1 hb hb1 h2 false S)).1
  have hf1 := (fitness_bounds k r hr S).2 DoubleStar.center1
  have hf2 := (fitness_bounds k r hr S).2 DoubleStar.center2
  have hbridge : -2 * r * (A * B) ≤ fitness r S .center1 * d1 + fitness r S .center2 * d2 := by
    nlinarith [mul_nonneg hf1.1 (by linarith : 0 ≤ d1 + A * B),
      mul_nonneg hf2.1 (by linarith : 0 ≤ d2 + A * B),
      mul_nonneg (sub_nonneg.mpr hf1.2) (mul_nonneg hA hB),
      mul_nonneg (sub_nonneg.mpr hf2.2) (mul_nonneg hA hB)]
  have hrewrite : (∑ i, ∑ j ∈ neighbors k i, fitness r S i / totalFitness k r S *
        ((neighbors k i).card : ℝ)⁻¹ *
          (separation k a b (replace S i j) - separation k a b S)) =
      (fitness r S .center1 * d1 + fitness r S .center2 * d2) /
        ((k + 1 : ℝ) * totalFitness k r S) := by
    calc
      _ = (∑ i, ∑ j ∈ neighbors k i, fitness r S i * ((neighbors k i).card : ℝ)⁻¹ *
          (separation k a b (replace S i j) - separation k a b S)) / totalFitness k r S := by
        rw [sum_div]
        apply sum_congr rfl
        intro i _
        rw [sum_div]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [raw_drift k r a b ha hb h1 h2]; dsimp [d1, d2]; rw [div_div]
  rw [hrewrite]
  apply (le_div_iff₀ (mul_pos hD hF0)).2
  change -H / (k + 1 : ℝ) ^ 3 * ((k + 1 : ℝ) * totalFitness k r S) ≤ _
  calc
    _ ≤ (-H / (k + 1 : ℝ) ^ 3) * ((k + 1 : ℝ) * (2 * (k + 1 : ℝ))) := by
      apply mul_le_mul_of_nonpos_left _
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH) (pow_nonneg hD.le _))
      apply mul_le_mul_of_nonneg_left _ hD.le
      linarith
    _ = -2 * r * (A * B) := by dsimp [H, B]; field_simp
    _ ≤ _ := hbridge

private theorem comparison (k : ℕ) (r : ℝ) (hr : 1 < r)
    (t u : Finset (DoubleStar k) → ℝ) (ht : IsAbsorptionTimeFunction k r t)
    (hu0 : u ∅ = 0) (huU : u univ = 0)
    (hu : ∀ S, u S ≤ 1 / 2 + ∑ i, ∑ j ∈ neighbors k i,
      fitness r S i / totalFitness k r S * ((neighbors k i).card : ℝ)⁻¹ * u (replace S i j)) :
    ∀ S, u S ≤ t S := by
  obtain ⟨M, _, hmax⟩ := exists_max_image (univ : Finset (Finset (DoubleStar k)))
    (fun S => u S - t S) (by simp)
  have hm (S : Finset (DoubleStar k)) : u S - t S ≤ u M - t M := hmax S (mem_univ S)
  have hle : u M - t M ≤ 0 := by
    by_contra hn
    have hpos : 0 < u M - t M := lt_of_not_ge hn
    have h0 : M ≠ ∅ := by intro he; rw [he, hu0, ht.1] at hpos; linarith
    have hU : M ≠ univ := by intro he; rw [he, huU, ht.2.1] at hpos; linarith
    have hw (i : DoubleStar k) :
        0 ≤ fitness r M i / totalFitness k r M * ((neighbors k i).card : ℝ)⁻¹ := by
      have hf := fitness_bounds k r hr M
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hF : 0 < totalFitness k r M := by linarith [hf.1]
      exact mul_nonneg (div_nonneg (hf.2 i).1 hF.le) (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset (DoubleStar k))) =>
      sum_le_sum (fun j (_ : j ∈ neighbors k i) =>
        mul_le_mul_of_nonneg_left (hm (replace M i j)) (hw i)))
    rw [transition_const k r hr M] at hs
    have h := hu M
    have he := ht.2.2 M h0 hU
    have hsub : (∑ i, ∑ j ∈ neighbors k i,
        fitness r M i / totalFitness k r M * ((neighbors k i).card : ℝ)⁻¹ *
          (u (replace M i j) - t (replace M i j))) =
        (∑ i, ∑ j ∈ neighbors k i,
          fitness r M i / totalFitness k r M * ((neighbors k i).card : ℝ)⁻¹ * u (replace M i j)) -
        (∑ i, ∑ j ∈ neighbors k i,
          fitness r M i / totalFitness k r M * ((neighbors k i).card : ℝ)⁻¹ *
            t (replace M i j)) := by
      simp_rw [mul_sub, sum_sub_distrib]
    rw [hsub] at hs
    linarith
  intro S
  linarith [hm S]

/-- **Cubic absorption time of the Moran process on the double star.** Let `k ≥ 1` and
`r > 1`. For every solution `t` of the absorption-time equations on `D_k`, the expected
absorption time from a single mutant at a uniformly random vertex — the average
`(∑ v, t {v}) / |V(D_k)|` over the starting vertices, where `|V(D_k)| = 2 * k + 2` —
is at least `(r - 1)^2 / (2^5 * r^4) * |V(D_k)|^3`.

Source: Goldberg, Lapinskas and Richerby, arXiv:1804.02293, Theorem 44 (Section 5). -/
public theorem absorption_time_ge (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 1 < r)
    (t : Finset (DoubleStar k) → ℝ) (ht : IsAbsorptionTimeFunction k r t) :
    (∑ v, t {v}) / ((2 * k + 2 : ℕ) : ℝ)
      ≥ (r - 1)^2 / (2^5 * r^4) * ((2 * k + 2 : ℕ) : ℝ)^3
    := by
  let a := ((k : ℝ) + 1 + r) / (r * (((k : ℝ) + 1) * r + 1))
  let b := (((k : ℝ) + 1) * r + 1) / (r * ((k : ℝ) + 1 + r))
  obtain ⟨ha, ha1, hb, hb1, h1, h2⟩ := weight_parameters k r hr
  change 0 < a at ha
  change a < 1 at ha1
  change 0 < b at hb
  change b < 1 at hb1
  change r * (b - 1) + (a⁻¹ - 1) / (k + 1 : ℝ) = 0 at h1
  change (b⁻¹ - 1) + r * (a - 1) / (k + 1 : ℝ) = 0 at h2
  let A := 1 - a ^ k * b
  let H := A * r ^ 2 * (1 - a)
  let C := (k + 1 : ℝ) ^ 3 / (2 * H)
  let u := fun S => C * separation k a b S
  have hr0 : 0 < r := by linarith
  have hD : 0 < (k + 1 : ℝ) := by positivity
  have hA : 0 < A := by
    have hp := mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le ha1.le : a ^ k ≤ 1) hb.le
    dsimp [A]
    linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hu0 : u ∅ = 0 := by
    have he : separation k a b ∅ = 0 := by simp only [separation, q, prod_empty]; ring
    change C * separation k a b ∅ = 0
    rw [he, mul_zero]
  have huU : u univ = 0 := by simp only [u, separation, q_univ]; ring
  have hu (S : Finset (DoubleStar k)) : u S ≤ 1 / 2 +
      ∑ i, ∑ j ∈ neighbors k i, fitness r S i / totalFitness k r S *
        ((neighbors k i).card : ℝ)⁻¹ * u (replace S i j) := by
    have hd := normalized_drift k r a b hr ha ha1 hb hb1 h1 h2 S
    have hc := mul_le_mul_of_nonneg_left hd hC.le
    have he : C * (-H / (k + 1 : ℝ) ^ 3) = -(1 / 2 : ℝ) := by
      dsimp [C]
      field_simp
    change C * (-H / (k + 1 : ℝ) ^ 3) ≤ _ at hc
    rw [he] at hc
    have hl : (∑ i, ∑ j ∈ neighbors k i, fitness r S i / totalFitness k r S *
        ((neighbors k i).card : ℝ)⁻¹ * u (replace S i j)) =
        C * (∑ i, ∑ j ∈ neighbors k i, fitness r S i / totalFitness k r S *
          ((neighbors k i).card : ℝ)⁻¹ * separation k a b (replace S i j)) := by
      simp only [u, mul_left_comm _ C, ← mul_sum]
    have hcst : (∑ i, ∑ j ∈ neighbors k i, fitness r S i / totalFitness k r S *
        ((neighbors k i).card : ℝ)⁻¹ * separation k a b S) = separation k a b S := by
      exact transition_const k r hr S _
    simp_rw [mul_sub, sum_sub_distrib] at hc
    rw [hcst] at hc
    rw [hl]
    dsimp [u]
    linarith
  have hcomp := comparison k r hr t u ht hu0 huU hu
  have hnonneg (S : Finset (DoubleStar k)) : 0 ≤ u S :=
    mul_nonneg hC.le (separation_nonneg k a b ha ha1 hb hb1 S)
  have hleaf (side : Bool) (m : Fin k) : u {leaf k side m} = (k + 1 : ℝ) ^ 3 / (2 * r ^ 2) := by
    have hs : separation k a b {leaf k side m} = A * (1 - a) := by
      cases side <;> simp [separation, q, leaf, weight, A] <;> ring
    change C * separation k a b {leaf k side m} = _
    rw [hs]
    dsimp [C, H]
    field_simp
  have hsum : (k : ℝ) * (k + 1 : ℝ) ^ 3 / r ^ 2 ≤ ∑ v, t {v} := by
    have hs := sum_le_sum (fun v (_ : v ∈ (univ : Finset (DoubleStar k))) => hcomp {v})
    have he : (∑ v, u {v}) = u {DoubleStar.center1} + u {DoubleStar.center2} +
        (k : ℝ) * (k + 1 : ℝ) ^ 3 / r ^ 2 := by
      rw [sum_vertices]
      have hl1 (m : Fin k) : u {DoubleStar.leaf1 m} = (k + 1 : ℝ) ^ 3 / (2 * r ^ 2) := hleaf false m
      have hl2 (m : Fin k) : u {DoubleStar.leaf2 m} = (k + 1 : ℝ) ^ 3 / (2 * r ^ 2) := hleaf true m
      simp_rw [hl1, hl2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [he] at hs
    linarith [hnonneg {DoubleStar.center1}, hnonneg {DoubleStar.center2}]
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hratio : (r - 1) ^ 2 * (k + 1 : ℝ) ≤ 2 * (k : ℝ) * r ^ 2 := by
    calc
      _ ≤ r ^ 2 * (k + 1 : ℝ) := mul_le_mul_of_nonneg_right (by nlinarith) hD.le
      _ ≤ r ^ 2 * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
      _ = _ := by ring
  have hN : 0 < ((2 * k + 2 : ℕ) : ℝ) := by positivity
  apply (le_div_iff₀ hN).2
  calc
    _ = ((r - 1) ^ 2 * (k + 1 : ℝ)) * ((k + 1 : ℝ) ^ 3 / (2 * r ^ 4)) := by
      push_cast
      field_simp
    _ ≤ (2 * (k : ℝ) * r ^ 2) * ((k + 1 : ℝ) ^ 3 / (2 * r ^ 4)) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = (k : ℝ) * (k + 1 : ℝ) ^ 3 / r ^ 2 := by field_simp
    _ ≤ _ := hsum


end WantedExt.Biology.Ecology.DoubleStarAbsorptionWanted
