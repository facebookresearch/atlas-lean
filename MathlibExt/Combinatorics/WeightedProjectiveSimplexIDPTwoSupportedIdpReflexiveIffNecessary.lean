/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


/-!
# IDP reflexive two-supported weighted simplices

The support remainder condition characterizes reflexive weighted simplices with IDP
for two positive, strictly increasing support weights and positive multiplicities.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, Theorem 8.
-/

namespace MetaMathlibExt

private def vertex {n : ℕ} (q : Fin n → ℕ) : Option (Fin n) → Fin n → ℤ
  | none => fun i => -(q i : ℤ)
  | some j => Pi.single j 1
private theorem vertex_range {n : ℕ} (q : Fin n → ℕ) :
    Set.range (fun j => fun i => (vertex q j i : ℝ)) =
      Set.range (fun i : Fin n => Pi.single i (1 : ℝ)) ∪ {fun i => -(q i : ℝ)} := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    cases j with
    | none => simp [vertex]
    | some j =>
      left
      refine ⟨j, ?_⟩
      ext i
      simp [vertex, Pi.single_apply]
  · rintro (⟨j, rfl⟩ | rfl)
    · refine ⟨some j, ?_⟩
      ext i
      simp [vertex, Pi.single_apply]
    · exact ⟨none, by simp [vertex]⟩
private theorem cone_coordinates {n : ℕ} (q : Fin n → ℕ) (m : ℕ)
    (w : Fin n → ℤ)
    (hw : IsLatticePoint (polytopeDilate m (weightedSimplex q)) w) :
    ∃ c : Option (Fin n) → ℝ, (∀ j, 0 ≤ c j) ∧ (∑ j, c j = m) ∧
      ∀ i, ∑ j, c j * (vertex q j i : ℝ) = w i := by
  obtain ⟨y, hy, hwy⟩ := hw
  rw [weightedSimplex, ← vertex_range q,
    convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s, a, ha, hsum, hya⟩ := hy
  let c := fun j => if j ∈ s then (m : ℝ) * a j else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro j
    dsimp [c]
    split_ifs with hj
    · exact mul_nonneg (Nat.cast_nonneg m) (ha j hj)
    · exact le_rfl
  · simp only [c]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, hsum, mul_one]
  · intro i
    have hcoord := congrFun hya i
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hcoord
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    have heq := congrFun hwy i
    simp only [c, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [hcoord]
    exact heq.symm
private theorem cone_mem {n : ℕ} (q : Fin n → ℕ) (m : ℕ)
    (hm : 1 ≤ m) (w : Fin n → ℤ) (c : Option (Fin n) → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = m)
    (hw : ∀ i, ∑ j, c j * (vertex q j i : ℝ) = w i) :
    IsLatticePoint (polytopeDilate m (weightedSimplex q)) w := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  let y := fun i => ∑ j, (c j / m) * (vertex q j i : ℝ)
  refine ⟨y, ?_, ?_⟩
  · change y ∈ weightedSimplex q
    rw [weightedSimplex, ← vertex_range q,
      convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, fun j => c j / m, ?_, ?_, ?_⟩
    · intro j _
      exact div_nonneg (hc j) hmpos.le
    · rw [← Finset.sum_div, hs, div_self (ne_of_gt hmpos)]
    · rw [Finset.affineCombination_eq_linear_combination]
      · ext i
        simp [y]
      · rw [← Finset.sum_div, hs, div_self (ne_of_gt hmpos)]
  · ext i
    dsimp [y]
    rw [Finset.mul_sum]
    simp only [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hmpos)]
    exact (hw i).symm
private theorem idp_of_small_coordinates {n : ℕ} (q : Fin n → ℕ)
    (hsmall : ∀ (m : ℕ), 1 ≤ m → ∀ (w : Fin n → ℤ) (c : Option (Fin n) → ℝ),
      (∀ j, 0 ≤ c j) → (∑ j, c j = m) →
      (∀ i, ∑ j, c j * (vertex q j i : ℝ) = w i) → (∀ j, c j < 1) →
      ∃ x : Fin m → Fin n → ℤ,
        (∀ k, IsLatticePoint (weightedSimplex q) (x k)) ∧ (∀ i, ∑ k, x k i = w i)) :
    HasIDP (weightedSimplex q) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm w hw
    rcases m with _ | m
    · omega
    by_cases hz : m = 0
    · subst m
      refine ⟨fun _ => w, ?_, ?_⟩
      · intro k
        simpa [polytopeDilate_one] using hw
      · intro i
        simp
    obtain ⟨c, hc, hs, hcw⟩ := cone_coordinates q (m + 1) w hw
    by_cases hfrac : ∀ j, c j < 1
    · exact hsmall (m + 1) hm w c hc hs hcw hfrac
    push Not at hfrac
    obtain ⟨j, hj⟩ := hfrac
    let w' := fun i => w i - vertex q j i
    let d := fun k => c k - if k = j then 1 else 0
    have hd : ∀ k, 0 ≤ d k := by
      intro k
      dsimp [d]
      split_ifs with hkj
      · subst k
        linarith
      · simpa using hc k
    have hds : ∑ k, d k = m := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      push_cast at hs
      linarith
    have hdw : ∀ i, ∑ k, d k * (vertex q k i : ℝ) = w' i := by
      intro i
      simp only [d, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hcw, w', Int.cast_sub]
    have hw' := cone_mem q m (by omega) w' d hd hds hdw
    obtain ⟨x, hx, hxs⟩ := ih m (by omega) (by omega) w' hw'
    refine ⟨Fin.cons (vertex q j) x, ?_, ?_⟩
    · rw [Fin.forall_fin_succ]
      refine ⟨?_, ?_⟩
      · change (fun i => (vertex q j i : ℝ)) ∈ weightedSimplex q
        apply subset_convexHull
        rw [← vertex_range q]
        exact ⟨j, rfl⟩
      · simpa using hx
    · intro i
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hxs, w']
      omega
private theorem decomposition_of_list {n : ℕ} (P : Set (Fin n → ℝ)) (m : ℕ)
    (w : Fin n → ℤ) (l : List (Fin n → ℤ)) (hl : l.length = m)
    (hmem : ∀ z ∈ l, IsLatticePoint P z)
    (hs : ∀ i, (l.map (fun z => z i)).sum = w i) :
    ∃ x : Fin m → Fin n → ℤ,
      (∀ k, IsLatticePoint P (x k)) ∧ (∀ i, ∑ k, x k i = w i) := by
  subst m
  refine ⟨l.get, fun k => hmem _ (l.get_mem k), ?_⟩
  intro i
  rw [← List.sum_ofFn]
  change (List.ofFn ((fun z : Fin n → ℤ => z i) ∘ l.get)).sum = w i
  rw [← List.map_ofFn, List.ofFn_get]
  exact hs i
private theorem point_mem_of_parameter {n : ℕ} (q : Fin n → ℕ) (z : Fin n → ℤ)
    (θ : ℝ) (hθ : 0 ≤ θ) (hc : ∀ i, 0 ≤ (z i : ℝ) + θ * q i)
    (hs : θ * (1 + ∑ i, (q i : ℝ)) + ∑ i, (z i : ℝ) = 1) :
    IsLatticePoint (weightedSimplex q) z := by
  let c : Option (Fin n) → ℝ := fun j =>
    Option.elim j θ (fun i => (z i : ℝ) + θ * q i)
  have hnon : ∀ j, 0 ≤ c j := by
    intro j
    cases j with
    | none => exact hθ
    | some i => exact hc i
  have hsum : ∑ j, c j = 1 := by
    simp only [c, Fintype.sum_option, Option.elim,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hcoord : ∀ i, ∑ j, c j * (vertex q j i : ℝ) = z i := by
    intro i
    simp [c, vertex, Fintype.sum_option, Pi.single_apply]
  simpa only [polytopeDilate_one] using
    cone_mem q 1 (by decide) z c hnon (by simpa using hsum) hcoord
private theorem small_coordinates_floor {n : ℕ} (q : Fin n → ℕ)
    (w : Fin n → ℤ) (c : Option (Fin n) → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hw : ∀ i, ∑ j, c j * (vertex q j i : ℝ) = w i) (hfrac : ∀ j, c j < 1) :
    ∀ i, w i = -(⌊(q i : ℝ) * c none⌋₊ : ℤ) := by
  intro i
  have hi : -(c none * q i) + c (some i) = (w i : ℝ) := by
    simpa [vertex, Fintype.sum_option, Pi.single_apply] using hw i
  have hy : 0 ≤ (q i : ℝ) * c none :=
    mul_nonneg (Nat.cast_nonneg _) (hc none)
  have hlo := Nat.floor_le hy
  have hhi := Nat.lt_floor_add_one ((q i : ℝ) * c none)
  have hci := hc (some i)
  have hfi := hfrac (some i)
  have hleft : (-1 : ℝ) < (w i : ℝ) + ⌊(q i : ℝ) * c none⌋₊ := by nlinarith
  have hright : (w i : ℝ) + ⌊(q i : ℝ) * c none⌋₊ < 1 := by nlinarith
  have hleft' : (-1 : ℤ) < w i + (⌊(q i : ℝ) * c none⌋₊ : ℤ) := by
    exact_mod_cast hleft
  have hright' : w i + (⌊(q i : ℝ) * c none⌋₊ : ℤ) < 1 := by
    exact_mod_cast hright
  omega
private theorem small_coordinates_height {n : ℕ} (q : Fin n → ℕ) (m : ℕ)
    (w : Fin n → ℤ) (c : Option (Fin n) → ℝ) (hs : ∑ j, c j = m)
    (hw : ∀ i, ∑ j, c j * (vertex q j i : ℝ) = w i) :
    (m : ℝ) = c none * (1 + ∑ i, (q i : ℝ)) + ∑ i, (w i : ℝ) := by
  have hi : ∀ i, (w i : ℝ) = -(c none * q i) + c (some i) := by
    intro i
    simpa [vertex, Fintype.sum_option, Pi.single_apply] using (hw i).symm
  rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [Fintype.sum_option] at hs
  linarith
private theorem zero_lattice_mem {n : ℕ} (q : Fin n → ℕ) :
    IsLatticePoint (weightedSimplex q) (fun _ => 0) := by
  have hpos : (0 : ℝ) < 1 + ∑ i, (q i : ℝ) := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => Nat.cast_nonneg (q i) (α := ℝ))
    linarith
  apply point_mem_of_parameter q (fun _ => 0) (1 / (1 + ∑ i, (q i : ℝ)))
  · positivity
  · intro i
    simp only [Int.cast_zero, zero_add]
    positivity
  · simp [ne_of_gt hpos]
private theorem first_family_idp {n : ℕ} (q : Fin n → ℕ) (a b : ℕ) (ha : 1 ≤ a)
    (hq : ∀ i, q i = 1 ∨ q i = a + 1)
    (hsum : ∀ f : ℕ → ℝ, ∑ i, f (q i) = a * f 1 + b * f (a + 1)) :
    HasIDP (weightedSimplex q) := by
  have hane : a ≠ 0 := by omega
  have hApos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  let z : Fin n → ℤ := fun i => if q i = 1 then 0 else -1
  have hz : IsLatticePoint (weightedSimplex q) z := by
    apply point_mem_of_parameter q z (1 / (a + 1 : ℝ))
    · positivity
    · intro i
      rcases hq i with hi | hi
      · have hnon : (0 : ℝ) ≤ 1 / (a + 1 : ℝ) := by positivity
        simpa [z, hi] using hnon
      · simp [z, hi, hane, ne_of_gt hApos]
    · have hqsum : ∑ i, (q i : ℝ) = a + b * (a + 1 : ℝ) := by
        simpa using hsum (fun d => (d : ℝ))
      have hzs : ∑ i, (z i : ℝ) = -(b : ℝ) := by
        simpa [z, hane] using hsum (fun d => if d = 1 then 0 else (-1 : ℝ))
      rw [hqsum, hzs]
      field_simp
      ring
  apply idp_of_small_coordinates q
  intro m hm w c hc hcm hcw hfrac
  have hf := small_coordinates_floor q w c hc hcw hfrac
  have hfzero : ⌊c none⌋₊ = 0 := by
    have : (⌊c none⌋₊ : ℝ) < 1 := lt_of_le_of_lt (Nat.floor_le (hc none)) (hfrac none)
    have : ⌊c none⌋₊ < 1 := by exact_mod_cast this
    omega
  let t := ⌊((a + 1 : ℕ) : ℝ) * c none⌋₊
  have hwshape : ∀ i, w i = if q i = 1 then 0 else -(t : ℤ) := by
    intro i
    rw [hf i]
    rcases hq i with hi | hi
    · simp [hi, hfzero]
    · simp [hi, hane, t]
  have hwsum : ∑ i, (w i : ℝ) = -(b : ℝ) * t := by
    have := hsum (fun d => if d = 1 then 0 else -(t : ℝ))
    simpa [hwshape, hane] using this
  have hheight := small_coordinates_height q m w c hcm hcw
  have ht_real : (t : ℝ) ≤ (a + 1 : ℝ) * c none := by
    simpa only [t, Nat.cast_add, Nat.cast_one] using
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg (a + 1) (α := ℝ)) (hc none))
  have ht : t ≤ m := by
    have hqsum := hsum (fun d => (d : ℝ))
    simp only [Nat.cast_one, mul_one, Nat.cast_add] at hqsum
    rw [hqsum, hwsum] at hheight
    have : (t : ℝ) ≤ m := by nlinarith [Nat.cast_nonneg b (α := ℝ)]
    exact_mod_cast this
  let l := List.replicate t z ++ List.replicate (m - t) (fun _ : Fin n => (0 : ℤ))
  apply decomposition_of_list (weightedSimplex q) m w l
  · simp only [l, List.length_append, List.length_replicate]
    omega
  · intro v hv
    simp only [l, List.mem_append, List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hz
    · exact zero_lattice_mem q
  · intro i
    simp only [l, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, nsmul_eq_mul, mul_zero, add_zero]
    rw [hwshape i]
    dsimp [z]
    split_ifs <;> simp
private theorem second_family_idp {n : ℕ} (q : Fin n → ℕ) (a b : ℕ) (ha : 1 ≤ a)
    (hq : ∀ i, q i = b + 1 ∨ q i = 1 + (b + 1) * a)
    (hsum : ∀ f : ℕ → ℝ,
      ∑ i, f (q i) = a * f (b + 1) + b * f (1 + (b + 1) * a)) :
    HasIDP (weightedSimplex q) := by
  let A := b + 1
  let B := 1 + (b + 1) * a
  change ∀ i, q i = A ∨ q i = B at hq
  change ∀ f : ℕ → ℝ, ∑ i, f (q i) = a * f A + b * f B at hsum
  have hBA : B ≠ A := by dsimp [A, B]; nlinarith
  have hApos : (0 : ℝ) < A := by dsimp [A]; positivity
  have hBpos : (0 : ℝ) < B := by dsimp [B]; positivity
  have hAr : (A : ℝ) = b + 1 := by simp [A]
  have hBr : (B : ℝ) = 1 + (A : ℝ) * a := by simp [A, B]
  have hqsum := hsum (fun d => (d : ℝ))
  have hN : 1 + ((a : ℝ) * A + b * B) = (A : ℝ) * B := by
    rw [hAr, hBr, hAr]
    ring
  let zB : Fin n → ℤ := fun i => if q i = A then -1 else -(a : ℤ)
  have hzB : IsLatticePoint (weightedSimplex q) zB := by
    apply point_mem_of_parameter q zB (1 / (A : ℝ))
    · positivity
    · intro i
      rcases hq i with hi | hi
      · simp [zB, hi, ne_of_gt hApos]
      · have heq : -(a : ℝ) + 1 / (A : ℝ) * B = 1 / (A : ℝ) := by
          rw [hBr]
          field_simp
          ring
        simp only [zB, hi, hBA, ite_false, Int.cast_neg, Int.cast_natCast]
        change 0 ≤ -(a : ℝ) + 1 / (A : ℝ) * B
        rw [heq]
        positivity
    · have hzs : ∑ i, (zB i : ℝ) = -(a : ℝ) - b * a := by
        simpa [zB, hBA, sub_eq_add_neg] using
          hsum (fun d => if d = A then (-1 : ℝ) else -(a : ℝ))
      rw [hqsum, hN, hzs, hBr, hAr]
      field_simp
      ring
  let z : ℕ → Fin n → ℤ := fun s i =>
    if q i = A then -(s : ℤ) else -((a * s + 1 : ℕ) : ℤ)
  have hz : ∀ s, s < A → IsLatticePoint (weightedSimplex q) (z s) := by
    intro s hs
    apply point_mem_of_parameter q (z s) ((a * s + 1 : ℕ) / (B : ℝ))
    · positivity
    · intro i
      rcases hq i with hi | hi
      · have heq : -(s : ℝ) + ((a * s + 1 : ℕ) : ℝ) / B * A =
            ((A : ℝ) - s) / B := by
          push_cast
          rw [hBr]
          field_simp
          ring
        have hnon : (0 : ℝ) ≤ (A : ℝ) - s := by
          have : (s : ℝ) ≤ A := by exact_mod_cast hs.le
          linarith
        simp only [z, hi, ite_true, Int.cast_neg, Int.cast_natCast]
        change 0 ≤ -(s : ℝ) + ((a * s + 1 : ℕ) : ℝ) / B * A
        rw [heq]
        exact div_nonneg hnon hBpos.le
      · simp [z, hi, hBA, ne_of_gt hBpos]
    · have hzs : ∑ i, (z s i : ℝ) =
          (a : ℝ) * -(s : ℝ) + b * -((a * s + 1 : ℕ) : ℝ) := by
        simpa [z, hBA] using
          hsum (fun d => if d = A then -(s : ℝ) else -((a * s + 1 : ℕ) : ℝ))
      rw [hqsum, hN, hzs, hAr]
      push_cast
      field_simp
      ring
  apply idp_of_small_coordinates q
  intro m hm w c hc hcm hcw hfrac
  let s := ⌊(A : ℝ) * c none⌋₊
  let t := ⌊(B : ℝ) * c none⌋₊
  have hf := small_coordinates_floor q w c hc hcw hfrac
  have hwshape : ∀ i, w i = if q i = A then -(s : ℤ) else -(t : ℤ) := by
    intro i
    rw [hf i]
    rcases hq i with hi | hi
    · simp [hi, s]
    · simp [hi, hBA, t]
  have hwsum : ∑ i, (w i : ℝ) = (a : ℝ) * -(s : ℝ) + b * -(t : ℝ) := by
    simpa [hwshape, hBA] using hsum (fun d => if d = A then -(s : ℝ) else -(t : ℝ))
  have hheight := small_coordinates_height q m w c hcm hcw
  rw [hqsum, hN, hwsum] at hheight
  have hslow : (s : ℝ) ≤ (A : ℝ) * c none :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hc none))
  have htlow : (t : ℝ) ≤ (B : ℝ) * c none :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hc none))
  have hthi : (B : ℝ) * c none < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : s < A := by
    have : (s : ℝ) < A := by nlinarith [hfrac none]
    exact_mod_cast this
  have htas : a * s ≤ t := by
    have : ((a * s : ℕ) : ℝ) < (t : ℝ) + 1 := by
      push_cast
      rw [hBr] at hthi
      nlinarith [hc none]
    have : a * s < t + 1 := by exact_mod_cast this
    omega
  let u := t - a * s
  have hut : t = a * s + u := by dsimp [u]; omega
  have hutr : (t : ℝ) = (a : ℝ) * s + u := by exact_mod_cast hut
  have hum : u ≤ m := by
    have hmul := mul_le_mul_of_nonneg_left htlow (Nat.cast_nonneg A (α := ℝ))
    have : (u : ℝ) ≤ m := by rw [hAr] at hheight hmul; nlinarith
    exact_mod_cast this
  by_cases hu : u = 0
  · have hsm : s ≤ m := by
      have hmul := mul_le_mul_of_nonneg_left hslow (Nat.cast_nonneg B (α := ℝ))
      have : (s : ℝ) ≤ m := by
        rw [hu, Nat.cast_zero, add_zero] at hutr
        rw [hBr, hAr] at hheight hmul
        nlinarith
      exact_mod_cast this
    let l := List.replicate s zB ++ List.replicate (m - s) (fun _ : Fin n => (0 : ℤ))
    apply decomposition_of_list (weightedSimplex q) m w l
    · simp only [l, List.length_append, List.length_replicate]
      omega
    · intro v hv
      simp only [l, List.mem_append, List.mem_replicate] at hv
      rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hzB
      · exact zero_lattice_mem q
    · intro i
      simp only [l, List.map_append, List.map_replicate, List.sum_append,
        List.sum_replicate, nsmul_eq_mul, mul_zero, add_zero]
      rw [hwshape i]
      dsimp [zB]
      split_ifs
      · simp
      · simp only [hut, hu, add_zero, Nat.cast_mul]
        ring
  · let l := z s :: (List.replicate (u - 1) (z 0) ++
        List.replicate (m - u) (fun _ : Fin n => (0 : ℤ)))
    apply decomposition_of_list (weightedSimplex q) m w l
    · simp only [l, List.length_cons, List.length_append, List.length_replicate]
      omega
    · intro v hv
      simp only [l, List.mem_cons, List.mem_append, List.mem_replicate] at hv
      rcases hv with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hz s hs
      · exact hz 0 (by exact_mod_cast hApos)
      · exact zero_lattice_mem q
    · intro i
      simp only [l, List.map_cons, List.sum_cons, List.map_append, List.map_replicate,
        List.sum_append, List.sum_replicate, nsmul_eq_mul, mul_zero, add_zero]
      rw [hwshape i]
      dsimp [z]
      split_ifs
      · simp
      · rw [Nat.cast_sub (by omega : 1 ≤ u)]
        push_cast
        have hutint : (t : ℤ) = (a : ℤ) * s + u := by exact_mod_cast hut
        nlinarith

private theorem two_supported_reflexive (r x : Fin 2 → ℕ)
    (hrpos : ∀ i, 1 ≤ r i) (hxpos : ∀ i, 1 ≤ x i) (hrinc : StrictMono r)
    (h : SatisfiesSupportIDPNecessary r x) :
    IsReflexive (weightedSimplexList (expandSupport r x)) := by
  have hweights : expandSupport r x =
      List.replicate (x 0) (r 0) ++ List.replicate (x 1) (r 1) := by
    simp [expandSupport, List.ofFn_succ]
  have hpositive : ∀ a ∈ expandSupport r x, 1 ≤ a := by
    intro a ha
    simp only [hweights, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hrpos 0
    · exact hrpos 1
  apply (isReflexive_weightedSimplexList_iff _ hpositive).mpr
  intro a ha
  rw [sum_expandSupport, Fin.sum_univ_two]
  simp only [hweights, List.mem_append, List.mem_replicate] at ha
  rcases (two_supported_classification r x hrpos hxpos hrinc).mp h with
    ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [h₀]
    · refine ⟨1 + x 1, ?_⟩
      rw [h₀, h₁]
      ring
  · rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨1 + (1 + x 1) * x 0, ?_⟩
      rw [h₀, h₁]
      ring
    · refine ⟨1 + x 1, ?_⟩
      rw [h₀, h₁]
      ring

/-- **IDP reflexive two-supported weighted simplices.** Let $r = (r_1, r_2)$ and
$x = (x_1, x_2)$ be pairs of positive integers with $r_1 < r_2$, and let
$q = (r_1^{x_1}, r_2^{x_2})$ be the weight vector consisting of $r_1$ repeated $x_1$ times
followed by $r_2$ repeated $x_2$ times. The weighted projective space simplex $\Delta_{(1,q)}$ is
reflexive and has the integer decomposition property if and only if
$1 + \sum_{i=1}^{2} x_i (r_i \bmod r_j) = r_j$ for $j = 1, 2$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 8. -/
public theorem two_supported_idp_reflexive_iff_necessary (r x : Fin 2 → ℕ)
    (hrpos : ∀ i, 1 ≤ r i) (hxpos : ∀ i, 1 ≤ x i) (hrinc : StrictMono r) :
    (IsReflexive (weightedSimplexList (expandSupport r x)) ∧
      HasIDP (weightedSimplexList (expandSupport r x))) ↔
      SatisfiesSupportIDPNecessary r x
    := by
  constructor
  · rintro ⟨href, hidp⟩
    exact idp_reflexive_implies_support_necessary r x
      (ValidSupport.of_injective (by decide) hrinc.injective hrpos hxpos) href hidp
  · intro h
    refine ⟨two_supported_reflexive r x hrpos hxpos hrinc h, ?_⟩
    let q := (expandSupport r x).get
    have hweights : expandSupport r x =
        List.replicate (x 0) (r 0) ++ List.replicate (x 1) (r 1) := by
      simp [expandSupport, List.ofFn_succ]
    have hq : ∀ i, q i = r 0 ∨ q i = r 1 := by
      intro i
      have hi := (expandSupport r x).get_mem i
      simp only [hweights, List.mem_append, List.mem_replicate] at hi
      exact hi.imp And.right And.right
    have hsum : ∀ f : ℕ → ℝ,
        ∑ i, f (q i) = x 0 * f (r 0) + x 1 * f (r 1) := by
      intro f
      rw [← List.sum_ofFn]
      change (List.ofFn (f ∘ (expandSupport r x).get)).sum = _
      rw [← List.map_ofFn, List.ofFn_get]
      simp [hweights, nsmul_eq_mul]
    change HasIDP (weightedSimplex q)
    rcases (two_supported_classification r x hrpos hxpos hrinc).mp h with
      ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · apply first_family_idp q (x 0) (x 1) (hxpos 0)
      · simpa [h₀, h₁, Nat.add_comm] using hq
      · simpa [h₀, h₁, Nat.add_comm] using hsum
    · apply second_family_idp q (x 0) (x 1) (hxpos 0)
      · simpa [h₀, h₁, Nat.add_comm] using hq
      · simpa [h₀, h₁, Nat.add_comm] using hsum

end MetaMathlibExt
