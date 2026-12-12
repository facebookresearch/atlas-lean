/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-! # Optimal one-bit reconstruction of a uniform binary word -/

namespace InformationTheory

open scoped BigOperators

private abbrev Cube (n : ℕ) := Fin n → Bool

private def opposite (n : ℕ) : Cube n ≃ Cube n where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; exact Bool.not_not _
  right_inv x := by funext i; exact Bool.not_not _

private def translate {n : ℕ} (a : Cube n) : Cube n ≃ Cube n where
  toFun x i := Bool.xor (x i) (a i)
  invFun x i := Bool.xor (x i) (a i)
  left_inv x := by
    funext i
    change Bool.xor (Bool.xor (x i) (a i)) (a i) = x i
    cases x i <;> cases a i <;> rfl
  right_inv x := by
    funext i
    change Bool.xor (Bool.xor (x i) (a i)) (a i) = x i
    cases x i <;> cases a i <;> rfl

private def nearCost {n : ℕ} (a b x : Cube n) : ℕ :=
  min (hammingDist x a) (hammingDist x b)

private def pairTotal {n : ℕ} (a b : Cube n) : ℕ :=
  ∑ x : Cube n, nearCost a b x

private def benchmark (n : ℕ) : ℕ :=
  pairTotal (fun _ : Fin n => false) (fun _ => true)

private def singleSym {n : ℕ} (a x : Cube n) : ℕ :=
  min (hammingDist x a) (hammingDist (opposite n x) a)

private theorem opposite_dist_sum {n : ℕ} (x a : Cube n) :
    hammingDist x a + hammingDist (opposite n x) a = n := by
  classical
  have hf :
      (Finset.univ.filter fun i => (opposite n x) i ≠ a i) =
        Finset.univ.filter (fun i => ¬ x i ≠ a i) := by
    ext i
    cases hx : x i <;> cases ha : a i <;> simp [opposite, hx, ha]
  unfold hammingDist
  rw [hf, Finset.card_filter_add_card_filter_not]
  simp

private theorem sym_total {n : ℕ} (a : Cube n) :
    (∑ x : Cube n, singleSym a x) = benchmark n := by
  classical
  let z : Cube n := fun _ => false
  let o : Cube n := fun _ => true
  have hz (x : Cube n) : hammingDist (translate a x) z = hammingDist x a := by
    unfold hammingDist
    apply congrArg Finset.card
    ext i
    cases hx : x i <;> cases ha : a i <;> simp [translate, z, hx, ha]
  have ho (x : Cube n) :
      hammingDist (translate a x) o = hammingDist (opposite n x) a := by
    unfold hammingDist
    apply congrArg Finset.card
    ext i
    cases hx : x i <;> cases ha : a i <;> simp [translate, opposite, o, hx, ha]
  calc
    _ = ∑ x : Cube n, nearCost z o (translate a x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [nearCost, hz, ho, singleSym]
    _ = benchmark n := (translate a).sum_comp (nearCost z o)

-- Each prime denotes the distance from the complementary input.
private theorem pair_arithmetic {u u' v v' n : ℕ} (hu : u + u' = n) (hv : v + v' = n) :
    min u u' + min v v' ≤ min u v + min u' v' ∧
      (min u u' + min v v' = min u v + min u' v' ↔
        ¬ (2 * u < n ∧ 2 * v < n) ∧ ¬ (2 * u' < n ∧ 2 * v' < n)) := by
  simp only [Nat.min_def]
  split_ifs <;> omega

-- Split the differing coordinates into two nearly equal parts.
private theorem common_midpoint {n : ℕ} (a b : Cube n) :
    ∃ x : Cube n,
      hammingDist x a ≤ (hammingDist a b + 1) / 2 ∧
      hammingDist x b ≤ (hammingDist a b + 1) / 2 := by
  classical
  let S := Finset.univ.filter fun i : Fin n => a i ≠ b i
  obtain ⟨T, hTS, ht⟩ :=
    Finset.exists_subset_card_eq (s := S) (show S.card / 2 ≤ S.card by omega)
  let x : Cube n := fun i => if i ∈ T then b i else a i
  have h1 : (Finset.univ.filter fun i => x i ≠ a i) = T := by
    ext i
    by_cases h : i ∈ T
    · have hne : a i ≠ b i := (Finset.mem_filter.mp (hTS h)).2
      simp [x, h, Ne.symm hne]
    · simp [x, h]
  have h2 : (Finset.univ.filter fun i => x i ≠ b i) = S \ T := by
    ext i
    by_cases h : i ∈ T <;> simp [x, S, h]
  have ha : hammingDist x a = S.card / 2 := by
    unfold hammingDist
    rw [h1, ht]
  have hb : hammingDist x b = S.card - S.card / 2 := by
    unfold hammingDist
    rw [h2, Finset.card_sdiff_of_subset hTS, ht]
  have hab : hammingDist a b = S.card := rfl
  exact ⟨x, by rw [ha, hab]; omega, by rw [hb, hab]; omega⟩

private theorem pair_optimality {n : ℕ} (a b : Cube n) :
    benchmark n ≤ pairTotal a b ∧
      (pairTotal a b = benchmark n ↔ n ≤ 2 * ((hammingDist a b + 1) / 2)) := by
  classical
  let U := fun x : Cube n => singleSym a x + singleSym b x
  let V := fun x : Cube n => nearCost a b x + nearCost a b (opposite n x)
  have hU : (∑ x : Cube n, U x) = benchmark n + benchmark n := by
    dsimp only [U]
    rw [Finset.sum_add_distrib, sym_total, sym_total]
  have hV : (∑ x : Cube n, V x) = pairTotal a b + pairTotal a b := by
    dsimp only [V]
    rw [Finset.sum_add_distrib, (opposite n).sum_comp (nearCost a b)]
    rfl
  have point (x : Cube n) : U x ≤ V x ∧
      (U x = V x ↔
        ¬ (2 * hammingDist x a < n ∧ 2 * hammingDist x b < n) ∧
        ¬ (2 * hammingDist (opposite n x) a < n ∧
           2 * hammingDist (opposite n x) b < n)) :=
    pair_arithmetic (opposite_dist_sum x a) (opposite_dist_sum x b)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => (point x).1
  rw [hU, hV] at hsum
  refine ⟨by omega, ?_⟩
  constructor
  · intro he
    have hs : (∑ x : Cube n, U x) = ∑ x : Cube n, V x := by rw [hU, hV, he]
    obtain ⟨x, hxa, hxb⟩ := common_midpoint a b
    have hx := (Finset.sum_eq_sum_iff_of_le (fun y _ => (point y).1)).mp hs x
      (Finset.mem_univ _)
    have hnot := ((point x).2.mp hx).1
    omega
  · intro hk
    have hnot (x : Cube n) :
        ¬ (2 * hammingDist x a < n ∧ 2 * hammingDist x b < n) := by
      have htri := hammingDist_triangle a x b
      rw [hammingDist_comm a x] at htri
      omega
    have hs : (∑ x : Cube n, U x) = ∑ x : Cube n, V x :=
      Finset.sum_congr rfl fun x _ => (point x).2.mpr ⟨hnot x, hnot (opposite n x)⟩
    rw [hU, hV] at hs
    omega

/-- **Optimal one-bit Hamming reconstructions are characterized by center distance.**
For every block length, compare all encoders returning one bit and all
pairs of binary reconstruction words. Sending the choice of the nearer constant word has
minimum total loss over the cube, equivalently minimum expected loss for a uniform source.
Ties may be sent as zero. For a given pair `a,b`, its nearest-word decoder attains this
minimum exactly when `n ≤ 2 * ((hammingDist a b + 1) / 2)`, with natural-number division.
At odd length the pair must differ everywhere; at even positive length it may agree in one
coordinate but not in two.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.15(b), p. 548, asks for a one-bit compressor with a square-root
saving in expected total Hamming distance for fair independent bits and asks if it is optimal.
The finite-length converse over all encoders and the classification of optimal reconstruction
pairs are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem one_bit_hamming_optimality (n : ℕ) :
    let A := fun (b : Bool) (_ : Fin n) => b
    let majority := fun x : Fin n → Bool =>
      decide (hammingDist x (A true) < hammingDist x (A false))
    let R := fun (e : (Fin n → Bool) → Bool) (c : Bool → Fin n → Bool) =>
      ∑ x : Fin n → Bool, hammingDist x (c (e x))
    let P := fun (a b : Fin n → Bool) =>
      ∑ x : Fin n → Bool, min (hammingDist x a) (hammingDist x b)
    R majority A = P (A false) (A true) ∧
      (∀ e c, R majority A ≤ R e c) ∧
      ∀ a b, P a b = R majority A ↔ n ≤ 2 * ((hammingDist a b + 1) / 2) := by
  intro A majority R P
  have hm : R majority A = benchmark n := by
    refine Finset.sum_congr rfl fun x _ => ?_
    change hammingDist x (A (decide (hammingDist x (A true) < hammingDist x (A false)))) =
      min (hammingDist x (A false)) (hammingDist x (A true))
    by_cases h : hammingDist x (A true) < hammingDist x (A false)
    · simp [h, min_eq_right h.le]
    · simp [h, min_eq_left (le_of_not_gt h)]
  refine ⟨hm, ?_, ?_⟩
  · intro e c
    rw [hm]
    refine (pair_optimality (c false) (c true)).1.trans ?_
    refine Finset.sum_le_sum fun x _ => ?_
    change min (hammingDist x (c false)) (hammingDist x (c true)) ≤ hammingDist x (c (e x))
    cases e x
    · exact min_le_left _ _
    · exact min_le_right _ _
  · intro a b
    rw [hm]
    exact (pair_optimality a b).2

end InformationTheory
