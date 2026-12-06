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

/-!
# Floor criterion for IDP of reflexive weighted simplices

For positive weights in `ℕ`, the integer decomposition property of a reflexive weighted
simplex is characterized by height-one subtraction and compatible floor differences in
the natural numbers.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, Theorem 4.
-/

namespace MetaMathlibExt

private theorem weighted_linear_bound {n : ℕ} (q : Fin n → ℕ)
    (a : Fin n → ℤ) (ha : ∀ i, a i ≤ 1)
    (hqa : -(∑ i, a i * (q i : ℤ)) ≤ 1) (m : ℕ) (x : Fin n → ℤ)
    (hx : IsLatticePoint (polytopeDilate m (weightedSimplex q)) x) :
    ∑ i, a i * x i ≤ m := by
  have hbound : ∀ y ∈ weightedSimplex q, ∑ i, (a i : ℝ) * y i ≤ 1 := by
    change convexHull ℝ _ ⊆ {y : Fin n → ℝ | ∑ i, (a i : ℝ) * y i ≤ 1}
    apply convexHull_min
    · rintro y (⟨i, rfl⟩ | rfl)
      · simpa [Pi.single_apply] using (show (a i : ℝ) ≤ 1 by exact_mod_cast ha i)
      · have h : -(∑ i, (a i : ℝ) * (q i : ℝ)) ≤ 1 := by exact_mod_cast hqa
        change ∑ i, (a i : ℝ) * -(q i : ℝ) ≤ 1
        simpa only [mul_neg, Finset.sum_neg_distrib] using h
    · intro y hy z hz r s hr hs hrs
      change ∑ i, (a i : ℝ) * (r * y i + s * z i) ≤ 1
      have heq : (∑ i, (a i : ℝ) * (r * y i + s * z i)) =
          r * ∑ i, (a i : ℝ) * y i + s * ∑ i, (a i : ℝ) * z i := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_left hy hr, mul_le_mul_of_nonneg_left hz hs]
  obtain ⟨y, hy, hxy⟩ := hx
  have heq : (∑ i, (a i : ℝ) * (x i : ℝ)) =
      (m : ℝ) * ∑ i, (a i : ℝ) * y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [congrFun hxy i]
    ring
  have h := mul_le_mul_of_nonneg_left (hbound y hy) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  rw [← heq, mul_one] at h
  exact_mod_cast h

private theorem cone_lattice_point {n : ℕ} (q : Fin n → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin n → ℤ) (a : ℝ) (u : Fin n → ℝ)
    (ha : 0 ≤ a) (hu : ∀ i, 0 ≤ u i)
    (hsum : a + ∑ i, u i ≤ m) (hx : ∀ i, (x i : ℝ) = u i - a * q i) :
    IsLatticePoint (polytopeDilate m (weightedSimplex q)) x := by
  let N : ℝ := 1 + ∑ i, (q i : ℝ)
  have hQ : (0 : ℝ) ≤ ∑ i, (q i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hN : 0 < N := by dsimp [N]; linarith
  let d : ℝ := ((m : ℝ) - (a + ∑ i, u i)) / N
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hsum) hN.le
  let A : ℝ := a + d
  let U : Fin n → ℝ := fun i => u i + d * q i
  have htotal : A + ∑ i, U i = m := by
    dsimp [A, U]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdN : d * N = (m : ℝ) - (a + ∑ i, u i) := div_mul_cancel₀ _ hN.ne'
    dsimp [N] at hdN
    nlinarith only [hdN]
  have hcoord (i : Fin n) : U i - A * q i = x i := by
    dsimp [U, A]
    rw [hx i]
    ring
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  let w : Option (Fin n) → ℝ := fun o => o.elim (A / m) (fun i => U i / m)
  let z : Option (Fin n) → (Fin n → ℝ) :=
    fun o => o.elim (fun i => -(q i : ℝ)) (fun i => Pi.single i 1)
  have hy : (fun i => (x i : ℝ) / m) ∈ weightedSimplex q := by
    apply mem_convexHull_of_exists_fintype w z
    · intro o
      cases o with
      | none => exact div_nonneg (add_nonneg ha hd) hmpos.le
      | some i => exact div_nonneg (add_nonneg (hu i) (mul_nonneg hd (Nat.cast_nonneg _))) hmpos.le
    · simp only [w, Fintype.sum_option, Option.elim, ← Finset.sum_div, ← add_div]
      rw [htotal, div_self hmpos.ne']
    · intro o
      cases o with
      | none => exact Or.inr rfl
      | some i => exact Or.inl ⟨i, rfl⟩
    · funext i
      simp only [w, z, Fintype.sum_option, Option.elim, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← hcoord i]
      ring
  exact ⟨_, hy, funext fun i => by simp [mul_div_cancel₀ _ hmpos.ne']⟩

private theorem simplex_sum_le {n : ℕ} (q : Fin n → ℕ) (m : ℕ) (x : Fin n → ℤ)
    (hx : IsLatticePoint (polytopeDilate m (weightedSimplex q)) x) : ∑ i, x i ≤ m := by
  have hQ : (0 : ℤ) ≤ ∑ i, (q i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  have h := weighted_linear_bound q (fun _ => 1) (fun _ => le_rfl)
    (by simpa only [one_mul] using (show -(∑ i, (q i : ℤ)) ≤ 1 by omega)) m x hx
  simpa only [one_mul] using h

private theorem facet_bound {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (s : ℕ)
    (hs : q j * s = 1 + ∑ i, q i) (m : ℕ) (x : Fin n → ℤ)
    (hx : IsLatticePoint (polytopeDilate m (weightedSimplex q)) x) :
    ∑ i, x i - (s : ℤ) * x j ≤ m := by
  let a : Fin n → ℤ := fun i => 1 - if i = j then (s : ℤ) else 0
  have hqa : -(∑ i, a i * (q i : ℤ)) ≤ 1 := by
    dsimp [a]
    simp only [sub_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsZ : (q j : ℤ) * s = 1 + ∑ i, (q i : ℤ) := by exact_mod_cast hs
    nlinarith only [hsZ]
  have ha (i : Fin n) : a i ≤ 1 := by dsimp [a]; split_ifs <;> omega
  have h := weighted_linear_bound q a ha hqa m x hx
  simpa only [a, sub_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

private def floorPoint {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (b : ℕ) : Fin n → ℤ :=
  fun i => -(b * q i / q j : ℕ)

private def floorHeight {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (b : ℕ) : ℕ :=
  b * ((1 + ∑ i ∈ Finset.univ.erase j, q i) / q j) -
    ∑ i ∈ Finset.univ.erase j, b * q i / q j

private theorem facet_cone_mem {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (s : ℕ)
    (hqj : 0 < q j) (hs : q j * s = 1 + ∑ i, q i) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin n → ℤ) (hj : x j ≤ 0)
    (hcone : ∀ i, 0 ≤ (q j : ℤ) * x i - q i * x j)
    (hheight : ∑ i, x i - (s : ℤ) * x j ≤ m) :
    IsLatticePoint (polytopeDilate m (weightedSimplex q)) x := by
  have hqjR : (0 : ℝ) < q j := by exact_mod_cast hqj
  have hsR : (q j : ℝ) * s = 1 + ∑ i, (q i : ℝ) := by exact_mod_cast hs
  let a : ℝ := -(x j : ℝ) / q j
  let u : Fin n → ℝ := fun i => (x i : ℝ) + a * q i
  have ha : 0 ≤ a := div_nonneg (by exact_mod_cast neg_nonneg.mpr hj) hqjR.le
  have haq : a * q j = -(x j : ℝ) := div_mul_cancel₀ _ hqjR.ne'
  apply cone_lattice_point q m hm x a u ha
  · intro i
    have hi : (0 : ℝ) ≤ (q j : ℝ) * (x i : ℝ) - q i * (x j : ℝ) := by
      exact_mod_cast hcone i
    have : 0 ≤ (q j : ℝ) * u i := by dsimp [u]; nlinarith only [hi, haq]
    exact nonneg_of_mul_nonneg_right this hqjR
  · have hh : (∑ i, (x i : ℝ)) - (s : ℝ) * (x j : ℝ) ≤ m := by exact_mod_cast hheight
    have heq : a + ∑ i, u i = ∑ i, (x i : ℝ) - (s : ℝ) * (x j : ℝ) := by
      dsimp [u]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        a + (∑ i, (x i : ℝ) + a * ∑ i, (q i : ℝ)) =
            ∑ i, (x i : ℝ) + a * (1 + ∑ i, (q i : ℝ)) := by ring
        _ = ∑ i, (x i : ℝ) - (s : ℝ) * (x j : ℝ) := by rw [← hsR]; nlinarith only [haq]
    exact heq ▸ hh
  · intro i
    dsimp [u]
    ring

private theorem floorPoint_at {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (hqj : 0 < q j)
    (b : ℕ) : floorPoint q j b j = -(b : ℤ) := by
  simp [floorPoint, Nat.mul_div_cancel _ hqj]

private theorem floorPoint_cone {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (hqj : 0 < q j)
    (b : ℕ) (i : Fin n) :
    0 ≤ (q j : ℤ) * floorPoint q j b i - q i * floorPoint q j b j := by
  have h : (q j : ℤ) * (b * q i / q j : ℕ) ≤ (b : ℤ) * q i := by
    exact_mod_cast Nat.mul_div_le (b * q i) (q j)
  rw [floorPoint_at q j hqj b]
  dsimp [floorPoint]
  push_cast at h
  nlinarith only [h]

private theorem floor_height {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (s : ℕ)
    (hqj : 0 < q j) (hs : q j * s = 1 + ∑ i, q i) (b : ℕ) (hb : 1 ≤ b) :
    1 ≤ floorHeight q j b ∧
      (floorHeight q j b : ℤ) = ∑ i, floorPoint q j b i - (s : ℤ) * floorPoint q j b j := by
  have hspos : 1 ≤ s := by nlinarith only [hs, Nat.zero_le (∑ i, q i)]
  have herase : (∑ i ∈ Finset.univ.erase j, q i) + q j = ∑ i, q i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have hdiff : 1 + ∑ i ∈ Finset.univ.erase j, q i = (s - 1) * q j := by
    have hsub := Nat.sub_add_cancel hspos
    nlinarith only [hs, herase, hsub]
  have hquot : (1 + ∑ i ∈ Finset.univ.erase j, q i) / q j = s - 1 := by
    rw [hdiff, Nat.mul_div_cancel _ hqj]
  have hsum : (∑ i ∈ Finset.univ.erase j, b * q i / q j) + b = ∑ i, b * q i / q j := by
    simpa only [Nat.mul_div_cancel _ hqj] using
      (Finset.sum_erase_add (s := Finset.univ) (fun i => b * q i / q j) (Finset.mem_univ j))
  have hmul : q j * (∑ i, b * q i / q j) ≤ b * ∑ i, q i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_div_le (b * q i) (q j)
  have hlt : ∑ i, b * q i / q j < b * s := by
    apply lt_of_mul_lt_mul_left (a := q j)
    · nlinarith only [hmul, hs, hb]
    · exact Nat.zero_le _
  have hbs : b * (s - 1) + b = b * s := by nlinarith only [Nat.sub_add_cancel hspos]
  have hle : (∑ i ∈ Finset.univ.erase j, b * q i / q j) ≤ b * (s - 1) := by omega
  constructor
  · dsimp [floorHeight]
    rw [hquot]
    omega
  · dsimp [floorHeight]
    rw [hquot, Nat.cast_sub hle, floorPoint_at q j hqj b]
    simp only [floorPoint, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]
    have hsumZ : (∑ i ∈ Finset.univ.erase j, (b * q i / q j : ℕ)) + (b : ℤ) =
        ∑ i, (b * q i / q j : ℕ) := by exact_mod_cast hsum
    have hbsZ : (b : ℤ) * (s - 1 : ℕ) + b = (b : ℤ) * s := by exact_mod_cast hbs
    push_cast at hsumZ hbsZ ⊢
    linear_combination hbsZ - hsumZ

private theorem floorPoint_mem {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (s : ℕ)
    (hqj : 0 < q j) (hs : q j * s = 1 + ∑ i, q i) (b : ℕ) (hb : 1 ≤ b) :
    IsLatticePoint (polytopeDilate (floorHeight q j b) (weightedSimplex q))
      (floorPoint q j b) := by
  obtain ⟨hpos, hheight⟩ := floor_height q j s hqj hs b hb
  apply facet_cone_mem q j s hqj hs _ hpos _
  · rw [floorPoint_at q j hqj b]
    omega
  · exact floorPoint_cone q j hqj b
  · exact hheight.ge

private theorem on_facet_cone {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (s : Fin n → ℕ)
    (hs : ∀ i, q i * s i = 1 + ∑ k, q k)
    (x : Fin n → ℤ) (hx : IsLatticePoint (weightedSimplex q) x)
    (hface : ∑ i, x i - (s j : ℤ) * x j = 1) :
    x j ≤ 0 ∧ ∀ i, 0 ≤ (q j : ℤ) * x i - q i * x j := by
  have hx' : IsLatticePoint (polytopeDilate 1 (weightedSimplex q)) x := by
    simpa only [polytopeDilate_one] using hx
  have hspos : (0 : ℤ) < s j := by
    have h := hs j
    have : 0 < s j := by nlinarith only [h, Nat.zero_le (∑ i, q i)]
    exact_mod_cast this
  constructor
  · have hsum := simplex_sum_le q 1 x hx'
    have : (s j : ℤ) * x j ≤ 0 := by omega
    exact nonpos_of_mul_nonpos_right this hspos
  · intro i
    have hi := facet_bound q i (s i) (hs i) 1 x hx'
    have hcross : 0 ≤ (s i : ℤ) * x i - s j * x j := by omega
    have hqj : (0 : ℤ) ≤ q j := Int.natCast_nonneg _
    have hqi : (0 : ℤ) ≤ q i := Int.natCast_nonneg _
    have hmul := mul_nonneg (mul_nonneg hqi hqj) hcross
    have hsi : (s i : ℤ) * q i = 1 + ∑ k, (q k : ℤ) := by
      exact_mod_cast (Nat.mul_comm (s i) (q i)).trans (hs i)
    have hsj : (s j : ℤ) * q j = 1 + ∑ k, (q k : ℤ) := by
      exact_mod_cast (Nat.mul_comm (s j) (q j)).trans (hs j)
    have heq : (q i : ℤ) * q j * ((s i : ℤ) * x i - s j * x j) =
        (1 + ∑ k, (q k : ℤ)) * ((q j : ℤ) * x i - q i * x j) := by
      calc
        _ = ((s i : ℤ) * q i) * q j * x i - ((s j : ℤ) * q j) * q i * x j := by ring
        _ = _ := by rw [hsi, hsj]; ring
    rw [heq] at hmul
    have hN : (0 : ℤ) < 1 + ∑ k, (q k : ℤ) := by
      have : (0 : ℤ) ≤ ∑ k, (q k : ℤ) := Finset.sum_nonneg fun k _ => Int.natCast_nonneg _
      omega
    exact nonneg_of_mul_nonneg_right hmul hN

private theorem floorPoint_unique {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (hqj : 0 < q j)
    (b : ℕ) (x : Fin n → ℤ)
    (hx : ∀ i, 0 ≤ (q j : ℤ) * x i + (b : ℤ) * q i ∧
      (q j : ℤ) * x i + (b : ℤ) * q i < q j) : x = floorPoint q j b := by
  funext i
  have hqjZ : (0 : ℤ) < q j := by exact_mod_cast hqj
  have hdiv : ((b : ℤ) * q i) / q j = -x i := by
    apply (Int.ediv_eq_iff_of_pos hqjZ).2
    constructor <;> nlinarith only [(hx i).1, (hx i).2]
  simpa only [floorPoint, Int.natCast_ediv, Int.natCast_mul, neg_neg] using
    (congrArg Neg.neg hdiv).symm

private theorem floor_criterion_of_idp {n : ℕ} (q : Fin n → ℕ)
    (hq : ∀ i, 1 ≤ q i) (href : IsReflexive (weightedSimplex q))
    (hidp : HasIDP (weightedSimplex q)) (j : Fin n) (b : ℕ) (hb : 1 ≤ b)
    (hheight : 2 ≤ floorHeight q j b) :
    ∃ c : ℕ, 1 ≤ c ∧ c < b ∧
      (∀ i ∈ Finset.univ.erase j,
        b * q i / q j - c * q i / q j = (b - c) * q i / q j) ∧
      floorHeight q j c = 1 := by
  let s : Fin n → ℕ := fun i => (1 + ∑ k, q k) / q i
  have hs (i : Fin n) : q i * s i = 1 + ∑ k, q k :=
    Nat.mul_div_cancel' ((reflexive_iff_weight_dvd q hq).1 href i)
  have hqj : 0 < q j := hq j
  let H := floorHeight q j b
  obtain ⟨y, hy, hsum⟩ := hidp H (by dsimp [H]; omega) (floorPoint q j b)
    (floorPoint_mem q j (s j) hqj (hs j) b hb)
  have hle (k : Fin H) : ∑ i, y k i - (s j : ℤ) * y k j ≤ 1 :=
    facet_bound q j (s j) (hs j) 1 (y k) (by simpa only [polytopeDilate_one] using hy k)
  have hzero : ∑ k, (1 - (∑ i, y k i - (s j : ℤ) * y k j)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm, ← Finset.mul_sum]
    simp only [hsum]
    dsimp [H]
    exact sub_eq_zero.mpr (floor_height q j (s j) hqj (hs j) b hb).2
  have hface (k : Fin H) : ∑ i, y k i - (s j : ℤ) * y k j = 1 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hle k))).1
      hzero k (Finset.mem_univ k)
    omega
  have hcone (k : Fin H) := on_facet_cone q j s hs (y k) (hy k) (hface k)
  have hsumj : ∑ k, -(y k j) = (b : ℤ) := by
    rw [Finset.sum_neg_distrib, hsum, floorPoint_at q j hqj b, neg_neg]
  obtain ⟨k, hk⟩ : ∃ k, y k j < 0 := by
    by_contra! hnonneg
    have h := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hnonneg k
    rw [hsum, floorPoint_at q j hqj b] at h
    omega
  let c := (-(y k j)).toNat
  have hcZ : (c : ℤ) = -(y k j) := Int.toNat_of_nonneg (by omega)
  have hcpos : 1 ≤ c := by omega
  have hcleZ : (c : ℤ) ≤ b := by
    rw [hcZ]
    exact hsumj ▸ Finset.single_le_sum
      (fun l _ => neg_nonneg.mpr (hcone l).1) (Finset.mem_univ k)
  have hcle : c ≤ b := by exact_mod_cast hcleZ
  have hbound (i : Fin n) :
      (q j : ℤ) * y k i - q i * y k j ≤
        (q j : ℤ) * floorPoint q j b i - q i * floorPoint q j b j := by
    have hsumC : ∑ l, ((q j : ℤ) * y l i - q i * y l j) =
        (q j : ℤ) * floorPoint q j b i - q i * floorPoint q j b j := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum]
    exact hsumC ▸ Finset.single_le_sum (fun l _ => (hcone l).2 i) (Finset.mem_univ k)
  have hsmall (i : Fin n) :
      (q j : ℤ) * floorPoint q j b i - q i * floorPoint q j b j < q j := by
    have hi : (b : ℤ) * q i < (q j : ℤ) * ((b * q i / q j : ℕ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (b * q i) hqj
    rw [floorPoint_at q j hqj b]
    dsimp [floorPoint]
    push_cast at hi
    nlinarith only [hi]
  have hyc : y k = floorPoint q j c := by
    apply floorPoint_unique q j hqj c
    intro i
    have hci := (hcone k).2 i
    have hbi := hbound i
    have hsi := hsmall i
    constructor <;> nlinarith only [hci, hbi, hsi, hcZ]
  have hz : (fun i => floorPoint q j b i - y k i) = floorPoint q j (b - c) := by
    apply floorPoint_unique q j hqj (b - c)
    intro i
    rw [Nat.cast_sub hcle]
    have hci := (hcone k).2 i
    have hbi := hbound i
    have hsi := hsmall i
    rw [floorPoint_at q j hqj b] at hbi hsi
    constructor <;> nlinarith only [hci, hbi, hsi, hcZ]
  have hcompat (i : Fin n) : b * q i / q j - c * q i / q j = (b - c) * q i / q j := by
    have hi := congrFun hz i
    rw [hyc] at hi
    change -((b * q i / q j : ℕ) : ℤ) - -((c * q i / q j : ℕ) : ℤ) =
      -(((b - c) * q i / q j : ℕ) : ℤ) at hi
    have hfloorle : c * q i / q j ≤ b * q i / q j :=
      Nat.div_le_div_right (Nat.mul_le_mul_right (q i) hcle)
    have heq : ((b * q i / q j : ℕ) : ℤ) - (c * q i / q j : ℕ) =
        ((b - c) * q i / q j : ℕ) := by omega
    rw [← Nat.cast_sub hfloorle] at heq
    exact_mod_cast heq
  have hcHeight : floorHeight q j c = 1 := by
    have h := (floor_height q j (s j) hqj (hs j) c hcpos).2
    rw [← hyc, hface k] at h
    exact_mod_cast h
  refine ⟨c, hcpos, ?_, fun i _ => hcompat i, hcHeight⟩
  by_contra hnot
  have : c = b := by omega
  have hbad : floorHeight q j b = 1 := by simpa only [this] using hcHeight
  omega

private theorem nonnegative_mem {n : ℕ} (q : Fin n → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin n → ℤ) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i ≤ m) :
    IsLatticePoint (polytopeDilate m (weightedSimplex q)) x := by
  apply cone_lattice_point q m hm x 0 (fun i => (x i : ℝ)) le_rfl
  · intro i
    exact_mod_cast hx i
  · simpa only [zero_add] using (show (∑ i, (x i : ℝ)) ≤ m by exact_mod_cast hsum)
  · intro i
    simp

private theorem subtract_on_facet {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (s : ℕ)
    (hqj : 0 < q j) (hs : q j * s = 1 + ∑ i, q i) (m : ℕ) (hm : 2 ≤ m)
    (x y : Fin n → ℤ) (hx : IsLatticePoint (polytopeDilate m (weightedSimplex q)) x)
    (hy : ∑ i, y i - (s : ℤ) * y j = 1) (hj : x j - y j ≤ 0)
    (hcone : ∀ i, 0 ≤ (q j : ℤ) * (x i - y i) - q i * (x j - y j)) :
    IsLatticePoint (polytopeDilate (m - 1) (weightedSimplex q)) (fun i => x i - y i) := by
  apply facet_cone_mem q j s hqj hs (m - 1) (by omega) _ hj hcone
  rw [Finset.sum_sub_distrib, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have h := facet_bound q j s hs m x hx
  linarith

private theorem floorPoint_le_of_cone {n : ℕ} (q : Fin n → ℕ) (j : Fin n)
    (hqj : 0 < q j) (b : ℕ) (x : Fin n → ℤ) (hj : x j = -(b : ℤ))
    (hcone : ∀ i, 0 ≤ (q j : ℤ) * x i - q i * x j) :
    ∀ i, floorPoint q j b i ≤ x i := by
  intro i
  have hi := hcone i
  rw [hj] at hi
  have hqjZ : (0 : ℤ) < q j := by exact_mod_cast hqj
  have h := (Int.le_ediv_iff_mul_le hqjZ).2
    (show -(x i) * (q j : ℤ) ≤ (b : ℤ) * q i by nlinarith only [hi])
  simpa only [floorPoint, Int.natCast_ediv, Int.natCast_mul, neg_neg] using neg_le_neg h

private theorem floorPoint_sub {n : ℕ} (q : Fin n → ℕ) (j : Fin n) (hqj : 0 < q j)
    (b c : ℕ) (hcb : c ≤ b)
    (hcompat : ∀ i ∈ Finset.univ.erase j,
      b * q i / q j - c * q i / q j = (b - c) * q i / q j) :
    (fun i => floorPoint q j b i - floorPoint q j c i) = floorPoint q j (b - c) := by
  funext i
  by_cases hij : i = j
  · subst i
    rw [floorPoint_at q j hqj b, floorPoint_at q j hqj c,
      floorPoint_at q j hqj (b - c), Nat.cast_sub hcb]
    ring
  · have h := hcompat i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    have hle : c * q i / q j ≤ b * q i / q j :=
      Nat.div_le_div_right (Nat.mul_le_mul_right (q i) hcb)
    have hZ := congrArg (fun k : ℕ => (k : ℤ)) h
    rw [Nat.cast_sub hle] at hZ
    change -((b * q i / q j : ℕ) : ℤ) - -((c * q i / q j : ℕ) : ℤ) =
      -(((b - c) * q i / q j : ℕ) : ℤ)
    omega

private theorem negative_vertex_mem {n : ℕ} (q : Fin n → ℕ) :
    IsLatticePoint (weightedSimplex q) (fun i => -(q i : ℤ)) := by
  simpa only [IsLatticePoint, weightedSimplex, Int.cast_neg, Int.cast_natCast] using
    (subset_convexHull ℝ _ (Or.inr rfl) : (fun i => -(q i : ℝ)) ∈ weightedSimplex q)

private theorem basis_vertex_mem {n : ℕ} (q : Fin n → ℕ) (i : Fin n) :
    IsLatticePoint (weightedSimplex q) (Pi.single i 1) := by
  change (fun k : Fin n => ((Pi.single i (1 : ℤ) : Fin n → ℤ) k : ℝ)) ∈ weightedSimplex q
  have heq : (fun k : Fin n => ((Pi.single i (1 : ℤ) : Fin n → ℤ) k : ℝ)) =
      (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    funext k
    simp only [Pi.single_apply]
    split_ifs <;> simp only [Int.cast_one, Int.cast_zero]
  rw [heq]
  exact subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)

private theorem subtract_lattice_point {n : ℕ} (q : Fin n → ℕ)
    (hq : ∀ i, 1 ≤ q i) (href : IsReflexive (weightedSimplex q))
    (hfloor : ∀ j, ∀ b : ℕ, 1 ≤ b → b < q j → 2 ≤ floorHeight q j b →
      ∃ c : ℕ, 1 ≤ c ∧ c < b ∧
        (∀ i ∈ Finset.univ.erase j,
          b * q i / q j - c * q i / q j = (b - c) * q i / q j) ∧
        floorHeight q j c = 1)
    (m : ℕ) (hm : 2 ≤ m) (x : Fin n → ℤ)
    (hx : IsLatticePoint (polytopeDilate m (weightedSimplex q)) x) :
    ∃ y : Fin n → ℤ, IsLatticePoint (weightedSimplex q) y ∧
      IsLatticePoint (polytopeDilate (m - 1) (weightedSimplex q)) (fun i => x i - y i) := by
  by_cases hpos : ∀ i, 0 ≤ x i
  · by_cases hnonzero : ∃ i, 0 < x i
    · obtain ⟨i, hi⟩ := hnonzero
      refine ⟨Pi.single i 1, basis_vertex_mem q i, ?_⟩
      apply nonnegative_mem q (m - 1) (by omega)
      · intro k
        by_cases hki : k = i
        · subst k
          simp only [Pi.single_eq_same]
          omega
        · simpa only [Pi.single_eq_of_ne hki, sub_zero] using hpos k
      · rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true]
        have h := simplex_sum_le q m x hx
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        omega
    · have hxzero : x = 0 := funext fun i => by
        have hi := hpos i
        have hnot : ¬0 < x i := fun h => hnonzero ⟨i, h⟩
        simp only [Pi.zero_apply]
        omega
      subst x
      refine ⟨0, ?_, ?_⟩
      · simpa only [polytopeDilate_one] using
          nonnegative_mem q 1 le_rfl 0 (by simp) (by simp)
      · apply nonnegative_mem q (m - 1) (by omega) _ (by simp)
        simp
  · obtain ⟨i, hi⟩ : ∃ i, x i < 0 := by simpa only [not_forall, not_le] using hpos
    have hqR (k : Fin n) : (0 : ℝ) < q k := by exact_mod_cast hq k
    obtain ⟨j, _, hjmin⟩ := Finset.exists_min_image Finset.univ
      (fun k : Fin n => (x k : ℝ) / q k) ⟨i, Finset.mem_univ i⟩
    have hjneg : x j < 0 := by
      have hji := hjmin i (Finset.mem_univ i)
      have hiR : (x i : ℝ) < 0 := by exact_mod_cast hi
      have hjR : (x j : ℝ) / q j < 0 := lt_of_le_of_lt hji (div_neg_of_neg_of_pos hiR (hqR i))
      have : (x j : ℝ) < 0 := by
        simpa only [zero_mul] using (div_lt_iff₀ (hqR j)).1 hjR
      exact_mod_cast this
    have hcone (k : Fin n) : 0 ≤ (q j : ℤ) * x k - q k * x j := by
      have h := (div_le_div_iff₀ (hqR j) (hqR k)).1 (hjmin k (Finset.mem_univ k))
      have : (0 : ℝ) ≤ (q j : ℝ) * (x k : ℝ) - q k * (x j : ℝ) := by nlinarith only [h]
      exact_mod_cast this
    let s := (1 + ∑ k, q k) / q j
    have hs : q j * s = 1 + ∑ k, q k :=
      Nat.mul_div_cancel' ((reflexive_iff_weight_dvd q hq).1 href j)
    have hqj : 0 < q j := hq j
    have hsZ : (q j : ℤ) * s = 1 + ∑ k, (q k : ℤ) := by exact_mod_cast hs
    by_cases hbig : x j + q j ≤ 0
    · refine ⟨fun k => -(q k : ℤ), negative_vertex_mem q, ?_⟩
      apply subtract_on_facet q j s hqj hs m hm x
      · exact hx
      · simp only [Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]
        nlinarith only [hsZ]
      · simpa only [sub_neg_eq_add] using hbig
      · intro k
        have heq : (q j : ℤ) * (x k - -(q k : ℤ)) - q k * (x j - -(q j : ℤ)) =
            (q j : ℤ) * x k - q k * x j := by ring
        rw [heq]
        exact hcone k
    · let b := (-(x j)).toNat
      have hbZ : (b : ℤ) = -(x j) := Int.toNat_of_nonneg (by omega)
      have hbj : x j = -(b : ℤ) := by omega
      have hbpos : 1 ≤ b := by omega
      have hblt : b < q j := by omega
      have hlower := floorPoint_le_of_cone q j hqj b x hbj hcone
      by_cases hextra : ∃ i, floorPoint q j b i < x i
      · obtain ⟨k, hk⟩ := hextra
        have hkj : k ≠ j := by
          intro heq
          subst k
          rw [floorPoint_at q j hqj b, hbj] at hk
          omega
        have hlower' (i : Fin n) :
            floorPoint q j b i ≤ x i - (Pi.single k (1 : ℤ) : Fin n → ℤ) i := by
          by_cases hik : i = k
          · subst i
            simp only [Pi.single_eq_same]
            omega
          · simpa only [Pi.single_eq_of_ne hik, sub_zero] using hlower i
        refine ⟨Pi.single k 1, basis_vertex_mem q k, ?_⟩
        apply subtract_on_facet q j s hqj hs m hm x
        · exact hx
        · simp [Pi.single_eq_of_ne hkj.symm]
        · simpa only [Pi.single_eq_of_ne hkj.symm, sub_zero] using hjneg.le
        · intro i
          have hi := floorPoint_cone q j hqj b i
          rw [floorPoint_at q j hqj b] at hi
          rw [Pi.single_eq_of_ne hkj.symm, sub_zero, hbj]
          nlinarith only [hi, mul_nonneg (Int.natCast_nonneg (q j))
            (sub_nonneg.mpr (hlower' i))]
      · have hxeq : x = floorPoint q j b := by
          funext i
          have hnot : ¬floorPoint q j b i < x i := fun h => hextra ⟨i, h⟩
          exact le_antisymm (le_of_not_gt hnot) (hlower i)
        obtain ⟨hHpos, -⟩ := floor_height q j s hqj hs b hbpos
        by_cases hHone : floorHeight q j b = 1
        · refine ⟨x, ?_, ?_⟩
          · rw [hxeq]
            simpa only [hHone, polytopeDilate_one] using
              floorPoint_mem q j s hqj hs b hbpos
          · apply nonnegative_mem q (m - 1) (by omega) _ (by simp)
            simp
        · obtain ⟨c, hcpos, hclt, hcompat, hcH⟩ := hfloor j b hbpos hblt (by omega)
          have hy : IsLatticePoint (weightedSimplex q) (floorPoint q j c) := by
            simpa only [hcH, polytopeDilate_one] using
              floorPoint_mem q j s hqj hs c hcpos
          refine ⟨floorPoint q j c, hy, ?_⟩
          apply subtract_on_facet q j s hqj hs m hm x
          · exact hx
          · have h := (floor_height q j s hqj hs c hcpos).2
            rw [hcH, Nat.cast_one] at h
            exact h.symm
          · rw [hbj, floorPoint_at q j hqj c]
            omega
          · intro i
            have heq := floorPoint_sub q j hqj b c hclt.le hcompat
            rw [← hxeq] at heq
            have hi := congrFun heq i
            have hj := congrFun heq j
            rw [hi, hj]
            exact floorPoint_cone q j hqj (b - c) i

private theorem idp_of_subtract {ι : Type*} [Fintype ι] (P : Set (ι → ℝ))
    (hsub : ∀ m : ℕ, 2 ≤ m → ∀ x : ι → ℤ,
      IsLatticePoint (polytopeDilate m P) x →
      ∃ y : ι → ℤ, IsLatticePoint P y ∧
        IsLatticePoint (polytopeDilate (m - 1) P) (fun i => x i - y i)) : HasIDP P := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm x hx
    rcases m with _ | m
    · omega
    rcases m with _ | m
    · refine ⟨fun _ => x, fun _ => ?_, fun i => ?_⟩
      · simpa only [Nat.zero_add, polytopeDilate_one] using hx
      · simp
    · obtain ⟨y, hy, hres⟩ := hsub (m + 1 + 1) (by omega) x hx
      have hres' : IsLatticePoint (polytopeDilate (m + 1) P) (fun i => x i - y i) := by
        simpa only [Nat.add_sub_cancel] using hres
      obtain ⟨z, hz, hsum⟩ := ih (m + 1) (by omega) (by omega) (fun i => x i - y i) hres'
      refine ⟨Fin.cons y z, ?_, ?_⟩
      · intro k
        exact Fin.cases hy hz k
      · intro i
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hsum]
        omega

/-- **Floor criterion for IDP of reflexive weighted simplices.** Let $q = (q_1, \dots, q_n)$ be
positive integers such that the weighted simplex
$\Delta_{(1,q)} = \operatorname{conv}(e_1, \dots, e_n, -\sum_i q_i e_i) \subseteq \mathbb{R}^n$ is
reflexive, and for each $j$ write $S_j = \sum_{i \ne j} q_i$. Then $\Delta_{(1,q)}$ has the
integer decomposition property if and only if the following holds for every $j$: for every
integer $b$ with $1 \le b < q_j$ and

$$b \lfloor (1 + S_j) / q_j \rfloor - \sum_{i \ne j} \lfloor b q_i / q_j \rfloor \ge 2$$

there is an integer $c$ with $1 \le c < b$ such that
$\lfloor b q_i / q_j \rfloor - \lfloor c q_i / q_j \rfloor = \lfloor (b - c) q_i / q_j \rfloor$
for every $i \ne j$ and

$$c \lfloor (1 + S_j) / q_j \rfloor - \sum_{i \ne j} \lfloor c q_i / q_j \rfloor = 1.$$

All differences are taken in the natural numbers, truncated at $0$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 4. -/
public theorem idp_reflexive_floor_characterization {n : ℕ} (q : Fin n → ℕ)
    (hq : ∀ i, 1 ≤ q i) (href : IsReflexive (weightedSimplex q)) :
    HasIDP (weightedSimplex q) ↔
      ∀ j, ∀ b : ℕ, 1 ≤ b → b < q j →
        2 ≤ b * ((1 + ∑ i ∈ Finset.univ.erase j, q i) / q j) -
          ∑ i ∈ Finset.univ.erase j, b * q i / q j →
        ∃ c : ℕ, 1 ≤ c ∧ c < b ∧
          (∀ i ∈ Finset.univ.erase j,
            b * q i / q j - c * q i / q j = (b - c) * q i / q j) ∧
          c * ((1 + ∑ i ∈ Finset.univ.erase j, q i) / q j) -
            ∑ i ∈ Finset.univ.erase j, c * q i / q j = 1
    := by
  constructor
  · intro hidp j b hb _ hheight
    exact floor_criterion_of_idp q hq href hidp j b hb hheight
  · intro hfloor
    exact idp_of_subtract (weightedSimplex q) (subtract_lattice_point q hq href hfloor)

end MetaMathlibExt
