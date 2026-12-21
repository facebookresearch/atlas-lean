/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FrobeniusCollisionCountsOnThickenedPolynomialFactors

import Mathlib.FieldTheory.Finite.Extension
import Mathlib

open Polynomial Finset

example :
    let factors : Fin 4 → (ZMod 2)[X] :=
      ![X, X ^ 2 + X + 1, X ^ 3 + X + 1, X ^ 4 + X + 1]
    let e : Fin 4 → ℕ := ![9, 5, 3, 2]
    let f := ∏ i, factors i ^ e i
    let hit (s k : ℕ) (x : AdjoinRoot f) := x ^ (2 ^ (s + k)) = x ^ (2 ^ s)
    (∀ s k : ℕ, 0 < k → (hit s k (AdjoinRoot.root f) ↔ 4 ≤ s ∧ 12 ∣ k)) ∧
      Nat.card {x : AdjoinRoot f // hit 4 12 x ∧ ¬hit 3 12 x ∧ ¬hit 4 6 x ∧ ¬hit 4 4 x} =
        19327352832 := by
  intro factors
  have twoZero : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [Polynomial.C_ofNat, map_zero] using
      congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) (by decide : (2 : ZMod 2) = 0)
  have degrees (i : Fin 4) : (factors i).natDegree = ![1, 2, 3, 4] i := by
    fin_cases i <;> dsimp [factors] <;> compute_degree <;> decide
  have monicF (i : Fin 4) : (factors i).Monic := by
    fin_cases i <;> dsimp [factors] <;> monicity <;> decide
  have irrF (i : Fin 4) : Irreducible (factors i) := by
    fin_cases i
    · apply Polynomial.irreducible_of_degree_eq_one
      dsimp [factors]; compute_degree; decide
    · apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      · rw [degrees]; decide
      · intro x; change (X ^ 2 + X + 1 : (ZMod 2)[X]).eval x ≠ 0
        simp only [eval_X, eval_pow, eval_add, eval_one]
        exact (by decide +kernel : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0) x
    · apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      · rw [degrees]; decide
      · intro x; change (X ^ 3 + X + 1 : (ZMod 2)[X]).eval x ≠ 0
        simp only [eval_X, eval_pow, eval_add, eval_one]
        exact (by decide +kernel : ∀ x : ZMod 2, x ^ 3 + x + 1 ≠ 0) x
    · change Irreducible (factors 3)
      have h : (factors 3).natDegree = 4 := degrees 3
      apply (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (by rw [h]; decide)).mpr
      rw [h, Nat.card_zmod]
      constructor
      · use X ^ 12 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X
        change X ^ 16 - X = (X ^ 4 + X + 1) * _
        linear_combination ((-1) * X ^ 1 + (-1) * X ^ 2 + (-1) * X ^ 3 + (-1) * X ^ 4 + (-1) * X
          ^ 6 + (-1) * X ^ 8 + (-1) * X ^ 9 + (-1) * X ^ 12 + (-1) * X ^ 5 + (-1) * X ^ 7 + (-1)
          * X ^ 10 + (-1) * X ^ 13) * twoZero
      · intro m D H
        have L : m = 1 ∨ m = 2 := by
          let j : Fin 5 := ⟨m, by have := Nat.le_of_dvd (by decide : 0 < 4) D; omega⟩
          exact (by decide : ∀ j : Fin 5, j.val ∣ 4 → j.val ≠ 4 → j.val = 1 ∨ j.val = 2) j D H
        rcases L with rfl | rfl
        · use 1, X ^ 2 + X + 1
          change _ * (X ^ 4 + X + 1) + _ * (X ^ 2 - X) = 1
          linear_combination ((1) * X ^ 4) * twoZero
        · use 1, 1
          change _ * (X ^ 4 + X + 1) + _ * (X ^ 4 - X) = 1
          linear_combination ((1) * X ^ 4) * twoZero
  have different : Function.Injective factors := by
    intro i j H; have W := congrArg (fun f : (ZMod 2)[X] => ![f.coeff 0, f.coeff 1, f.coeff 2,
      f.coeff 3, f.coeff 4]) H
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [factors,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one] at W)
  classical
  intro e f hit
  let E (s k : ℕ) := ∑ i : Fin 4, ( (factors i).natDegree * (e i - ((e i - 1) / (2 ^ s) + 1)) +
    (factors i).natDegree.gcd k)
  have mon : f.Monic := monic_prod_of_monic _ _ fun i _ ↦ (monicF i).pow _
  let finiteQ : Finite (AdjoinRoot f) :=
    Finite.of_equiv _ (AdjoinRoot.powerBasisAux' mon).equivFun.symm.toEquiv
  let ft := Fintype.ofFinite (AdjoinRoot f)
  let C (s k : ℕ) := Finset.univ.filter (hit s k)
  let both (s k : ℕ) (H : 0 < k) :=
    MetaMathlibExt.frobenius_collision_counts_on_thickened_polynomial_factors
      (ZMod 2) 4 factors monicF irrF different e (by intro i; fin_cases i <;> decide) s k H
  have count (s k : ℕ) (H : 0 < k) : (C s k).card = 2 ^ E s k := by
    have W := (both s k H).1
    change Nat.card {x : AdjoinRoot f // hit s k x} = 2 ^ E s k at W
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using W
  have per (s k : ℕ) (x : AdjoinRoot f) :
      hit s k x ↔ Function.minimalPeriod (fun z : AdjoinRoot f ↦ z ^ 2) (x ^ (2 ^ s)) ∣ k := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    have it (k : ℕ) (z : AdjoinRoot f) : (fun a : AdjoinRoot f ↦ a ^ 2)^[k] z = z ^ (2 ^ k) := by
      induction k generalizing z with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply, ih, ← pow_mul, pow_succ']
    change _ ↔ (fun a : AdjoinRoot f ↦ a ^ 2)^[k] _ = _
    rw [it, ← pow_mul, ← pow_add]
  constructor
  · intro s k H
    change (AdjoinRoot.root f) ^ (2 ^ (s + k)) = (AdjoinRoot.root f) ^ (2 ^ s) ↔ _
    have W := (both s k H).2
    change (AdjoinRoot.root f) ^ (2 ^ (s + k)) = (AdjoinRoot.root f) ^ (2 ^ s) ↔
      ∀ i, e i ≤ 2 ^ s ∧ (factors i).natDegree ∣ k at W
    rw [W]
    constructor
    · intro G
      have A := (G 0).1
      change 9 ≤ 2 ^ s at A
      have D2 := (G 1).2
      have D3 := (G 2).2
      have D4 := (G 3).2
      rw [degrees] at D2 D3 D4
      change 2 ∣ k at D2
      change 3 ∣ k at D3
      change 4 ∣ k at D4
      refine ⟨?_, ?_⟩
      · by_contra! B; interval_cases s <;> norm_num at A
      · exact Nat.lcm_dvd D3 D4
    · rintro ⟨S, D⟩ i
      have M : 16 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) S
      rw [degrees]
      fin_cases i <;> constructor <;>
        first | exact dvd_trans (by decide) D | (dsimp [e]; omega)
  · have enum (s k : ℕ) (H : 0 < k) : (C s k).card = 2 ^ E s k := count s k H
    let D (k : ℕ) := C 4 k \ C 3 k
    have sub (k : ℕ) : C 3 k ⊆ C 4 k := by
      intro x h; have T : hit 3 k x := (Finset.mem_filter.mp h).2
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      change x ^ (2 ^ (4 + k)) = x ^ (2 ^ 4)
      change x ^ (2 ^ (3 + k)) = x ^ (2 ^ 3) at T
      have L : (2 : ℕ) ^ (4 + k) = 2 ^ (3 + k) * 2 := by
        rw [show 4 + k = 3 + k + 1 by omega, pow_succ]
      calc _ = (x ^ (2 ^ (3 + k))) ^ 2 := by rw [L, pow_mul]
           _ = _ := congrArg (fun z ↦ z ^ 2) T |>.trans (by rw [← pow_mul]; rfl)
    have delta (k : ℕ) (H : 0 < k) : (D k).card = 2 ^ E 4 k - 2 ^ E 3 k := by
      change (C 4 k \ C 3 k).card = _
      rw [Finset.card_sdiff_of_subset (sub k), enum _ _ H, enum _ _ H]
    have restrict (k : ℕ) (H : k ∣ 12) : D k = D 12 ∩ C 4 k := by
      ext x
      simp only [D, C, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, per]
      let g := fun z : AdjoinRoot f ↦ z ^ 2
      have L : (x ^ (2 ^ 3)) ^ 2 = x ^ (2 ^ 4) := by rw [← pow_mul]; rfl
      have inj : ∀ m : ℕ, hit 3 12 x → hit 4 m x → hit 3 m x := by
        intro m T S
        let y := x ^ (2 ^ 3)
        have py : Function.IsPeriodicPt g 12 y := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
          ((per 3 12 x).mp T)
        have eq : Function.minimalPeriod g (g y) = Function.minimalPeriod g y :=
          Function.minimalPeriod_apply ⟨12, by decide, py⟩
        apply (per 3 m x).mpr
        rw [← eq]
        simpa only [g, y, L] using (per 4 m x).mp S
      constructor
      · rintro ⟨A, B⟩
        refine ⟨⟨A.trans H, ?_⟩, A⟩
        intro T
        exact B ((per 3 k x).mp (inj k ((per 3 12 x).mpr T) ((per 4 k x).mpr A)))
      · rintro ⟨⟨_, B⟩, A⟩
        exact ⟨A, fun V ↦ B (V.trans H)⟩
    have incl (k : ℕ) (H : k ∣ 12) : D k ⊆ D 12 := by
      rw [restrict k H]; exact Finset.inter_subset_left
    have inter : D 6 ∩ D 4 = D 2 := by
      rw [restrict 6 (by decide), restrict 4 (by decide), restrict 2 (by decide)]
      ext x
      simp only [Finset.mem_inter, C, Finset.mem_filter, Finset.mem_univ, true_and, per]
      constructor
      · rintro ⟨⟨A, B⟩, _, T⟩; exact ⟨A, Nat.dvd_gcd B T⟩
      · rintro ⟨A, B⟩; exact ⟨⟨A, B.trans (by decide)⟩, A, B.trans (by decide)⟩
    have F : Finset.univ.filter (fun x : AdjoinRoot f ↦
        hit 4 12 x ∧ ¬hit 3 12 x ∧ ¬hit 4 6 x ∧ ¬hit 4 4 x) = D 12 \ (D 6 ∪ D 4) := by
      ext x
      rw [restrict 6 (by decide), restrict 4 (by decide)]
      have logic (a b c d : Prop) :
          (a ∧ ¬b ∧ ¬c ∧ ¬d) ↔ ((a ∧ ¬b) ∧ ¬(((a ∧ ¬b) ∧ c) ∨ ((a ∧ ¬b) ∧ d))) := by tauto
      simp only [D, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_union, Finset.mem_inter]
      exact logic _ _ _ _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, F, Finset.card_sdiff_of_subset
      (Finset.union_subset (incl 6 (by decide)) (incl 4 (by decide)))]
    have V := Finset.card_union_add_card_inter (D 6) (D 4)
    rw [inter, delta 6 (by decide), delta 4 (by decide), delta 2 (by decide)] at V
    rw [delta 12 (by decide)]
    have W (s k : ℕ) : E s k = ∑ i : Fin 4,
        (![1, 2, 3, 4] i * (e i - ((e i - 1) / (2 ^ s) + 1)) + ((![1, 2, 3, 4] i : ℕ).gcd k)) := by
      dsimp [E]; simp_rw [degrees]
    let N (s k : ℕ) := 2 ^ (∑ i : Fin 4,
      (![1, 2, 3, 4] i * (![9, 5, 3, 2] i - ((![9, 5, 3, 2] i - 1) / (2 ^ s) + 1)) +
        ((![1, 2, 3, 4] i : ℕ).gcd k)))
    have Eeq (s k : ℕ) : 2 ^ E s k = N s k := by rw [W]
    simp only [Eeq] at V ⊢
    have n6 : N 4 6 - N 3 6 = 8589934592 := by decide +kernel
    have n4 : N 4 4 - N 3 4 = 8589934592 := by decide +kernel
    have n2 : N 4 2 - N 3 2 = 2147483648 := by decide +kernel
    have n12 : N 4 12 - N 3 12 = 34359738368 := by decide +kernel
    rw [n6, n4, n2] at V
    rw [n12]
    omega
