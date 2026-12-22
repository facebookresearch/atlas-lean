/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Dyadic representation densities for two planes
-/

namespace DyadicTwoPlanes
open Finset
private abbrev V (n : ℕ) :=
  Fin 4 → Fin n

private abbrev U :=
  Fin 4 → ℕ

private def q (b : Bool) (v : U) : ℕ :=
  v 0 * v 1 + (if b then 4 else 1) * (v 2 ^ 2 + v 2 * v 3 + v 3 ^ 2)

private def red {n : ℕ} (v : V n) : U := fun i => (v i).val

private def reg (b : Bool) (v : U) : Bool :=
  decide (v 0 % 2 = 1 ∨ v 1 % 2 = 1 ∨ (b = false ∧ (v 2 % 2 = 1 ∨ v 3 % 2 = 1)))

private def num (b : Bool) (k t : ℕ) : ℕ :=
  ∑ v : V (2 ^ k), if q b (red v) ≡ t [MOD 2 ^ k] then 1 else 0

private def good (b : Bool) (k t : ℕ) : ℕ :=
  ∑ v : V (2 ^ k), if reg b (red v) ∧ q b (red v) ≡ t [MOD 2 ^ k] then 1 else 0

private def bad (b : Bool) (k t : ℕ) : ℕ :=
  ∑ v : V (2 ^ k), if reg b (red v) = false ∧ q b (red v) ≡ t [MOD 2 ^ k] then 1 else 0

private lemma parts (b : Bool) (k t : ℕ) : num b k t = good b k t + bad b k t := by
  unfold num good bad; rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
  cases reg b (red v) <;> simp

private def split {m n : ℕ} (e : Fin (n * m) ≃ Fin m × Fin n) : V (n * m) ≃ V m × V n :=
  (Equiv.piCongrRight (fun _ : Fin 4 => e)).trans (Equiv.arrowProdEquivProdArrow ..)

private lemma digitSum {m n : ℕ} (e : Fin 4 → (Fin (n * m) ≃ Fin m × Fin n))
    (f : V (n * m) → ℕ) :
    (∑ v : V (n * m), f v) = ∑ x : V m, ∑ w : V n, f (fun i => (e i).symm (x i, w i)) := by
  let E : V (n * m) ≃ V m × V n :=
    (Equiv.piCongrRight e).trans (Equiv.arrowProdEquivProdArrow ..)
  rw [← E.symm.sum_comp f, Fintype.sum_prod_type]; rfl

private def high {m n : ℕ} : Fin (n * m) ≃ Fin m × Fin n :=
  finProdFinEquiv.symm.trans (Equiv.prodComm ..)

private def parity (v : U) : V 2 := fun i => ⟨v i % 2, by omega⟩

private def grad (b : Bool) (v : U) : U :=
  let c := if b then 4 else 1
  ![v 1, v 0, c * (2 * v 2 + v 3), c * (v 2 + 2 * v 3)]

private def lin (b : Bool) (v : U) (w : V 2) : ℕ :=
  ∑ i, grad b v i * (w i).val

private lemma small (b : Bool) (v : U) (r : Fin 2) (h : reg b v) :
    (∑ w : V 2, if lin b v w % 2 = r.val then 1 else 0) = 8 := by
  have rem (w : V 2) : lin b v w % 2 = lin b (red (parity v)) w % 2 := by
    have e (i : Fin 4) : v i ≡ red (parity v) i [MOD 2] := (Nat.mod_modEq ..).symm
    have gr (i : Fin 4) : grad b v i ≡ grad b (red (parity v)) i [MOD 2] := by
      fin_cases i
      · exact e 1
      · exact e 0
      · exact (((e 2).mul_left 2).add (e 3)).mul_left _
      · exact ((e 2).add ((e 3).mul_left 2)).mul_left _
    unfold lin; rw [Fin.sum_univ_four, Fin.sum_univ_four]
    exact
      ((((gr 0).mul_right _).add ((gr 1).mul_right _)).add ((gr 2).mul_right _)).add
        ((gr 3).mul_right _)
  have re : reg b (red (parity v)) = true := by simpa [reg, red, parity] using h
  simp_rw [rem]
  exact
    (by decide +kernel :
        ∀ b : Bool,
          ∀ v : V 2,
            ∀ r : Fin 2,
              reg b (red v) = true →
                (∑ w : V 2, if lin b (red v) w % 2 = r.val then 1 else 0) = 8)
      b (parity v) r re

private lemma goodStep (b : Bool) (k t : ℕ) (hk : 0 < k) :
    good b (k + 1) t = 8 * good b k t := by
  let m := 2 ^ k; have pos : 0 < m := pow_pos (by decide) _
  obtain ⟨d, hd⟩ : 2 ∣ m := dvd_pow_self _ hk.ne'; unfold good
  rw [pow_succ', digitSum (fun _ => high), mul_sum]; apply sum_congr rfl; intro x _
  let v := red x; let V' (w : V 2) (i : Fin 4) : ℕ := v i + m * (w i).val
  have changeReg (w : V 2) : reg b (V' w) = reg b v := by
    have h (i : Fin 4) : (v i + m * (w i).val) % 2 = v i % 2 := by
      rw [hd, mul_assoc, Nat.add_mul_mod_self_left]
    simp only [reg, V', h]
  have pol (w : V 2) : q b (V' w) ≡ q b v + m * lin b v w [MOD 2 * m] := by
    have e : (m : ℤ) = 2 * d := by exact_mod_cast hd
    apply Nat.modEq_iff_dvd.mpr; refine ⟨-(d : ℤ) * q b (red w), ?_⟩
    dsimp [V', q, red, lin, grad]; rw [Fin.sum_univ_four]; cases b <;> dsimp
    · linear_combination
        -(m : ℤ) *
            ((w 0).val * (w 1).val + ((w 2).val : ℤ) ^ 2 + (w 2).val * (w 3).val +
              ((w 3).val : ℤ) ^ 2) *
          e
    · linear_combination
        -(m : ℤ) *
            ((w 0).val * (w 1).val +
              4 * (((w 2).val : ℤ) ^ 2 + (w 2).val * (w 3).val + ((w 3).val : ℤ) ^ 2)) *
          e
  change
    (∑ w : V 2, if reg b (V' w) = true ∧ q b (V' w) ≡ t [MOD 2 * m] then 1 else 0) =
      8 * (if reg b v = true ∧ q b v ≡ t [MOD m] then 1 else 0)
  by_cases hit : reg b v = true ∧ q b v ≡ t [MOD m]
  · obtain ⟨a, ha⟩ := Nat.modEq_iff_dvd.mp hit.2
    let r : Fin 2 := ⟨(a % 2).toNat, by omega⟩
    have rhs : 8 * (if reg b v = true ∧ q b v ≡ t [MOD m] then 1 else 0) = 8 := by
      simp [hit]
    rw [rhs]; trans (∑ w : V 2, if lin b v w % 2 = r.val then 1 else 0)
    swap
    · exact small b v r hit.1
    apply sum_congr rfl; intro w _; apply ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
    apply propext; rw [changeReg, and_iff_right hit.1]
    have z : (q b (V' w) ≡ t [MOD 2 * m]) ↔ q b v + m * lin b v w ≡ t [MOD 2 * m] :=
      ⟨fun h => (pol w).symm.trans h, fun h => (pol w).trans h⟩
    rw [z, Nat.modEq_iff_dvd]; push_cast
    rw [show (t : ℤ) - (q b v + m * (lin b v w) : ℤ) = m * (a - lin b v w) by
        linear_combination ha,
      mul_comm (2 : ℤ),
      Int.mul_dvd_mul_iff_left (show (m : ℤ) ≠ 0 by exact_mod_cast pos.ne'), ←
      Int.modEq_iff_dvd]
    change (lin b v w : ℤ) % 2 = a % 2 ↔ _; dsimp [r]; omega
  · simp only [hit, ite_false, mul_zero]; apply sum_eq_zero; intro w _; split_ifs with h
    · exfalso; apply hit; rw [changeReg] at h; refine ⟨h.1, ?_⟩
      have a := ((pol w).symm.trans h.2).of_dvd (dvd_mul_left m 2)
      simpa [Nat.ModEq, Nat.add_mul_mod_self_left] using a
    · rfl

private def low {m : ℕ} : Fin (4 * m) ≃ Fin m × Fin 4 := by
  let e : Fin m × Fin 4 ≃ (Fin 2 × Fin m) × Fin 2 :=
    ((Equiv.refl _).prodCongr (finProdFinEquiv (m := 2) (n := 2)).symm).trans
      { toFun := fun (x, a, b) => ((a, x), b), invFun := fun ((a, x), b) => (x, a, b),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact
    (e.trans
        ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans
          (finProdFinEquiv.trans (finCongr (by omega))))).symm

private def useLow (b : Bool) (i : Fin 4) : Bool :=
  decide (i.val < 2 ∨ b = false)

private def decomp (b : Bool) (i : Fin 4) {m : ℕ} : Fin (4 * m) ≃ Fin m × Fin 4 :=
  if useLow b i then low else high

private def mid (b : Bool) (m : ℕ) (x w : U) (i : Fin 4) : ℕ :=
  x i + m * (if useLow b i then w i / 2 else w i)

private def ins (b : Bool) (m : ℕ) (x w : U) (i : Fin 4) : ℕ :=
  if useLow b i then w i % 2 + 2 * mid b m x w i else mid b m x w i

private lemma enters (b : Bool) (i : Fin 4) {m : ℕ} (x : Fin m) (w : Fin 4) :
    ((decomp b i).symm (x, w)).val =
      (if useLow b i then w.val % 2 + 2 * (x.val + m * (w.val / 2))
      else x.val + m * w.val) :=
  by unfold decomp; split_ifs <;> rfl

private lemma isBad (b : Bool) (m : ℕ) (x w : U) :
    reg b (ins b m x w) = false ↔ reg b w = false := by
  cases b <;> simp [reg, ins, useLow, mid, Nat.add_mul_mod_self_left]

private lemma evenPoly (b : Bool) (m : ℕ) (x w : U) (h : reg b w = false) :
    q b (ins b m x w) = 4 * q false (mid b m x w) := by
  have two {t : ℕ} (h : ¬t % 2 = 1) : t % 2 = 0 := by omega
  cases b
  · have e : w 0 % 2 ≠ 1 ∧ w 1 % 2 ≠ 1 ∧ w 2 % 2 ≠ 1 ∧ w 3 % 2 ≠ 1 := by
      simpa [reg, not_or] using h
    simp [q, ins, useLow, two e.1, two e.2.1, two e.2.2.1, two e.2.2.2]; ring
  · have e : w 0 % 2 ≠ 1 ∧ w 1 % 2 ≠ 1 := by simpa [reg, not_or] using h
    simp [q, ins, useLow, two e.1, two e.2]; ring

private lemma badStep (b : Bool) (k t : ℕ) :
    bad b (k + 2) t = if 4 ∣ t then (if b then 64 else 16) * num false k (t / 4) else 0 := by
  let m := 2 ^ k; have size : 2 ^ (k + 2) = 4 * m := by rw [pow_add]; dsimp [m]; ring
  let W (n : ℕ) :=
    ∑ v : V n, if reg b (red v) = false ∧ q b (red v) ≡ t [MOD n] then 1 else 0
  change W (2 ^ (k + 2)) = _; rw [size]; dsimp only [W]
  rw [digitSum (fun i => decomp b i)]
  have vh (x : V m) (w : V 4) :
    red (fun i => (decomp b i).symm (x i, w i)) = ins b m (red x) (red w) := by
    funext i
    rw [show
        red (fun i => (decomp b i).symm (x i, w i)) i = ((decomp b i).symm (x i, w i)).val
        by rfl,
      enters]
    unfold ins mid; split_ifs <;> rfl
  have redMid (x w : U) : q false (mid b m x w) ≡ q false x [MOD m] := by
    have e (i : Fin 4) : mid b m x w i ≡ x i [MOD m] := by
      change (x i + m * _) % m = (x i) % m; rw [Nat.add_mul_mod_self_left]
    change _ ≡ x 0 * x 1 + 1 * (x 2 ^ 2 + x 2 * x 3 + x 3 ^ 2) [MOD m]
    exact
      ((e 0).mul (e 1)).add
        (((((e 2).pow 2).add ((e 2).mul (e 3))).add ((e 3).pow 2)).mul_left 1)
  have iff (x : V m) (w : V 4) :
    (reg b (ins b m (red x) (red w)) = false ∧
        q b (ins b m (red x) (red w)) ≡ t [MOD 4 * m]) ↔
      reg b (red w) = false ∧ 4 ∣ t ∧ q false (red x) ≡ t / 4 [MOD m] := by
    rw [isBad]; apply and_congr_right; intro h; rw [evenPoly _ _ _ _ h]
    have e := (redMid (red x) (red w)).mul_left' 4; constructor
    · intro u; have z := e.symm.trans u
      have d : 4 ∣ t :=
        Nat.modEq_zero_iff_dvd.mp
          ((z.of_dvd (dvd_mul_right 4 m)).symm.trans
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)))
      refine ⟨d, ?_⟩; apply Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0)
      rwa [Nat.mul_div_cancel' d]
    · rintro ⟨d, s⟩; apply e.trans; have z := s.mul_left' 4
      rwa [Nat.mul_div_cancel' d] at z
  have inner (x : V m) :
    (∑ w : V 4,
        if reg b (red w) = false ∧ 4 ∣ t ∧ q false (red x) ≡ t / 4 [MOD m] then 1
        else 0) =
      if 4 ∣ t then
        (if b then 64 else 16) * (if q false (red x) ≡ t / 4 [MOD m] then 1 else 0)
      else 0 := by
    have c :
      ∀ b : Bool,
        (∑ w : V 4, if reg b (red w) = false then 1 else 0) = (if b then 64 else 16) :=
      by decide +kernel
    by_cases hd : 4 ∣ t <;> by_cases h : q false (red x) ≡ t / 4 [MOD m] <;>
      simp [hd, h, c]
  simp only [vh, iff, inner]; by_cases h : 4 ∣ t
  · simp only [h, ite_true, num, ← mul_sum]; rfl
  · simp [h]

private def baseGood (b : Bool) (t : ℕ) : ℕ :=
  if b then (if t % 2 = 1 then 4 else 8) else (if t % 2 = 1 then 10 else 5)

private lemma regN (b : Bool) (k t : ℕ) : good b (k + 1) t = 8 ^ k * baseGood b t := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]; let r : Fin 2 := ⟨t % 2, by omega⟩
    have v : ∀ b : Bool, ∀ i : Fin 2, good b 1 i.val = baseGood b i.val := by
      decide +kernel
    have e : good b 1 t = good b 1 r.val := by
      unfold good; apply sum_congr rfl
      intro x _; apply ite_congr ?_ (fun _ => rfl) (fun _ => rfl); apply propext
      apply and_congr_right; intro _; change _ % 2 = t % 2 ↔ _ % 2 = (t % 2) % 2
      rw [Nat.mod_mod]
    rw [e, v]; simp [baseGood, r]
  | succ k ih => rw [goodStep _ _ _ (by omega), ih, pow_succ]; ring

private def beta (b : Bool) (k t : ℕ) : ℚ :=
  (num b k t : ℚ) / 8 ^ k

private lemma levelOne (b : Bool) (t : ℕ) :
    beta b 1 t =
      (if b then (if t % 2 = 1 then 1 / 2 else 3 / 2)
      else (if t % 2 = 1 then 5 / 4 else 3 / 4)) := by
  let r : Fin 2 := ⟨t % 2, by omega⟩
  have e : num b 1 t = num b 1 r.val := by
    unfold num; apply sum_congr rfl; intro x _
    apply ite_congr ?_ (fun _ => rfl) (fun _ => rfl); apply propext
    change _ % 2 = t % 2 ↔ _ % 2 = (t % 2) % 2; rw [Nat.mod_mod]
  have v :
    ∀ b : Bool,
      ∀ i : Fin 2,
        beta b 1 i.val =
          (if b then (if i.val % 2 = 1 then 1 / 2 else 3 / 2)
          else (if i.val % 2 = 1 then 5 / 4 else 3 / 4)) :=
    by decide +kernel
  unfold beta; rw [e]; exact (v b r).trans (by simp [r])

private lemma step (b : Bool) (k t : ℕ) :
    beta b (k + 2) t =
      (baseGood b t : ℚ) / 8 +
        (if 4 ∣ t then (if b then 1 else 1 / 4) * beta false k (t / 4) else 0) := by
  dsimp only [beta]; rw [parts, regN, badStep]
  split_ifs <;> push_cast <;> rw [pow_succ, pow_succ] <;> field_simp <;> ring

private lemma scaled (b : Bool) (k t : ℕ) :
    beta b (k + 2) (4 * t) =
      (if b then 1 else 5 / 8) + (if b then 1 else 1 / 4) * beta false k t := by
  rw [step]; have r : 4 * t % 2 = 0 := by omega
  cases b <;> norm_num [baseGood, r]

private lemma lowUnit (b : Bool) (k t : ℕ) (h : t % 2 = 1) :
    beta b (k + 1) t = (if b then 1 / 2 else 5 / 4) := by
  cases k with
  | zero => rw [levelOne]; simp [h]
  | succ k =>
    rw [step]; have nd : ¬4 ∣ t := by omega
    cases b <;> norm_num [baseGood, nd, h]

private lemma lowTwice (b : Bool) (k t : ℕ) (h : t % 2 = 1) :
    beta b (k + 2) (2 * t) = (if b then 1 else 5 / 8) := by
  rw [step]; have nd : ¬4 ∣ 2 * t := by omega
  cases b <;> norm_num [baseGood, nd]

private lemma it (s k t : ℕ) :
    beta false (2 * s + k) (4 ^ s * t) = 5 / 6 + (beta false k t - 5 / 6) / 4 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) + k = 2 * s + k + 2 by omega,
      show 4 ^ (s + 1) * t = 4 * (4 ^ s * t) by
    rw [pow_succ]; ring, scaled, ih]
    simp only [Bool.false_eq_true, ite_false]; rw [pow_succ]; field_simp; ring

private lemma evenV (s j u : ℕ) (h : u % 2 = 1) :
    beta true (2 * s + 2 + j + 1) (2 ^ (2 * s + 2) * u) = 11 / 6 + 5 / (12 * 4 ^ s) := by
  rw [show 2 * s + 2 + j + 1 = 2 * s + (j + 1) + 2 by omega,
    show 2 ^ (2 * s + 2) * u = 4 * (4 ^ s * u) by rw [pow_add, pow_mul]; ring, scaled, it,
    lowUnit _ _ _ h]
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul]; field_simp; ring

private lemma oddV (s j u : ℕ) (h : u % 2 = 1) :
    beta true (2 * s + 3 + j + 1) (2 ^ (2 * s + 3) * u) = 11 / 6 - 5 / (24 * 4 ^ s) := by
  rw [show 2 * s + 3 + j + 1 = 2 * s + (j + 2) + 2 by omega,
    show 2 ^ (2 * s + 3) * u = 4 * (4 ^ s * (2 * u)) by rw [pow_add, pow_mul]; ring,
    scaled, it, lowTwice _ _ _ h]
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul]; field_simp; ring

private lemma zeros (s : ℕ) :
    beta true (2 * s + 2) 0 = 11 / 6 + 1 / (6 * 4 ^ s) ∧
      beta true (2 * s + 3) 0 = 11 / 6 - 1 / (12 * 4 ^ s) := by
  have h (k : ℕ) :
    beta true (2 * s + k + 2) 0 = 1 + (5 / 6 + (beta false k 0 - 5 / 6) / 4 ^ s) := by
    simpa only [mul_zero, ite_true, one_mul] using
      (scaled true (2 * s + k) (4 ^ s * 0)).trans (by rw [it]; simp)
  constructor
  · have v := h 0; rw [Nat.add_zero, show beta false 0 0 = 1 by
    decide +kernel] at v
    rw [v]; field_simp; ring
  · have v := h 1; rw [show beta false 1 0 = 3 / 4 by
    decide +kernel] at v
    rw [show 2 * s + 3 = 2 * s + 1 + 2 by omega, v]; field_simp; ring

private lemma zeroLimit :
    Filter.Tendsto (fun k : ℕ => (beta true k 0 : ℝ)) Filter.atTop (nhds (11 / 6)) := by
  have powLim : Filter.Tendsto (fun s : ℕ => (1 / 4 : ℝ) ^ s) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply Metric.tendsto_atTop.mpr; intro ε e
  obtain ⟨N, h⟩ := Metric.tendsto_atTop.mp powLim ε e; refine ⟨2 * N + 2, ?_⟩; intro k hk
  let s := (k - 2) / 2; have le : N ≤ s := by dsimp [s]; omega
  have small : 1 / (4 : ℝ) ^ s < ε := by
    have a := h s le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_pow, one_pow] at a
    exact a
  have z : k = 2 * s + 2 ∨ k = 2 * s + 3 := by dsimp [s]; omega
  have pos : 0 < (4 : ℝ) ^ s := by positivity
  rcases z with z | z
  · rw [z, (zeros s).1, Real.dist_eq]; push_cast
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (by gcongr; linarith : 1 / (6 * 4 ^ s : ℝ) ≤ 1 / 4 ^ s) small
  · rw [z, (zeros s).2, Real.dist_eq]; push_cast
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (by gcongr; linarith : 1 / (12 * 4 ^ s : ℝ) ≤ 1 / 4 ^ s) small

private lemma atEight (t z : ℕ) (h : beta true 8 t = (z : ℚ) / 8 ^ 8) :
    num true 8 t = z := by
  unfold beta at h
  have e := (div_left_inj₀ (by norm_num : (8 : ℚ) ^ 8 ≠ 0)).mp h; exact_mod_cast e

/-- **Dyadic densities for a hyperbolic plane and a scaled anisotropic plane.**
For $xy+4(u^2+uv+v^2)\equiv m\pmod{2^k}$ count ordered vectors and
divide by $2^{3k}$. If $v=v_2(m)<k$, this normalized count is $1/2$ at
$v=0$ and $1$ at $v=1$. For $v=2s+2$ it is $11/6+5/(12\cdot4^s)$;
for $v=2s+3$ it is $11/6-5/(24\cdot4^s)$. It is independent of the
odd part. At zero it is $3/2$ for $k=1$, $11/6+1/(6\cdot4^s)$ for
$k=2s+2$, and $11/6-1/(12\cdot4^s)$ for $k=2s+3$. Its limit is $11/6$.

The derivative at two is nonzero when $x$ or $y$ is odd. A singular
solution with $4\mid m$ reduces to the unscaled form $xy+u^2+uv+v^2$.
For that form the only singular residue vector is zero. This gives a
recurrence with a factor of $1/4$ after normalization. At $k=8$ and
$m=0,1,2,4,8,16$ the raw counts are $30801920,8388608,16777216,37748736,
27262976,32505856$, respectively.

Source: J. Hanke, [Quadratic Forms and Automorphic Forms](https://swc-math.github.io/aws/2009/09HankeNotes.pdf#page=19),
Theorem 1.8.2, pp. 19–20, and Lemma 2.7.2, pp. 37–38. The notes give the
two dyadic blocks and density normalization. The mixed form and its counts
are derived here. -/
public theorem dyadic_densities_for_a_hyperbolic_plane_and_a_scaled_anisotropic_plane :
    let N (k m : ℕ) : ℕ :=
      ∑ v : Fin 4 → Fin (2 ^ k),
        if
            (v 0).val * (v 1).val +
                4 * ((v 2).val ^ 2 + (v 2).val * (v 3).val + (v 3).val ^ 2) ≡
              m [MOD 2 ^ k] then
          1
        else 0
    let d (k m : ℕ) : ℚ := (N k m : ℚ) / 8 ^ k
    (∀ k u : ℕ, u % 2 = 1 → d (k + 1) u = 1 / 2 ∧ d (k + 2) (2 * u) = 1) ∧
      (∀ s k u : ℕ,
          u % 2 = 1 →
            d (2 * s + 2 + k + 1) (2 ^ (2 * s + 2) * u) = 11 / 6 + 5 / (12 * 4 ^ s) ∧
              d (2 * s + 3 + k + 1) (2 ^ (2 * s + 3) * u) = 11 / 6 - 5 / (24 * 4 ^ s)) ∧
        d 1 0 = 3 / 2 ∧
          (∀ s : ℕ,
              d (2 * s + 2) 0 = 11 / 6 + 1 / (6 * 4 ^ s) ∧
                d (2 * s + 3) 0 = 11 / 6 - 1 / (12 * 4 ^ s)) ∧
            Filter.Tendsto (fun k : ℕ => (d k 0 : ℝ)) Filter.atTop (nhds (11 / 6)) ∧
              (∀ i : Fin 6,
                N 8 (![0, 1, 2, 4, 8, 16] i) =
                  ![30801920, 8388608, 16777216, 37748736, 27262976, 32505856] i) := by
  intro N d
  refine
    ⟨fun k u h => ⟨lowUnit true k u h, lowTwice true k u h⟩, fun s k u h =>
      ⟨evenV s k u h, oddV s k u h⟩, by decide +kernel, zeros, zeroLimit, ?_⟩
  intro i; change num true 8 _ = _; apply atEight; fin_cases i
  · convert (zeros 3).1 using 1 <;> norm_num
  · convert lowUnit true 7 1 (by decide) using 1 <;> norm_num
  · convert lowTwice true 6 1 (by decide) using 1 <;> norm_num
  · convert evenV 0 5 1 (by decide) using 1 <;> norm_num
  · convert oddV 0 4 1 (by decide) using 1 <;> norm_num
  · convert evenV 1 3 1 (by decide) using 1 <;> norm_num


end DyadicTwoPlanes
