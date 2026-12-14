/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Classify integral returns of conjugated squaring -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def N (n : ℕ) : ℕ :=
  2 ^ n

private def entry (d : ℕ) (a b : ℤ) : ℤ :=
  (b - (d : ℤ) * a) / (a - b)

private def point (d n : ℕ) (a b : ℤ) : ℤ × ℤ :=
  (entry d a b, entry d (a ^ (N n)) (b ^ (N n)))

private def returnC (d n : ℕ) (x y : ℤ) : Prop :=
  x ≠ -1 ∧ x ≠ -(d : ℤ) ∧ (x + 1) ^ (N n) * (y + (d : ℤ)) = (x + (d : ℤ)) ^ (N n) * (y + 1)

private def allowed (n A B : ℕ) : Bool :=
  decide (0 < B ∧ B < A ∧ A.Coprime B ∧ A ^ (N n) - B ^ (N n) ≤ 512)

private def pool (n : ℕ) : List (ℕ × ℕ) :=
  (List.range 257).flatMap
    (fun A ↦ ((List.range A).filter (allowed n A)).map (fun B ↦ (A, B)))

private def arr (a b : ℕ) : List (ℤ × ℤ) :=
  [((a : ℤ), (b : ℤ)), (-(a : ℤ), b), ((b : ℤ), a), (-(b : ℤ), a)]

private def buildC (d n : ℕ) (l : List (ℕ × ℕ)) : Finset (ℤ × ℤ) :=
  (l.flatMap
      (fun z ↦
        if (d - 1) % (z.1 ^ (N n) - z.2 ^ (N n)) = 0 then
          (arr z.1 z.2).map (fun ab ↦ point d n ab.1 ab.2)
        else [])).toFinset

private def sol (d n : ℕ) : Finset (ℤ × ℤ) :=
  buildC d n (pool n)

private def totalC (n : ℕ) : ℕ :=
  ((List.range 512).map (fun u ↦ (sol (u + 2) n).card)).sum

private def parameters (n : ℕ) : ℕ :=
  (List.range 512).countP (fun u ↦ decide (0 < (sol (u + 2) n).card))

private theorem copDivide (d a b : ℤ) (hc : IsCoprime a b) :
    (a - b) ∣ b - d * a ↔ (a - b) ∣ d - 1 := by
  obtain ⟨u, v, id⟩ := hc;
  have co : IsCoprime (a - b) a := ⟨-v, u + v, by linear_combination id⟩
  constructor
  · rintro ⟨v, h⟩; apply co.dvd_of_dvd_mul_right; refine ⟨-v - 1, ?_⟩; linear_combination -h
  · rintro ⟨v, h⟩; refine ⟨-v * a - 1, ?_⟩; linear_combination -a * h

private theorem roundTrip {d : ℕ} {a b : ℤ} (_hne : a ≠ b) (h : (a - b) ∣ b - (d : ℤ) * a) :
    a * (entry d a b + d) = b * (entry d a b + 1) := by
  have e := Int.ediv_mul_cancel h
  unfold entry; linear_combination e

private theorem solveX (d : ℕ) (a b x : ℤ) (hne : a ≠ b) (e : a * (x + d) = b * (x + 1)) :
    x = entry d a b := by
  unfold entry; symm
  apply Int.ediv_eq_of_eq_mul_left (sub_ne_zero.mpr hne); linear_combination -e

private theorem nextGap (A B m : ℕ) (h : B ≤ A) :
    A ^ (m + 1) - B ^ (m + 1) = (A ^ m - B ^ m) * A + B ^ m * (A - B) := by
  have z := Nat.pow_le_pow_left h m; have mult := Nat.mul_le_mul z h; rw [pow_succ, pow_succ];
  zify [z, h, mult]; ring

private theorem grow (A B m : ℕ) (hab : B < A) (hb : 0 < B) : 2 ^ m ≤ (A ^ m - B ^ m) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nextGap _ _ _ hab.le, pow_succ]
    have u := Nat.mul_le_mul_left (A ^ m - B ^ m) (show 2 ≤ A by omega);
    have v := Nat.mul_le_mul (Nat.one_le_pow m B hb) (show 1 ≤ A - B by omega); omega

private theorem boundA (A B m : ℕ) (hab : B < A) (hb : 0 < B) (hm : 2 ≤ m) :
    2 * A ≤ A ^ m - B ^ m + 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction t with
  | zero =>
    simp only [Nat.add_zero, pow_two];
    have l := Nat.mul_self_le_mul_self (show B ≤ A - 1 by omega);
    have e : (A - 1) * (A - 1) + 2 * A = A * A + 1 := by zify [show 1 ≤ A by omega]; ring
    omega
  | succ t ih =>
    rw [show 2 + (t + 1) = (2 + t) + 1 by omega, nextGap _ _ _ hab.le]
    have z := Nat.mul_le_mul_left (A ^ (2 + t) - B ^ (2 + t)) (show 1 ≤ A by omega); omega

private theorem evenN {n : ℕ} (hn : 0 < n) : Even (N n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; unfold N; rw [pow_succ];
  exact ⟨2 ^ k, by omega⟩

private theorem powerAbs {n : ℕ} (hn : 0 < n) (a : ℤ) :
    ((a.natAbs : ℤ) ^ (N n)) = a ^ (N n) := by rw [Int.natCast_natAbs, (evenN hn).pow_abs]

private theorem deltaAbs {A B n : ℕ} {a b : ℤ} (hn : 0 < n) (hB : B < A)
    (ab : (a.natAbs = A ∧ b.natAbs = B) ∨ (a.natAbs = B ∧ b.natAbs = A)) :
    (a ^ (N n) - b ^ (N n)).natAbs = A ^ (N n) - B ^ (N n) := by
  have hb := Nat.pow_le_pow_left hB.le (N n); apply Int.ofNat_inj.mp;
  rw [Int.natCast_natAbs, Int.natCast_sub hb, Int.natCast_pow, Int.natCast_pow, ←
    powerAbs hn a, ← powerAbs hn b];
  rcases ab with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
  · apply abs_of_nonneg; exact sub_nonneg.mpr (by exact_mod_cast hb)
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hb))]; ring

private theorem memPool (A B n : ℕ) : (A, B) ∈ pool n ↔ A ≤ 256 ∧ allowed n A B = true := by
  unfold pool; constructor
  · intro h; obtain ⟨a, ha, b⟩ := List.mem_flatMap.mp h;
    obtain ⟨v, hv, e⟩ := List.mem_map.mp b; obtain rfl : a = A := congrArg Prod.fst e;
    obtain rfl : v = B := congrArg Prod.snd e;
    exact ⟨by have z := List.mem_range.mp ha; omega, (List.mem_filter.mp hv).2⟩
  · rintro ⟨ha, h⟩; have hh := of_decide_eq_true h;
    change 0 < B ∧ B < A ∧ A.Coprime B ∧ _ at hh;
    exact
      List.mem_flatMap.mpr
        ⟨A, List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨List.mem_range.mpr hh.2.1, h⟩, rfl⟩⟩

private theorem memBuild {d n : ℕ} {x y : ℤ} :
    (x, y) ∈ sol d n ↔
      ∃ A B : ℕ,
        (A, B) ∈ pool n ∧
          A ^ (N n) - B ^ (N n) ∣ d - 1 ∧
            ∃ a b : ℤ, (a, b) ∈ arr A B ∧ point d n a b = (x, y) := by
  unfold sol buildC; simp only [List.mem_toFinset, List.mem_flatMap]; constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩; by_cases yes : (d - 1) % (a ^ (N n) - b ^ (N n)) = 0
    · rw [ite_eq_left yes] at h; obtain ⟨⟨x, y⟩, hh, he⟩ := List.mem_map.mp h;
      exact ⟨a, b, hab, Nat.dvd_of_mod_eq_zero yes, x, y, hh, he⟩
    · rw [ite_eq_right yes] at h; contradiction
  · rintro ⟨a, b, hab, dv, x, y, hh, he⟩; refine ⟨(a, b), hab, ?_⟩;
    rw [ite_eq_left (Nat.mod_eq_zero_of_dvd dv)]; exact List.mem_map.mpr ⟨(x, y), hh, he⟩

private theorem returns (d n : ℕ) (hd : 2 ≤ d) (top : d ≤ 513) (hn : 0 < n) (x y : ℤ) :
    returnC d n x y ↔ (x, y) ∈ sol d n := by
  rw [memBuild]; constructor
  · rintro ⟨hx, hpole, hret⟩; let t : ℚ := ((x + 1 : ℤ) : ℚ) / ((x + (d : ℤ) : ℤ) : ℚ);
    let a : ℤ := t.num; let b : ℤ := (t.den : ℤ)
    have bp : 0 < b := by change 0 < (t.den : ℤ); exact_mod_cast t.den_pos
    have nz : x + (d : ℤ) ≠ 0 := by omega
    have ab : a * (x + (d : ℤ)) = b * (x + 1) := by
      have eq := Rat.mul_den_eq_num t;
      change ((x + 1 : ℤ) : ℚ) / ((x + (d : ℤ) : ℤ) : ℚ) * (b : ℚ) = (a : ℚ) at eq;
      have z : ((x + (d : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nz
      field_simp [z] at eq;
      exact_mod_cast
        (show (a : ℚ) * ((x + (d : ℤ) : ℤ) : ℚ) = (b : ℚ) * ((x + 1 : ℤ) : ℚ) by linarith)
    have cop : IsCoprime a b := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      change a.natAbs.Coprime ((t.den : ℤ).natAbs);
      simpa only [Int.natAbs_natCast] using t.reduced
    have an : a ≠ 0 := by
      intro h; rw [h, zero_mul] at ab
      rcases mul_eq_zero.mp ab.symm with z | z <;> omega
    have m := N n;
    have hpow : a ^ (N n) * (x + (d : ℤ)) ^ (N n) = b ^ (N n) * (x + 1) ^ (N n) := by
      simpa only [mul_pow] using congrArg (fun z : ℤ ↦ z ^ (N n)) ab
    have ret : a ^ (N n) * (y + (d : ℤ)) = b ^ (N n) * (y + 1) := by
      apply mul_right_cancel₀ (pow_ne_zero (N n) nz);
      linear_combination (y + (d : ℤ)) * hpow + (b ^ (N n)) * hret
    have ne : a ^ (N n) ≠ b ^ (N n) := by
      intro he; rw [he] at ret
      have gg := mul_left_cancel₀ (pow_ne_zero _ (ne_of_gt bp)) ret; omega
    have abne : a ≠ b := fun h ↦ ne (congrArg (fun z : ℤ ↦ z ^ (N n)) h)
    have absne : a.natAbs ≠ b.natAbs := by
      intro he; apply ne
      rw [← powerAbs hn a, ← powerAbs hn b, he]
    let A := max a.natAbs b.natAbs; let B := min a.natAbs b.natAbs
    have ori : (a.natAbs = A ∧ b.natAbs = B) ∨ (a.natAbs = B ∧ b.natAbs = A) := by
      unfold A B
      rcases le_total a.natAbs b.natAbs with h | h <;> simp [h]
    have hab : B < A := by rcases ori with ⟨v, w⟩ | ⟨v, w⟩ <;> dsimp [A, B] at * <;> omega
    have posB : 0 < B := lt_min (Int.natAbs_pos.mpr an) (Int.natAbs_pos.mpr bp.ne')
    have g : A.Coprime B := by
      have t := Int.isCoprime_iff_nat_coprime.mp cop
      rcases ori with ⟨v, w⟩ | ⟨v, w⟩ <;>
        first
        | exact v ▸ w ▸ t
        | exact w ▸ v ▸ t.symm
    have divI : a ^ (N n) - b ^ (N n) ∣ (d : ℤ) - 1 :=
      (copDivide _ _ _ cop.pow).mp ⟨y, by linear_combination -ret⟩
    have nd : A ^ (N n) - B ^ (N n) ∣ d - 1 := by
      have z := Int.natAbs_dvd_natAbs.mpr divI; rw [deltaAbs hn hab ori] at z;
      have e : ((d : ℤ) - 1).natAbs = d - 1 := by omega
      simpa only [e] using z
    have L := Nat.le_of_dvd (show 0 < d - 1 by omega) nd;
    have hm : 2 ≤ N n := Nat.pow_le_pow_right (by
    decide : 0 < (2 : ℕ)) hn
    have bound := boundA A B (N n) hab posB hm
    have ord : (a, b) ∈ arr A B := by
      have be := Int.natAbs_of_nonneg bp.le
      rcases ori with ⟨v, w⟩ | ⟨v, w⟩ <;> rcases Int.natAbs_eq_iff.mp v with pa | pa <;>
          rw [pa, ← be, w] <;>
        simp [arr]
    exact
      ⟨A, B, (memPool _ _ _).mpr ⟨by omega, decide_eq_true ⟨posB, hab, g, by omega⟩⟩, nd, a,
        b, ord, Prod.ext (solveX d a b x abne ab).symm (solveX d _ _ y ne ret).symm⟩
  · rintro ⟨A, B, hm, dv, a, b, hab, pt⟩;
    have ha := of_decide_eq_true ((memPool _ _ _).mp hm).2;
    change 0 < B ∧ B < A ∧ A.Coprime B ∧ _ at ha
    have o : (a.natAbs = A ∧ b.natAbs = B) ∨ (a.natAbs = B ∧ b.natAbs = A) := by
      simp only [arr, List.mem_cons, List.not_mem_nil, or_false] at hab;
      rcases hab with h | h | h | h <;> cases h <;> simp
    have cp : IsCoprime a b := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      rcases o with ⟨v, w⟩ | ⟨v, w⟩ <;> rw [v, w] <;>
        first
        | exact ha.2.2.1
        | exact ha.2.2.1.symm
    have pos : A ^ (N n) - B ^ (N n) > 0 :=
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_left ha.2.1 (pow_ne_zero _ (by decide)))
    have de := deltaAbs hn ha.2.1 o;
    have ne : a ^ (N n) ≠ b ^ (N n) := by
      intro h; rw [h, sub_self, Int.natAbs_zero] at de
      omega
    have nz : a ≠ b := fun h ↦ ne (congrArg (fun v : ℤ ↦ v ^ (N n)) h)
    have dd : a ^ (N n) - b ^ (N n) ∣ (d : ℤ) - 1 := by
      apply Int.natAbs_dvd_natAbs.mp; rw [de];
      have e : ((d : ℤ) - 1).natAbs = d - 1 := by omega
      simpa only [e] using dv
    have ab :=
      roundTrip (d := d) nz
        ((copDivide _ _ _ cp).mpr (dvd_trans (sub_dvd_pow_sub_pow _ _ _) dd));
    have ret := roundTrip (d := d) ne ((copDivide _ _ _ cp.pow).mpr dd)
    have e1 := congrArg Prod.fst pt; have e2 := congrArg Prod.snd pt;
    change entry d a b = x at e1; change entry d (a ^ (N n)) (b ^ (N n)) = y at e2;
    rw [e1] at ab; rw [e2] at ret
    have an : a ≠ 0 := by
      intro h
      rcases o with ⟨v, w⟩ | ⟨v, w⟩ <;> rw [h, Int.natAbs_zero] at v <;> omega
    have bn : b ≠ 0 := by
      intro h
      rcases o with ⟨v, w⟩ | ⟨v, w⟩ <;> rw [h, Int.natAbs_zero] at w <;> omega
    have pole : x ≠ -(d : ℤ) := by
      rintro rfl; simp only [neg_add_cancel, mul_zero] at ab
      rcases mul_eq_zero.mp ab.symm with z | z <;> omega
    have neg : x ≠ -1 := by rintro rfl; norm_num at ab; rcases ab with z | z <;> omega
    refine ⟨neg, pole, ?_⟩; have eq := (congrArg (fun z : ℤ ↦ z ^ (N n)) ab);
    simp only [mul_pow] at eq
    apply mul_left_cancel₀ (pow_ne_zero (N n) bn);
    linear_combination (x + (d : ℤ)) ^ (N n) * ret - (y + (d : ℤ)) * eq

private theorem late {d n x y : ℕ} (hn : 4 ≤ n) (hd : d ≤ 513) (hp : (x, y) ∈ pool n)
    (dv : x ^ (N n) - y ^ (N n) ∣ d - 1) (dl : 2 ≤ d) : False := by
  have h := of_decide_eq_true ((memPool _ _ _).mp hp).2; change 0 < y ∧ y < x ∧ _ at h;
  have e := grow x y (N n) h.2.1 h.1; have a := Nat.le_of_dvd (show 0 < d - 1 by omega) dv;
  have b : 16 ≤ N n := Nat.pow_le_pow_right (by
  decide : 0 < (2 : ℕ)) hn
  have q : (2 ^ 16 : ℕ) ≤ 2 ^ (N n) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) b; omega

private def ls1 : List (ℕ × ℕ) :=
  [(2, 1), (3, 1), (3, 2), (4, 1), (4, 3), (5, 1), (5, 2), (5, 3), (5, 4), (6, 1), (6, 5),
    (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (8, 1), (8, 3), (8, 5), (8, 7), (9, 1),
    (9, 2), (9, 4), (9, 5), (9, 7), (9, 8), (10, 1), (10, 3), (10, 7), (10, 9), (11, 1),
    (11, 2), (11, 3), (11, 4), (11, 5), (11, 6), (11, 7), (11, 8), (11, 9), (11, 10), (12, 1),
    (12, 5), (12, 7), (12, 11), (13, 1), (13, 2), (13, 3), (13, 4), (13, 5), (13, 6), (13, 7),
    (13, 8), (13, 9), (13, 10), (13, 11), (13, 12), (14, 1), (14, 3), (14, 5), (14, 9),
    (14, 11), (14, 13), (15, 1), (15, 2), (15, 4), (15, 7), (15, 8), (15, 11), (15, 13),
    (15, 14), (16, 1), (16, 3), (16, 5), (16, 7), (16, 9), (16, 11), (16, 13), (16, 15),
    (17, 1), (17, 2), (17, 3), (17, 4), (17, 5), (17, 6), (17, 7), (17, 8), (17, 9), (17, 10),
    (17, 11), (17, 12), (17, 13), (17, 14), (17, 15), (17, 16), (18, 1), (18, 5), (18, 7),
    (18, 11), (18, 13), (18, 17), (19, 1), (19, 2), (19, 3), (19, 4), (19, 5), (19, 6),
    (19, 7), (19, 8), (19, 9), (19, 10), (19, 11), (19, 12), (19, 13), (19, 14), (19, 15),
    (19, 16), (19, 17), (19, 18), (20, 1), (20, 3), (20, 7), (20, 9), (20, 11), (20, 13),
    (20, 17), (20, 19), (21, 1), (21, 2), (21, 4), (21, 5), (21, 8), (21, 10), (21, 11),
    (21, 13), (21, 16), (21, 17), (21, 19), (21, 20), (22, 1), (22, 3), (22, 5), (22, 7),
    (22, 9), (22, 13), (22, 15), (22, 17), (22, 19), (22, 21), (23, 5), (23, 6), (23, 7),
    (23, 8), (23, 9), (23, 10), (23, 11), (23, 12), (23, 13), (23, 14), (23, 15), (23, 16),
    (23, 17), (23, 18), (23, 19), (23, 20), (23, 21), (23, 22), (24, 11), (24, 13), (24, 17),
    (24, 19), (24, 23), (25, 11), (25, 12), (25, 13), (25, 14), (25, 16), (25, 17), (25, 18),
    (25, 19), (25, 21), (25, 22), (25, 23), (25, 24), (26, 15), (26, 17), (26, 19), (26, 21),
    (26, 23), (26, 25), (27, 16), (27, 17), (27, 19), (27, 20), (27, 22), (27, 23), (27, 25),
    (27, 26), (28, 17), (28, 19), (28, 23), (28, 25), (28, 27), (29, 19), (29, 20), (29, 21),
    (29, 22), (29, 23), (29, 24), (29, 25), (29, 26), (29, 27), (29, 28), (30, 23), (30, 29),
    (31, 22), (31, 23), (31, 24), (31, 25), (31, 26), (31, 27), (31, 28), (31, 29), (31, 30),
    (32, 23), (32, 25), (32, 27), (32, 29), (32, 31), (33, 25), (33, 26), (33, 28), (33, 29),
    (33, 31), (33, 32), (34, 27), (34, 29), (34, 31), (34, 33), (35, 27), (35, 29), (35, 31),
    (35, 32), (35, 33), (35, 34), (36, 29), (36, 31), (36, 35), (37, 30), (37, 31), (37, 32),
    (37, 33), (37, 34), (37, 35), (37, 36), (38, 31), (38, 33), (38, 35), (38, 37), (39, 32),
    (39, 34), (39, 35), (39, 37), (39, 38), (40, 33), (40, 37), (40, 39), (41, 35), (41, 36),
    (41, 37), (41, 38), (41, 39), (41, 40), (42, 37), (42, 41), (43, 37), (43, 38), (43, 39),
    (43, 40), (43, 41), (43, 42), (44, 39), (44, 41), (44, 43), (45, 41), (45, 43), (45, 44),
    (46, 41), (46, 43), (46, 45), (47, 42), (47, 43), (47, 44), (47, 45), (47, 46), (48, 43),
    (48, 47), (49, 44), (49, 45), (49, 46), (49, 47), (49, 48), (50, 47), (50, 49), (51, 46),
    (51, 47), (51, 49), (51, 50), (52, 47), (52, 49), (52, 51), (53, 48), (53, 49), (53, 50),
    (53, 51), (53, 52), (54, 53), (55, 51), (55, 52), (55, 53), (55, 54), (56, 53), (56, 55),
    (57, 53), (57, 55), (57, 56), (58, 55), (58, 57), (59, 55), (59, 56), (59, 57), (59, 58),
    (60, 59), (61, 57), (61, 58), (61, 59), (61, 60), (62, 59), (62, 61), (63, 59), (63, 61),
    (63, 62), (64, 61), (64, 63), (65, 61), (65, 62), (65, 63), (65, 64), (66, 65), (67, 64),
    (67, 65), (67, 66), (68, 65), (68, 67), (69, 67), (69, 68), (70, 67), (70, 69), (71, 68),
    (71, 69), (71, 70), (72, 71), (73, 70), (73, 71), (73, 72), (74, 71), (74, 73), (75, 73),
    (75, 74), (76, 73), (76, 75), (77, 74), (77, 75), (77, 76), (78, 77), (79, 76), (79, 77),
    (79, 78), (80, 77), (80, 79), (81, 79), (81, 80), (82, 79), (82, 81), (83, 80), (83, 81),
    (83, 82), (84, 83), (85, 82), (85, 83), (85, 84), (86, 83), (86, 85), (87, 85), (87, 86),
    (88, 87), (89, 87), (89, 88), (90, 89), (91, 89), (91, 90), (92, 91), (93, 91), (93, 92),
    (94, 93), (95, 93), (95, 94), (96, 95), (97, 95), (97, 96), (98, 97), (99, 97), (99, 98),
    (100, 99), (101, 99), (101, 100), (102, 101), (103, 101), (103, 102), (104, 103),
    (105, 103), (105, 104), (106, 105), (107, 105), (107, 106), (108, 107), (109, 107),
    (109, 108), (110, 109), (111, 109), (111, 110), (112, 111), (113, 111), (113, 112),
    (114, 113), (115, 113), (115, 114), (116, 115), (117, 115), (117, 116), (118, 117),
    (119, 117), (119, 118), (120, 119), (121, 119), (121, 120), (122, 121), (123, 121),
    (123, 122), (124, 123), (125, 123), (125, 124), (126, 125), (127, 125), (127, 126),
    (128, 127), (129, 127), (129, 128), (130, 129), (131, 130), (132, 131), (133, 132),
    (134, 133), (135, 134), (136, 135), (137, 136), (138, 137), (139, 138), (140, 139),
    (141, 140), (142, 141), (143, 142), (144, 143), (145, 144), (146, 145), (147, 146),
    (148, 147), (149, 148), (150, 149), (151, 150), (152, 151), (153, 152), (154, 153),
    (155, 154), (156, 155), (157, 156), (158, 157), (159, 158), (160, 159), (161, 160),
    (162, 161), (163, 162), (164, 163), (165, 164), (166, 165), (167, 166), (168, 167),
    (169, 168), (170, 169), (171, 170), (172, 171), (173, 172), (174, 173), (175, 174),
    (176, 175), (177, 176), (178, 177), (179, 178), (180, 179), (181, 180), (182, 181),
    (183, 182), (184, 183), (185, 184), (186, 185), (187, 186), (188, 187), (189, 188),
    (190, 189), (191, 190), (192, 191), (193, 192), (194, 193), (195, 194), (196, 195),
    (197, 196), (198, 197), (199, 198), (200, 199), (201, 200), (202, 201), (203, 202),
    (204, 203), (205, 204), (206, 205), (207, 206), (208, 207), (209, 208), (210, 209),
    (211, 210), (212, 211), (213, 212), (214, 213), (215, 214), (216, 215), (217, 216),
    (218, 217), (219, 218), (220, 219), (221, 220), (222, 221), (223, 222), (224, 223),
    (225, 224), (226, 225), (227, 226), (228, 227), (229, 228), (230, 229), (231, 230),
    (232, 231), (233, 232), (234, 233), (235, 234), (236, 235), (237, 236), (238, 237),
    (239, 238), (240, 239), (241, 240), (242, 241), (243, 242), (244, 243), (245, 244),
    (246, 245), (247, 246), (248, 247), (249, 248), (250, 249), (251, 250), (252, 251),
    (253, 252), (254, 253), (255, 254), (256, 255)]

private theorem pool1 : pool 1 = ls1 := by decide +kernel

private def ls2 : List (ℕ × ℕ) :=
  [(2, 1), (3, 1), (3, 2), (4, 1), (4, 3), (5, 4)]

private theorem pool2 : pool 2 = ls2 := by decide +kernel

private def ls3 : List (ℕ × ℕ) :=
  [(2, 1)]

private theorem pool3 : pool 3 = ls3 := by decide +kernel

private def size1G0 : Array ℕ :=
  #[0, 0, 4, 0, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 16, 8, 4, 8, 4, 4]

private def size1G1 : Array ℕ :=
  #[16, 4, 4, 16, 8, 4, 12, 4, 4, 16, 4, 12, 16, 4, 16, 8, 4, 4, 16, 16]

private def size1G2 : Array ℕ :=
  #[4, 16, 4, 4, 28, 4, 4, 28, 8, 8, 16, 4, 4, 12, 16, 16, 16, 4, 4, 16]

private def size1G3 : Array ℕ :=
  #[4, 4, 28, 16, 16, 16, 4, 4, 16, 16, 4, 28, 4, 4, 28, 4, 16, 16, 4, 28]

private def size1G4 : Array ℕ :=
  #[16, 4, 4, 16, 16, 4, 16, 16, 4, 28, 16, 4, 16, 4, 16, 40, 4, 8, 28, 8]

private def size1G5 : Array ℕ :=
  #[4, 16, 4, 16, 52, 4, 4, 12, 4, 16, 16, 28, 4, 16, 16, 4, 28, 4, 16, 52]

private def size1G6 : Array ℕ :=
  #[8, 4, 16, 4, 12, 28, 4, 20, 16, 16, 4, 16, 16, 4, 40, 16, 4, 16, 4, 16]

private def size1G7 : Array ℕ :=
  #[16, 4, 16, 48, 16, 4, 28, 4, 4, 28, 4, 16, 28, 16, 16, 16, 4, 4, 16, 40]

private def size1G8 : Array ℕ :=
  #[16, 16, 4, 4, 52, 4, 4, 52, 8, 16, 28, 4, 4, 16, 28, 28, 16, 4, 4, 28]

private def size1G9 : Array ℕ :=
  #[4, 16, 16, 16, 16, 16, 16, 4, 40, 16, 4, 52, 4, 4, 52, 8, 4, 28, 4, 28]

private def size1G10 : Array ℕ :=
  #[16, 4, 16, 16, 16, 4, 28, 28, 16, 52, 4, 4, 16, 4, 16, 40, 16, 4, 16, 16]

private def size1G11 : Array ℕ :=
  #[16, 16, 4, 40, 48, 4, 4, 16, 4, 16, 52, 16, 4, 28, 16, 4, 16, 16, 4, 88]

private def size1G12 : Array ℕ :=
  #[4, 8, 20, 4, 28, 16, 16, 16, 16, 12, 4, 28, 16, 4, 52, 24, 4, 16, 16, 16]

private def size1G13 : Array ℕ :=
  #[28, 4, 4, 52, 16, 16, 16, 4, 4, 40, 4, 28, 52, 4, 28, 16, 4, 4, 28, 52]

private def size1G14 : Array ℕ :=
  #[4, 16, 4, 4, 52, 16, 16, 68, 8, 16, 16, 4, 4, 28, 16, 16, 40, 4, 16, 28]

private def size1G15 : Array ℕ :=
  #[16, 4, 16, 28, 16, 28, 4, 16, 16, 16, 4, 52, 4, 4, 88, 4, 4, 16, 16, 52]

private def size1G16 : Array ℕ :=
  #[16, 16, 16, 16, 28, 4, 16, 16, 16, 52, 4, 4, 28, 4, 16, 88, 4, 8, 16, 16]

private def size1G17 : Array ℕ :=
  #[16, 28, 12, 16, 52, 4, 4, 16, 4, 28, 40, 40, 4, 16, 16, 4, 52, 4, 4, 88]

private def size1G18 : Array ℕ :=
  #[8, 4, 28, 16, 16, 16, 4, 28, 28, 16, 16, 16, 4, 16, 40, 16, 16, 40, 4, 16]

private def size1G19 : Array ℕ :=
  #[16, 4, 4, 64, 52, 4, 28, 4, 4, 52, 16, 28, 16, 4, 16, 28, 4, 4, 52, 48]

private def size1G20 : Array ℕ :=
  #[4, 16, 16, 4, 52, 16, 16, 52, 4, 16, 16, 4, 16, 28, 16, 40, 16, 16, 4, 52]

private def size1G21 : Array ℕ :=
  #[4, 4, 28, 16, 28, 16, 16, 4, 52, 16, 4, 68, 4, 16, 52, 4, 16, 16, 4, 52]

private def size1G22 : Array ℕ :=
  #[48, 16, 4, 16, 16, 4, 16, 52, 4, 48, 16, 4, 16, 4, 52, 52, 4, 4, 40, 16]

private def size1G23 : Array ℕ :=
  #[4, 52, 4, 28, 52, 4, 4, 28, 16, 16, 16, 16, 16, 16, 28, 16, 28, 4, 4, 124]

private def size1G24 : Array ℕ :=
  #[16, 4, 52, 8, 16, 20, 4, 16, 16, 28, 4, 16, 16, 16, 88, 28, 16, 16, 4, 12]

private def size1G25 : Array ℕ :=
  #[16, 4, 4, 88, 16, 16, 28, 4, 4, 52, 16, 28]

private def size1 (n : ℕ) : ℕ :=
  let bank : Fin 26 → Array ℕ :=
    ![size1G0, size1G1, size1G2, size1G3, size1G4, size1G5, size1G6, size1G7, size1G8,
      size1G9, size1G10, size1G11, size1G12, size1G13, size1G14, size1G15, size1G16, size1G17,
      size1G18, size1G19, size1G20, size1G21, size1G22, size1G23, size1G24, size1G25];
  (bank (Fin.ofNat 26 (n / 20)))[n % 20]!

private def ck1 (k : ℕ) : Prop :=
  (buildC (k + 2) 1 ls1).card = size1 k

private theorem bank1C0 : ∀ t : Fin 6, ck1 (0 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C1 : ∀ t : Fin 6, ck1 (6 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C2 : ∀ t : Fin 6, ck1 (12 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C3 : ∀ t : Fin 6, ck1 (18 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C4 : ∀ t : Fin 6, ck1 (24 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C5 : ∀ t : Fin 6, ck1 (30 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C6 : ∀ t : Fin 6, ck1 (36 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C7 : ∀ t : Fin 6, ck1 (42 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C8 : ∀ t : Fin 6, ck1 (48 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C9 : ∀ t : Fin 6, ck1 (54 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C10 : ∀ t : Fin 6, ck1 (60 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C11 : ∀ t : Fin 6, ck1 (66 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C12 : ∀ t : Fin 6, ck1 (72 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C13 : ∀ t : Fin 6, ck1 (78 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C14 : ∀ t : Fin 6, ck1 (84 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C15 : ∀ t : Fin 6, ck1 (90 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C16 : ∀ t : Fin 6, ck1 (96 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C17 : ∀ t : Fin 6, ck1 (102 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C18 : ∀ t : Fin 6, ck1 (108 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C19 : ∀ t : Fin 6, ck1 (114 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C20 : ∀ t : Fin 6, ck1 (120 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C21 : ∀ t : Fin 6, ck1 (126 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C22 : ∀ t : Fin 6, ck1 (132 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C23 : ∀ t : Fin 6, ck1 (138 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C24 : ∀ t : Fin 6, ck1 (144 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C25 : ∀ t : Fin 6, ck1 (150 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C26 : ∀ t : Fin 6, ck1 (156 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C27 : ∀ t : Fin 6, ck1 (162 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C28 : ∀ t : Fin 6, ck1 (168 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C29 : ∀ t : Fin 6, ck1 (174 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C30 : ∀ t : Fin 6, ck1 (180 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C31 : ∀ t : Fin 6, ck1 (186 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C32 : ∀ t : Fin 6, ck1 (192 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C33 : ∀ t : Fin 6, ck1 (198 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C34 : ∀ t : Fin 6, ck1 (204 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C35 : ∀ t : Fin 6, ck1 (210 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C36 : ∀ t : Fin 6, ck1 (216 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C37 : ∀ t : Fin 6, ck1 (222 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C38 : ∀ t : Fin 6, ck1 (228 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C39 : ∀ t : Fin 6, ck1 (234 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C40 : ∀ t : Fin 6, ck1 (240 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C41 : ∀ t : Fin 6, ck1 (246 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C42 : ∀ t : Fin 6, ck1 (252 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C43 : ∀ t : Fin 6, ck1 (258 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C44 : ∀ t : Fin 6, ck1 (264 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C45 : ∀ t : Fin 6, ck1 (270 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C46 : ∀ t : Fin 6, ck1 (276 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C47 : ∀ t : Fin 6, ck1 (282 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C48 : ∀ t : Fin 6, ck1 (288 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C49 : ∀ t : Fin 6, ck1 (294 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C50 : ∀ t : Fin 6, ck1 (300 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C51 : ∀ t : Fin 6, ck1 (306 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C52 : ∀ t : Fin 6, ck1 (312 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C53 : ∀ t : Fin 6, ck1 (318 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C54 : ∀ t : Fin 6, ck1 (324 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C55 : ∀ t : Fin 6, ck1 (330 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C56 : ∀ t : Fin 6, ck1 (336 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C57 : ∀ t : Fin 6, ck1 (342 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C58 : ∀ t : Fin 6, ck1 (348 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C59 : ∀ t : Fin 6, ck1 (354 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C60 : ∀ t : Fin 6, ck1 (360 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C61 : ∀ t : Fin 6, ck1 (366 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C62 : ∀ t : Fin 6, ck1 (372 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C63 : ∀ t : Fin 6, ck1 (378 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C64 : ∀ t : Fin 6, ck1 (384 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C65 : ∀ t : Fin 6, ck1 (390 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C66 : ∀ t : Fin 6, ck1 (396 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C67 : ∀ t : Fin 6, ck1 (402 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C68 : ∀ t : Fin 6, ck1 (408 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C69 : ∀ t : Fin 6, ck1 (414 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C70 : ∀ t : Fin 6, ck1 (420 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C71 : ∀ t : Fin 6, ck1 (426 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C72 : ∀ t : Fin 6, ck1 (432 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C73 : ∀ t : Fin 6, ck1 (438 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C74 : ∀ t : Fin 6, ck1 (444 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C75 : ∀ t : Fin 6, ck1 (450 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C76 : ∀ t : Fin 6, ck1 (456 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C77 : ∀ t : Fin 6, ck1 (462 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C78 : ∀ t : Fin 6, ck1 (468 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C79 : ∀ t : Fin 6, ck1 (474 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C80 : ∀ t : Fin 6, ck1 (480 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C81 : ∀ t : Fin 6, ck1 (486 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C82 : ∀ t : Fin 6, ck1 (492 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C83 : ∀ t : Fin 6, ck1 (498 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C84 : ∀ t : Fin 6, ck1 (504 + t.val) := by unfold ck1; decide +kernel

private theorem bank1C85 : ∀ t : Fin 2, ck1 (510 + t.val) := by unfold ck1; decide +kernel

private theorem bank1 (n : ℕ) (hn : n ≤ 511) : ck1 n := by
  by_cases high : 510 ≤ n
  · let t : Fin 2 := ⟨n - 510, by omega⟩; have e : 510 + t.val = n := by dsimp [t]; omega
    exact e ▸ bank1C85 t
  let b : Fin 85 := ⟨n / 6, by omega⟩; let t : Fin 6 := Fin.ofNat 6 n;
  have h : ∀ b : Fin 85, ck1 (6 * b.val + t.val) := by
    intro b; fin_cases b
    · exact bank1C0 t
    · exact bank1C1 t
    · exact bank1C2 t
    · exact bank1C3 t
    · exact bank1C4 t
    · exact bank1C5 t
    · exact bank1C6 t
    · exact bank1C7 t
    · exact bank1C8 t
    · exact bank1C9 t
    · exact bank1C10 t
    · exact bank1C11 t
    · exact bank1C12 t
    · exact bank1C13 t
    · exact bank1C14 t
    · exact bank1C15 t
    · exact bank1C16 t
    · exact bank1C17 t
    · exact bank1C18 t
    · exact bank1C19 t
    · exact bank1C20 t
    · exact bank1C21 t
    · exact bank1C22 t
    · exact bank1C23 t
    · exact bank1C24 t
    · exact bank1C25 t
    · exact bank1C26 t
    · exact bank1C27 t
    · exact bank1C28 t
    · exact bank1C29 t
    · exact bank1C30 t
    · exact bank1C31 t
    · exact bank1C32 t
    · exact bank1C33 t
    · exact bank1C34 t
    · exact bank1C35 t
    · exact bank1C36 t
    · exact bank1C37 t
    · exact bank1C38 t
    · exact bank1C39 t
    · exact bank1C40 t
    · exact bank1C41 t
    · exact bank1C42 t
    · exact bank1C43 t
    · exact bank1C44 t
    · exact bank1C45 t
    · exact bank1C46 t
    · exact bank1C47 t
    · exact bank1C48 t
    · exact bank1C49 t
    · exact bank1C50 t
    · exact bank1C51 t
    · exact bank1C52 t
    · exact bank1C53 t
    · exact bank1C54 t
    · exact bank1C55 t
    · exact bank1C56 t
    · exact bank1C57 t
    · exact bank1C58 t
    · exact bank1C59 t
    · exact bank1C60 t
    · exact bank1C61 t
    · exact bank1C62 t
    · exact bank1C63 t
    · exact bank1C64 t
    · exact bank1C65 t
    · exact bank1C66 t
    · exact bank1C67 t
    · exact bank1C68 t
    · exact bank1C69 t
    · exact bank1C70 t
    · exact bank1C71 t
    · exact bank1C72 t
    · exact bank1C73 t
    · exact bank1C74 t
    · exact bank1C75 t
    · exact bank1C76 t
    · exact bank1C77 t
    · exact bank1C78 t
    · exact bank1C79 t
    · exact bank1C80 t
    · exact bank1C81 t
    · exact bank1C82 t
    · exact bank1C83 t
    · exact bank1C84 t
  have e : 6 * b.val + t.val = n := by change 6 * (n / 6) + n % 6 = n; omega
  exact e ▸ h b

private theorem len1 (k : ℕ) (hk : k < 512) : (sol (k + 2) 1).card = size1 k := by
  unfold sol
  rw [pool1]; exact bank1 k (by omega)

private def size2G0 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]

private def size2G1 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size2G2 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]

private def size2G3 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4]

private def size2G4 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size2G5 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]

private def size2G6 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]

private def size2G7 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]

private def size2G8 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4]

private def size2G9 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0]

private def size2G10 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size2G11 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]

private def size2G12 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 4]

private def size2G13 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size2G14 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]

private def size2G15 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4]

private def size2G16 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size2G17 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]

private def size2G18 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]

private def size2G19 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]

private def size2G20 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]

private def size2G21 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]

private def size2G22 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]

private def size2G23 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]

private def size2G24 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]

private def size2G25 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0]

private def size2 (n : ℕ) : ℕ :=
  let bank : Fin 26 → Array ℕ :=
    ![size2G0, size2G1, size2G2, size2G3, size2G4, size2G5, size2G6, size2G7, size2G8,
      size2G9, size2G10, size2G11, size2G12, size2G13, size2G14, size2G15, size2G16, size2G17,
      size2G18, size2G19, size2G20, size2G21, size2G22, size2G23, size2G24, size2G25];
  (bank (Fin.ofNat 26 (n / 20)))[n % 20]!

private def ck2 (k : ℕ) : Prop :=
  (buildC (k + 2) 2 ls2).card = size2 k

private theorem bank2C0 : ∀ t : Fin 6, ck2 (0 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C1 : ∀ t : Fin 6, ck2 (6 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C2 : ∀ t : Fin 6, ck2 (12 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C3 : ∀ t : Fin 6, ck2 (18 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C4 : ∀ t : Fin 6, ck2 (24 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C5 : ∀ t : Fin 6, ck2 (30 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C6 : ∀ t : Fin 6, ck2 (36 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C7 : ∀ t : Fin 6, ck2 (42 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C8 : ∀ t : Fin 6, ck2 (48 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C9 : ∀ t : Fin 6, ck2 (54 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C10 : ∀ t : Fin 6, ck2 (60 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C11 : ∀ t : Fin 6, ck2 (66 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C12 : ∀ t : Fin 6, ck2 (72 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C13 : ∀ t : Fin 6, ck2 (78 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C14 : ∀ t : Fin 6, ck2 (84 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C15 : ∀ t : Fin 6, ck2 (90 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C16 : ∀ t : Fin 6, ck2 (96 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C17 : ∀ t : Fin 6, ck2 (102 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C18 : ∀ t : Fin 6, ck2 (108 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C19 : ∀ t : Fin 6, ck2 (114 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C20 : ∀ t : Fin 6, ck2 (120 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C21 : ∀ t : Fin 6, ck2 (126 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C22 : ∀ t : Fin 6, ck2 (132 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C23 : ∀ t : Fin 6, ck2 (138 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C24 : ∀ t : Fin 6, ck2 (144 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C25 : ∀ t : Fin 6, ck2 (150 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C26 : ∀ t : Fin 6, ck2 (156 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C27 : ∀ t : Fin 6, ck2 (162 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C28 : ∀ t : Fin 6, ck2 (168 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C29 : ∀ t : Fin 6, ck2 (174 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C30 : ∀ t : Fin 6, ck2 (180 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C31 : ∀ t : Fin 6, ck2 (186 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C32 : ∀ t : Fin 6, ck2 (192 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C33 : ∀ t : Fin 6, ck2 (198 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C34 : ∀ t : Fin 6, ck2 (204 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C35 : ∀ t : Fin 6, ck2 (210 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C36 : ∀ t : Fin 6, ck2 (216 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C37 : ∀ t : Fin 6, ck2 (222 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C38 : ∀ t : Fin 6, ck2 (228 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C39 : ∀ t : Fin 6, ck2 (234 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C40 : ∀ t : Fin 6, ck2 (240 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C41 : ∀ t : Fin 6, ck2 (246 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C42 : ∀ t : Fin 6, ck2 (252 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C43 : ∀ t : Fin 6, ck2 (258 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C44 : ∀ t : Fin 6, ck2 (264 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C45 : ∀ t : Fin 6, ck2 (270 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C46 : ∀ t : Fin 6, ck2 (276 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C47 : ∀ t : Fin 6, ck2 (282 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C48 : ∀ t : Fin 6, ck2 (288 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C49 : ∀ t : Fin 6, ck2 (294 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C50 : ∀ t : Fin 6, ck2 (300 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C51 : ∀ t : Fin 6, ck2 (306 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C52 : ∀ t : Fin 6, ck2 (312 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C53 : ∀ t : Fin 6, ck2 (318 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C54 : ∀ t : Fin 6, ck2 (324 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C55 : ∀ t : Fin 6, ck2 (330 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C56 : ∀ t : Fin 6, ck2 (336 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C57 : ∀ t : Fin 6, ck2 (342 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C58 : ∀ t : Fin 6, ck2 (348 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C59 : ∀ t : Fin 6, ck2 (354 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C60 : ∀ t : Fin 6, ck2 (360 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C61 : ∀ t : Fin 6, ck2 (366 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C62 : ∀ t : Fin 6, ck2 (372 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C63 : ∀ t : Fin 6, ck2 (378 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C64 : ∀ t : Fin 6, ck2 (384 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C65 : ∀ t : Fin 6, ck2 (390 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C66 : ∀ t : Fin 6, ck2 (396 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C67 : ∀ t : Fin 6, ck2 (402 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C68 : ∀ t : Fin 6, ck2 (408 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C69 : ∀ t : Fin 6, ck2 (414 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C70 : ∀ t : Fin 6, ck2 (420 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C71 : ∀ t : Fin 6, ck2 (426 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C72 : ∀ t : Fin 6, ck2 (432 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C73 : ∀ t : Fin 6, ck2 (438 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C74 : ∀ t : Fin 6, ck2 (444 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C75 : ∀ t : Fin 6, ck2 (450 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C76 : ∀ t : Fin 6, ck2 (456 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C77 : ∀ t : Fin 6, ck2 (462 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C78 : ∀ t : Fin 6, ck2 (468 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C79 : ∀ t : Fin 6, ck2 (474 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C80 : ∀ t : Fin 6, ck2 (480 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C81 : ∀ t : Fin 6, ck2 (486 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C82 : ∀ t : Fin 6, ck2 (492 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C83 : ∀ t : Fin 6, ck2 (498 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C84 : ∀ t : Fin 6, ck2 (504 + t.val) := by unfold ck2; decide +kernel

private theorem bank2C85 : ∀ t : Fin 2, ck2 (510 + t.val) := by unfold ck2; decide +kernel

private theorem bank2 (n : ℕ) (hn : n ≤ 511) : ck2 n := by
  by_cases high : 510 ≤ n
  · let t : Fin 2 := ⟨n - 510, by omega⟩; have e : 510 + t.val = n := by dsimp [t]; omega
    exact e ▸ bank2C85 t
  let b : Fin 85 := ⟨n / 6, by omega⟩; let t : Fin 6 := Fin.ofNat 6 n;
  have h : ∀ b : Fin 85, ck2 (6 * b.val + t.val) := by
    intro b; fin_cases b
    · exact bank2C0 t
    · exact bank2C1 t
    · exact bank2C2 t
    · exact bank2C3 t
    · exact bank2C4 t
    · exact bank2C5 t
    · exact bank2C6 t
    · exact bank2C7 t
    · exact bank2C8 t
    · exact bank2C9 t
    · exact bank2C10 t
    · exact bank2C11 t
    · exact bank2C12 t
    · exact bank2C13 t
    · exact bank2C14 t
    · exact bank2C15 t
    · exact bank2C16 t
    · exact bank2C17 t
    · exact bank2C18 t
    · exact bank2C19 t
    · exact bank2C20 t
    · exact bank2C21 t
    · exact bank2C22 t
    · exact bank2C23 t
    · exact bank2C24 t
    · exact bank2C25 t
    · exact bank2C26 t
    · exact bank2C27 t
    · exact bank2C28 t
    · exact bank2C29 t
    · exact bank2C30 t
    · exact bank2C31 t
    · exact bank2C32 t
    · exact bank2C33 t
    · exact bank2C34 t
    · exact bank2C35 t
    · exact bank2C36 t
    · exact bank2C37 t
    · exact bank2C38 t
    · exact bank2C39 t
    · exact bank2C40 t
    · exact bank2C41 t
    · exact bank2C42 t
    · exact bank2C43 t
    · exact bank2C44 t
    · exact bank2C45 t
    · exact bank2C46 t
    · exact bank2C47 t
    · exact bank2C48 t
    · exact bank2C49 t
    · exact bank2C50 t
    · exact bank2C51 t
    · exact bank2C52 t
    · exact bank2C53 t
    · exact bank2C54 t
    · exact bank2C55 t
    · exact bank2C56 t
    · exact bank2C57 t
    · exact bank2C58 t
    · exact bank2C59 t
    · exact bank2C60 t
    · exact bank2C61 t
    · exact bank2C62 t
    · exact bank2C63 t
    · exact bank2C64 t
    · exact bank2C65 t
    · exact bank2C66 t
    · exact bank2C67 t
    · exact bank2C68 t
    · exact bank2C69 t
    · exact bank2C70 t
    · exact bank2C71 t
    · exact bank2C72 t
    · exact bank2C73 t
    · exact bank2C74 t
    · exact bank2C75 t
    · exact bank2C76 t
    · exact bank2C77 t
    · exact bank2C78 t
    · exact bank2C79 t
    · exact bank2C80 t
    · exact bank2C81 t
    · exact bank2C82 t
    · exact bank2C83 t
    · exact bank2C84 t
  have e : 6 * b.val + t.val = n := by change 6 * (n / 6) + n % 6 = n; omega
  exact e ▸ h b

private theorem len2 (k : ℕ) (hk : k < 512) : (sol (k + 2) 2).card = size2 k := by
  unfold sol
  rw [pool2]; exact bank2 k (by omega)

private def size3G0 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G1 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G2 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G3 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G4 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G5 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G6 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G7 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G8 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G9 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G10 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G11 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G12 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]

private def size3G13 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G14 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G15 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G16 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G17 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G18 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G19 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G20 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G21 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G22 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G23 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G24 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def size3G25 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0]

private def size3 (n : ℕ) : ℕ :=
  let bank : Fin 26 → Array ℕ :=
    ![size3G0, size3G1, size3G2, size3G3, size3G4, size3G5, size3G6, size3G7, size3G8,
      size3G9, size3G10, size3G11, size3G12, size3G13, size3G14, size3G15, size3G16, size3G17,
      size3G18, size3G19, size3G20, size3G21, size3G22, size3G23, size3G24, size3G25];
  (bank (Fin.ofNat 26 (n / 20)))[n % 20]!

private def ck3 (k : ℕ) : Prop :=
  (buildC (k + 2) 3 ls3).card = size3 k

private theorem bank3C0 : ∀ t : Fin 6, ck3 (0 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C1 : ∀ t : Fin 6, ck3 (6 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C2 : ∀ t : Fin 6, ck3 (12 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C3 : ∀ t : Fin 6, ck3 (18 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C4 : ∀ t : Fin 6, ck3 (24 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C5 : ∀ t : Fin 6, ck3 (30 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C6 : ∀ t : Fin 6, ck3 (36 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C7 : ∀ t : Fin 6, ck3 (42 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C8 : ∀ t : Fin 6, ck3 (48 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C9 : ∀ t : Fin 6, ck3 (54 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C10 : ∀ t : Fin 6, ck3 (60 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C11 : ∀ t : Fin 6, ck3 (66 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C12 : ∀ t : Fin 6, ck3 (72 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C13 : ∀ t : Fin 6, ck3 (78 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C14 : ∀ t : Fin 6, ck3 (84 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C15 : ∀ t : Fin 6, ck3 (90 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C16 : ∀ t : Fin 6, ck3 (96 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C17 : ∀ t : Fin 6, ck3 (102 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C18 : ∀ t : Fin 6, ck3 (108 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C19 : ∀ t : Fin 6, ck3 (114 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C20 : ∀ t : Fin 6, ck3 (120 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C21 : ∀ t : Fin 6, ck3 (126 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C22 : ∀ t : Fin 6, ck3 (132 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C23 : ∀ t : Fin 6, ck3 (138 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C24 : ∀ t : Fin 6, ck3 (144 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C25 : ∀ t : Fin 6, ck3 (150 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C26 : ∀ t : Fin 6, ck3 (156 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C27 : ∀ t : Fin 6, ck3 (162 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C28 : ∀ t : Fin 6, ck3 (168 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C29 : ∀ t : Fin 6, ck3 (174 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C30 : ∀ t : Fin 6, ck3 (180 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C31 : ∀ t : Fin 6, ck3 (186 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C32 : ∀ t : Fin 6, ck3 (192 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C33 : ∀ t : Fin 6, ck3 (198 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C34 : ∀ t : Fin 6, ck3 (204 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C35 : ∀ t : Fin 6, ck3 (210 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C36 : ∀ t : Fin 6, ck3 (216 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C37 : ∀ t : Fin 6, ck3 (222 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C38 : ∀ t : Fin 6, ck3 (228 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C39 : ∀ t : Fin 6, ck3 (234 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C40 : ∀ t : Fin 6, ck3 (240 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C41 : ∀ t : Fin 6, ck3 (246 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C42 : ∀ t : Fin 6, ck3 (252 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C43 : ∀ t : Fin 6, ck3 (258 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C44 : ∀ t : Fin 6, ck3 (264 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C45 : ∀ t : Fin 6, ck3 (270 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C46 : ∀ t : Fin 6, ck3 (276 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C47 : ∀ t : Fin 6, ck3 (282 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C48 : ∀ t : Fin 6, ck3 (288 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C49 : ∀ t : Fin 6, ck3 (294 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C50 : ∀ t : Fin 6, ck3 (300 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C51 : ∀ t : Fin 6, ck3 (306 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C52 : ∀ t : Fin 6, ck3 (312 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C53 : ∀ t : Fin 6, ck3 (318 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C54 : ∀ t : Fin 6, ck3 (324 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C55 : ∀ t : Fin 6, ck3 (330 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C56 : ∀ t : Fin 6, ck3 (336 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C57 : ∀ t : Fin 6, ck3 (342 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C58 : ∀ t : Fin 6, ck3 (348 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C59 : ∀ t : Fin 6, ck3 (354 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C60 : ∀ t : Fin 6, ck3 (360 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C61 : ∀ t : Fin 6, ck3 (366 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C62 : ∀ t : Fin 6, ck3 (372 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C63 : ∀ t : Fin 6, ck3 (378 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C64 : ∀ t : Fin 6, ck3 (384 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C65 : ∀ t : Fin 6, ck3 (390 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C66 : ∀ t : Fin 6, ck3 (396 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C67 : ∀ t : Fin 6, ck3 (402 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C68 : ∀ t : Fin 6, ck3 (408 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C69 : ∀ t : Fin 6, ck3 (414 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C70 : ∀ t : Fin 6, ck3 (420 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C71 : ∀ t : Fin 6, ck3 (426 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C72 : ∀ t : Fin 6, ck3 (432 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C73 : ∀ t : Fin 6, ck3 (438 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C74 : ∀ t : Fin 6, ck3 (444 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C75 : ∀ t : Fin 6, ck3 (450 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C76 : ∀ t : Fin 6, ck3 (456 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C77 : ∀ t : Fin 6, ck3 (462 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C78 : ∀ t : Fin 6, ck3 (468 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C79 : ∀ t : Fin 6, ck3 (474 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C80 : ∀ t : Fin 6, ck3 (480 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C81 : ∀ t : Fin 6, ck3 (486 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C82 : ∀ t : Fin 6, ck3 (492 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C83 : ∀ t : Fin 6, ck3 (498 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C84 : ∀ t : Fin 6, ck3 (504 + t.val) := by unfold ck3; decide +kernel

private theorem bank3C85 : ∀ t : Fin 2, ck3 (510 + t.val) := by unfold ck3; decide +kernel

private theorem bank3 (n : ℕ) (hn : n ≤ 511) : ck3 n := by
  by_cases high : 510 ≤ n
  · let t : Fin 2 := ⟨n - 510, by omega⟩; have e : 510 + t.val = n := by dsimp [t]; omega
    exact e ▸ bank3C85 t
  let b : Fin 85 := ⟨n / 6, by omega⟩; let t : Fin 6 := Fin.ofNat 6 n;
  have h : ∀ b : Fin 85, ck3 (6 * b.val + t.val) := by
    intro b; fin_cases b
    · exact bank3C0 t
    · exact bank3C1 t
    · exact bank3C2 t
    · exact bank3C3 t
    · exact bank3C4 t
    · exact bank3C5 t
    · exact bank3C6 t
    · exact bank3C7 t
    · exact bank3C8 t
    · exact bank3C9 t
    · exact bank3C10 t
    · exact bank3C11 t
    · exact bank3C12 t
    · exact bank3C13 t
    · exact bank3C14 t
    · exact bank3C15 t
    · exact bank3C16 t
    · exact bank3C17 t
    · exact bank3C18 t
    · exact bank3C19 t
    · exact bank3C20 t
    · exact bank3C21 t
    · exact bank3C22 t
    · exact bank3C23 t
    · exact bank3C24 t
    · exact bank3C25 t
    · exact bank3C26 t
    · exact bank3C27 t
    · exact bank3C28 t
    · exact bank3C29 t
    · exact bank3C30 t
    · exact bank3C31 t
    · exact bank3C32 t
    · exact bank3C33 t
    · exact bank3C34 t
    · exact bank3C35 t
    · exact bank3C36 t
    · exact bank3C37 t
    · exact bank3C38 t
    · exact bank3C39 t
    · exact bank3C40 t
    · exact bank3C41 t
    · exact bank3C42 t
    · exact bank3C43 t
    · exact bank3C44 t
    · exact bank3C45 t
    · exact bank3C46 t
    · exact bank3C47 t
    · exact bank3C48 t
    · exact bank3C49 t
    · exact bank3C50 t
    · exact bank3C51 t
    · exact bank3C52 t
    · exact bank3C53 t
    · exact bank3C54 t
    · exact bank3C55 t
    · exact bank3C56 t
    · exact bank3C57 t
    · exact bank3C58 t
    · exact bank3C59 t
    · exact bank3C60 t
    · exact bank3C61 t
    · exact bank3C62 t
    · exact bank3C63 t
    · exact bank3C64 t
    · exact bank3C65 t
    · exact bank3C66 t
    · exact bank3C67 t
    · exact bank3C68 t
    · exact bank3C69 t
    · exact bank3C70 t
    · exact bank3C71 t
    · exact bank3C72 t
    · exact bank3C73 t
    · exact bank3C74 t
    · exact bank3C75 t
    · exact bank3C76 t
    · exact bank3C77 t
    · exact bank3C78 t
    · exact bank3C79 t
    · exact bank3C80 t
    · exact bank3C81 t
    · exact bank3C82 t
    · exact bank3C83 t
    · exact bank3C84 t
  have e : 6 * b.val + t.val = n := by change 6 * (n / 6) + n % 6 = n; omega
  exact e ▸ h b

private theorem len3 (k : ℕ) (hk : k < 512) : (sol (k + 2) 3).card = size3 k := by
  unfold sol
  rw [pool3]; exact bank3 k (by omega)

private theorem stat1 :
    totalC 1 = 8896 ∧
      parameters 1 = 509 ∧
        ∀ k : Fin 512,
          (sol (k.val + 2) 1).card ≤ 124 ∧
            ((sol (k.val + 2) 1).card = 124 ↔ k.val + 2 ∈ ([481] : List ℕ)) := by
  have e :
    (List.range 512).map (fun u ↦ (sol (u + 2) 1).card) = (List.range 512).map (size1) := by
    apply List.map_congr_left; intro k h; exact len1 k (List.mem_range.mp h)
  have f :
    (List.range 512).countP (fun u ↦ decide (0 < (sol (u + 2) 1).card)) =
      (List.range 512).countP (fun k ↦ decide (0 < size1 k)) :=
    by apply List.countP_congr; intro k h; rw [len1 _ (List.mem_range.mp h)]
  refine ⟨?_, ?_, ?_⟩
  · unfold totalC; rw [e]; decide +kernel
  · unfold parameters; rw [f]; decide +kernel
  · intro k; rw [len1 _ k.isLt];
    exact
      (by decide +kernel :
          ∀ k : Fin 512,
            size1 k.val ≤ 124 ∧ (size1 k.val = 124 ↔ k.val + 2 ∈ ([481] : List ℕ)))
        k

private theorem stat2 :
    totalC 2 = 208 ∧
      parameters 2 = 46 ∧
        ∀ k : Fin 512,
          (sol (k.val + 2) 2).card ≤ 8 ∧
            ((sol (k.val + 2) 2).card = 8 ↔
              k.val + 2 ∈ ([196, 241, 256, 391, 481, 511] : List ℕ)) := by
  have e :
    (List.range 512).map (fun u ↦ (sol (u + 2) 2).card) = (List.range 512).map (size2) := by
    apply List.map_congr_left; intro k h; exact len2 k (List.mem_range.mp h)
  have f :
    (List.range 512).countP (fun u ↦ decide (0 < (sol (u + 2) 2).card)) =
      (List.range 512).countP (fun k ↦ decide (0 < size2 k)) :=
    by apply List.countP_congr; intro k h; rw [len2 _ (List.mem_range.mp h)]
  refine ⟨?_, ?_, ?_⟩
  · unfold totalC; rw [e]; decide +kernel
  · unfold parameters; rw [f]; decide +kernel
  · intro k; rw [len2 _ k.isLt];
    exact
      (by decide +kernel :
          ∀ k : Fin 512,
            size2 k.val ≤ 8 ∧
              (size2 k.val = 8 ↔ k.val + 2 ∈ ([196, 241, 256, 391, 481, 511] : List ℕ)))
        k

private theorem stat3 :
    totalC 3 = 8 ∧
      parameters 3 = 2 ∧
        ∀ k : Fin 512,
          (sol (k.val + 2) 3).card ≤ 4 ∧
            ((sol (k.val + 2) 3).card = 4 ↔ k.val + 2 ∈ ([256, 511] : List ℕ)) := by
  have e :
    (List.range 512).map (fun u ↦ (sol (u + 2) 3).card) = (List.range 512).map (size3) := by
    apply List.map_congr_left; intro k h; exact len3 k (List.mem_range.mp h)
  have f :
    (List.range 512).countP (fun u ↦ decide (0 < (sol (u + 2) 3).card)) =
      (List.range 512).countP (fun k ↦ decide (0 < size3 k)) :=
    by apply List.countP_congr; intro k h; rw [len3 _ (List.mem_range.mp h)]
  refine ⟨?_, ?_, ?_⟩
  · unfold totalC; rw [e]; decide +kernel
  · unfold parameters; rw [f]; decide +kernel
  · intro k; rw [len3 _ k.isLt];
    exact
      (by decide +kernel :
          ∀ k : Fin 512,
            size3 k.val ≤ 4 ∧ (size3 k.val = 4 ↔ k.val + 2 ∈ ([256, 511] : List ℕ)))
        k

private theorem exact256 :
    sol 256 3 =
      {((-511 : ℤ), (-257 : ℤ)), ((-171 : ℤ), (-257 : ℤ)), ((-86 : ℤ), (0 : ℤ)),
        ((254 : ℤ), (0 : ℤ))} :=
  by unfold sol; rw [pool3]; decide +kernel

private theorem exact511 :
    sol 511 3 =
      {((-1021 : ℤ), (-513 : ℤ)), ((-341 : ℤ), (-513 : ℤ)), ((-171 : ℤ), (1 : ℤ)),
        ((509 : ℤ), (1 : ℤ))} :=
  by unfold sol; rw [pool3]; decide +kernel

/-- **Classify integral returns of conjugated squaring**

Let $2\le d\le513$, $L_d(x)=(x+1)/(x+d)$ and $F_d=L_d^{-1}\circ(z\mapsto z^2)\circ L_d$. Apart
from the fixed integers $-1,-d$, count pairs of an integral start and its finite integral
image at time $n$. At times one, two and three the totals over $d$ are $8896,208,8$, attained
at $509,46,2$ distinct parameters. There are no such returns at any later time, with no bound
on the starting integer.

The sharp parameter counts at times one and two are 124 only at $d=481$, and eight at
$d=196,241,256,391,481,511$. At time three, for $d=256$ the starts $-511,-171$ reach $-257$
and $-86,254$ reach $0$. For $d=511$ the starts $-1021,-341$ reach $-513$ and $-171,509$ reach
$1$. In reduced coordinates $L_d(x)=a/b$, the denominator test is $|a^{2^n}-b^{2^n}|\mid d-1$
for $ab\ne0$ and $|a|\ne|b|$. The comparison comes from the actual powers, not an a priori
height bound on $x$.

Source: Joseph H. Silverman, [*The Arithmetic of Dynamical Systems*](https://www.math.brown.edu/johsilve/Presentations/KuwaitLecture2007.pdf#page=19)
Kuwait Lecture, Cambridge, 20 February 2007, printed slides 13–15, on integral points in
orbits and the relevance of polynomial iterates. This conjugated family, full integral
starting sets and sharp final return time are derived here. -/
public theorem integral_returns_of_conjugated_squaring :
    let N (n : ℕ) : ℕ := 2 ^ n
    let entry (d : ℕ) (a b : ℤ) : ℤ := (b - (d : ℤ) * a) / (a - b)
    let point (d n : ℕ) (a b : ℤ) : ℤ × ℤ := (entry d a b, entry d (a ^ (N n)) (b ^ (N n)))
    let returnC (d n : ℕ) (x y : ℤ) : Prop :=
      x ≠ -1 ∧
        x ≠ -(d : ℤ) ∧ (x + 1) ^ (N n) * (y + (d : ℤ)) = (x + (d : ℤ)) ^ (N n) * (y + 1)
    let allowed (n A B : ℕ) : Bool :=
      decide (0 < B ∧ B < A ∧ A.Coprime B ∧ A ^ (N n) - B ^ (N n) ≤ 512)
    let pool (n : ℕ) : List (ℕ × ℕ) :=
      (List.range 257).flatMap
        (fun A ↦ ((List.range A).filter (allowed n A)).map (fun B ↦ (A, B)))
    let arr (a b : ℕ) : List (ℤ × ℤ) :=
      [((a : ℤ), (b : ℤ)), (-(a : ℤ), b), ((b : ℤ), a), (-(b : ℤ), a)]
    let buildC (d n : ℕ) (l : List (ℕ × ℕ)) : Finset (ℤ × ℤ) :=
      (l.flatMap
          (fun z ↦
            if (d - 1) % (z.1 ^ (N n) - z.2 ^ (N n)) = 0 then
              (arr z.1 z.2).map (fun ab ↦ point d n ab.1 ab.2)
            else [])).toFinset
    let sol (d n : ℕ) : Finset (ℤ × ℤ) := buildC d n (pool n)
    let totalC (n : ℕ) : ℕ := ((List.range 512).map (fun u ↦ (sol (u + 2) n).card)).sum
    let parameters (n : ℕ) : ℕ :=
      (List.range 512).countP (fun u ↦ decide (0 < (sol (u + 2) n).card))
    (∀ n : ℕ,
        1 ≤ n → ∀ d : ℕ, 2 ≤ d → d ≤ 513 → ∀ x y : ℤ, returnC d n x y ↔ (x, y) ∈ sol d n) ∧
      (∀ n : ℕ, 4 ≤ n → ∀ d : ℕ, 2 ≤ d → d ≤ 513 → ∀ x y : ℤ, ¬returnC d n x y) ∧
        (totalC 1 = 8896 ∧
            parameters 1 = 509 ∧
              ∀ k : Fin 512,
                (sol (k.val + 2) 1).card ≤ 124 ∧
                  ((sol (k.val + 2) 1).card = 124 ↔ k.val + 2 ∈ ([481] : List ℕ))) ∧
          (totalC 2 = 208 ∧
              parameters 2 = 46 ∧
                ∀ k : Fin 512,
                  (sol (k.val + 2) 2).card ≤ 8 ∧
                    ((sol (k.val + 2) 2).card = 8 ↔
                      k.val + 2 ∈ ([196, 241, 256, 391, 481, 511] : List ℕ))) ∧
            (totalC 3 = 8 ∧
                parameters 3 = 2 ∧
                  ∀ k : Fin 512,
                    (sol (k.val + 2) 3).card ≤ 4 ∧
                      ((sol (k.val + 2) 3).card = 4 ↔ k.val + 2 ∈ ([256, 511] : List ℕ))) ∧
              sol 256 3 =
                  {((-511 : ℤ), (-257 : ℤ)), ((-171 : ℤ), (-257 : ℤ)), ((-86 : ℤ), (0 : ℤ)),
                    ((254 : ℤ), (0 : ℤ))} ∧
                sol 511 3 =
                  {((-1021 : ℤ), (-513 : ℤ)), ((-341 : ℤ), (-513 : ℤ)), ((-171 : ℤ), (1 : ℤ)),
                    ((509 : ℤ), (1 : ℤ))} := by
  intro N entry point returnC allowed pool arr buildC sol totalC parameters
  refine
    ⟨fun n hn d hd ht x y ↦ returns d n hd ht hn x y, ?_, stat1, stat2, stat3, exact256,
      exact511⟩
  intro n hn d dl dh x y h; have z := (returns d n dl dh (by
  omega) x y).mp h
  obtain ⟨A, B, hp, hv, _⟩ := memBuild.mp z; exact late hn dh hp hv dl

end MetaMathlibExt
