/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Asymmetric local fibers for the Catalan signature eleven and five -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def m : Fin 2 → ℤ :=
  ![11 ^ 13, 5 ^ 25]

private def p : Fin 2 → ℕ :=
  ![11, 5]

private def e : Fin 2 → ℕ :=
  ![5, 11]

private def s : Fin 2 → ℤ :=
  ![1, -1]

private def a : Fin 2 → ℤ :=
  ![11 ^ 9, 5 ^ 21]

private def sol (i : Fin 2) (x u : ℤ) : Prop :=
  m i ∣ x ^ (p i) - s i - ((p i : ℤ) ^ 2 * u) ^ (e i)

private def fiber (i : Fin 2) (v : ℕ) : ℕ :=
  ((range ((p i) ^ 3)).filter (fun u ↦ u ^ (e i) % ((p i) ^ 3) = v)).card

private def rep (i : Fin 2) (u j : ℕ) : ℤ :=
  (s i + a i * ((u : ℤ) ^ (e i) + (p i : ℤ) ^ 3 * j)) % (m i)

private theorem descend (p l : ℕ) {x y : ℤ} (hp : p.Prime) (od : Odd p) (h : (p : ℤ) ∣ x - y)
    (hx : ¬(p : ℤ) ∣ x) (large : (p : ℤ) ^ (l + 1) ∣ x ^ p - y ^ p) : (p : ℤ) ^ l ∣ x - y := by
  have z := pow_dvd_iff_le_emultiplicity.mp large
  rw [emultiplicity_pow_prime_sub_pow_prime (Nat.prime_iff_prime_int.mp hp) od h hx,
    Nat.cast_add, Nat.cast_one] at z
  exact
    pow_dvd_iff_le_emultiplicity.mpr
      ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp z)

private instance fact11 : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private instance fact5 : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private theorem equivC {p : ℕ} [Fact p.Prime] (x : ℤ) : Int.ModEq (p : ℤ) (x ^ p) x := by
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp; push_cast; exact ZMod.pow_card _

private theorem congrRoot {m p x y : ℤ} (large : m ∣ x - y) (dv : p ∣ m) : Int.ModEq p y x :=
  Int.modEq_iff_dvd.mpr (dvd_trans dv large)

private theorem norm0 (x u : ℤ) :
    sol 0 x u ↔ ∃ v : ℤ, x = (1) + 2357947691 * v ∧ (1331 : ℤ) ∣ v - u ^ 5 := by
  let power : ℤ := (121 * u) ^ 5
  have pu : (25937424601 : ℤ) ∣ power := by refine ⟨u ^ 5, ?_⟩; dsimp [power]; ring
  have formula (v : ℤ) :
    ((1) + 2357947691 * v) ^ 11 - (1) - power =
      25937424601 * (v - u ^ 5) +
        34522712143931 *
          ((1 * 11 ^ 86) *
                              v ^ 11 +
                            (1 * 11 ^ 78) *
                              v ^ 10 +
                          (5 * 11 ^ 69) *
                            v ^ 9 +
                        (15 * 11 ^ 60) *
                          v ^ 8 +
                      (30 * 11 ^ 51) * v ^ 7 +
                    (42 * 11 ^ 42) * v ^ 6 +
                  (42 * 11 ^ 33) * v ^ 5 +
                (30 * 11 ^ 24) * v ^ 4 +
              (62658722541234765) * v ^ 3 +
            (8857805) * v ^ 2) :=
    by dsimp [power]; ring
  have normalized (v : ℤ) : sol 0 ((1) + 2357947691 * v) u ↔ (1331 : ℤ) ∣ v - u ^ 5 := by
    change (34522712143931 : ℤ) ∣ ((1) + 2357947691 * v) ^ 11 - (1) - power ↔ _;
    rw [formula, dvd_add_left (dvd_mul_right _ _)];
    exact
      Int.mul_dvd_mul_iff_left (b := (1331 : ℤ)) (c := v - u ^ 5)
        (by decide : (25937424601 : ℤ) ≠ 0)
  constructor
  · intro hit; change (34522712143931 : ℤ) ∣ x ^ 11 - (1) - power at hit
    have large : (25937424601 : ℤ) ∣ x ^ 11 - (1) := by
      convert
          dvd_add (dvd_trans (by decide : (25937424601 : ℤ) ∣ 34522712143931) hit) pu using
          1
      ring
    have h0 : Int.ModEq 11 (1) x :=
      (congrRoot large (by decide : (11 : ℤ) ∣ 25937424601)).trans (equivC (p := 11) x)
    have h1 := Int.modEq_iff_dvd.mp h0
    have lift : (11 : ℤ) ^ 9 ∣ x - (1) :=
      descend 11 9 (y := (1)) (by decide) (by decide) h1 (by omega) (by norm_num; exact large)
    obtain ⟨v, hv⟩ := lift; have hx : x = (1) + 2357947691 * v := by norm_num at hv; omega
    refine ⟨v, hx, (normalized v).mp (hx ▸ hit)⟩
  · rintro ⟨v, rfl, hv⟩; exact (normalized v).mpr hv

private theorem norm1 (x u : ℤ) :
    sol 1 x u ↔ ∃ v : ℤ, x = (-1) + 476837158203125 * v ∧ (125 : ℤ) ∣ v - u ^ 11 := by
  let power : ℤ := (25 * u) ^ 11
  have pu : (2384185791015625 : ℤ) ∣ power := by refine ⟨u ^ 11, ?_⟩; dsimp [power]; ring
  have formula (v : ℤ) :
    ((-1) + 476837158203125 * v) ^ 5 - (-1) - power =
      2384185791015625 * (v - u ^ 11) +
        298023223876953125 *
          ((1 * 5 ^ 80) * v ^ 5 +
                (-1 * 5 ^ 60) * v ^ 4 +
              (2 * 5 ^ 39) * v ^ 3 +
            (-7629394531250) * v ^ 2) :=
    by dsimp [power]; ring
  have normalized (v : ℤ) : sol 1 ((-1) + 476837158203125 * v) u ↔ (125 : ℤ) ∣ v - u ^ 11 := by
    change (298023223876953125 : ℤ) ∣ ((-1) + 476837158203125 * v) ^ 5 - (-1) - power ↔ _
    rw [formula, dvd_add_left (dvd_mul_right _ _)];
    exact
      Int.mul_dvd_mul_iff_left (b := (125 : ℤ)) (c := v - u ^ 11)
        (by decide : (2384185791015625 : ℤ) ≠ 0)
  constructor
  · intro hit; change (298023223876953125 : ℤ) ∣ x ^ 5 - (-1) - power at hit
    have large : (2384185791015625 : ℤ) ∣ x ^ 5 - (-1) := by
      convert
          dvd_add (dvd_trans (by decide : (2384185791015625 : ℤ) ∣ 298023223876953125) hit)
            pu using
          1
      ring
    have h0 : Int.ModEq 5 (-1) x :=
      (congrRoot large (by decide : (5 : ℤ) ∣ 2384185791015625)).trans (equivC (p := 5) x)
    have h1 := Int.modEq_iff_dvd.mp h0
    have lift : (5 : ℤ) ^ 21 ∣ x - (-1) :=
      descend 5 21 (y := (-1)) (by decide) (by decide) h1 (by omega)
        (by norm_num; exact large)
    obtain ⟨v, hv⟩ := lift;
    have hx : x = (-1) + 476837158203125 * v := by norm_num at hv; omega
    refine ⟨v, hx, (normalized v).mp (hx ▸ hit)⟩
  · rintro ⟨v, rfl, hv⟩; exact (normalized v).mpr hv

private theorem normC (i : Fin 2) (x u : ℤ) :
    sol i x u ↔ ∃ v : ℤ, x = s i + a i * v ∧ (p i : ℤ) ^ 3 ∣ v - u ^ (e i) := by
  fin_cases i <;>
    first
    | exact norm0 x u
    | exact norm1 x u

private def ft (v : ℕ) : Prop :=
  fiber 0 v = (if v = 0 then 121 else if v % 11 = 1 ∨ v % 11 = 10 then 5 else 0)

private theorem count11C0 : ∀ t : Fin 12, ft (0 + t.val) := by unfold ft; decide +kernel

private theorem count11C1 : ∀ t : Fin 12, ft (12 + t.val) := by unfold ft; decide +kernel

private theorem count11C2 : ∀ t : Fin 12, ft (24 + t.val) := by unfold ft; decide +kernel

private theorem count11C3 : ∀ t : Fin 12, ft (36 + t.val) := by unfold ft; decide +kernel

private theorem count11C4 : ∀ t : Fin 12, ft (48 + t.val) := by unfold ft; decide +kernel

private theorem count11C5 : ∀ t : Fin 12, ft (60 + t.val) := by unfold ft; decide +kernel

private theorem count11C6 : ∀ t : Fin 12, ft (72 + t.val) := by unfold ft; decide +kernel

private theorem count11C7 : ∀ t : Fin 12, ft (84 + t.val) := by unfold ft; decide +kernel

private theorem count11C8 : ∀ t : Fin 12, ft (96 + t.val) := by unfold ft; decide +kernel

private theorem count11C9 : ∀ t : Fin 12, ft (108 + t.val) := by unfold ft; decide +kernel

private theorem count11C10 : ∀ t : Fin 12, ft (120 + t.val) := by unfold ft; decide +kernel

private theorem count11C11 : ∀ t : Fin 12, ft (132 + t.val) := by unfold ft; decide +kernel

private theorem count11C12 : ∀ t : Fin 12, ft (144 + t.val) := by unfold ft; decide +kernel

private theorem count11C13 : ∀ t : Fin 12, ft (156 + t.val) := by unfold ft; decide +kernel

private theorem count11C14 : ∀ t : Fin 12, ft (168 + t.val) := by unfold ft; decide +kernel

private theorem count11C15 : ∀ t : Fin 12, ft (180 + t.val) := by unfold ft; decide +kernel

private theorem count11C16 : ∀ t : Fin 12, ft (192 + t.val) := by unfold ft; decide +kernel

private theorem count11C17 : ∀ t : Fin 12, ft (204 + t.val) := by unfold ft; decide +kernel

private theorem count11C18 : ∀ t : Fin 12, ft (216 + t.val) := by unfold ft; decide +kernel

private theorem count11C19 : ∀ t : Fin 12, ft (228 + t.val) := by unfold ft; decide +kernel

private theorem count11C20 : ∀ t : Fin 12, ft (240 + t.val) := by unfold ft; decide +kernel

private theorem count11C21 : ∀ t : Fin 12, ft (252 + t.val) := by unfold ft; decide +kernel

private theorem count11C22 : ∀ t : Fin 12, ft (264 + t.val) := by unfold ft; decide +kernel

private theorem count11C23 : ∀ t : Fin 12, ft (276 + t.val) := by unfold ft; decide +kernel

private theorem count11C24 : ∀ t : Fin 12, ft (288 + t.val) := by unfold ft; decide +kernel

private theorem count11C25 : ∀ t : Fin 12, ft (300 + t.val) := by unfold ft; decide +kernel

private theorem count11C26 : ∀ t : Fin 12, ft (312 + t.val) := by unfold ft; decide +kernel

private theorem count11C27 : ∀ t : Fin 12, ft (324 + t.val) := by unfold ft; decide +kernel

private theorem count11C28 : ∀ t : Fin 12, ft (336 + t.val) := by unfold ft; decide +kernel

private theorem count11C29 : ∀ t : Fin 12, ft (348 + t.val) := by unfold ft; decide +kernel

private theorem count11C30 : ∀ t : Fin 12, ft (360 + t.val) := by unfold ft; decide +kernel

private theorem count11C31 : ∀ t : Fin 12, ft (372 + t.val) := by unfold ft; decide +kernel

private theorem count11C32 : ∀ t : Fin 12, ft (384 + t.val) := by unfold ft; decide +kernel

private theorem count11C33 : ∀ t : Fin 12, ft (396 + t.val) := by unfold ft; decide +kernel

private theorem count11C34 : ∀ t : Fin 12, ft (408 + t.val) := by unfold ft; decide +kernel

private theorem count11C35 : ∀ t : Fin 12, ft (420 + t.val) := by unfold ft; decide +kernel

private theorem count11C36 : ∀ t : Fin 12, ft (432 + t.val) := by unfold ft; decide +kernel

private theorem count11C37 : ∀ t : Fin 12, ft (444 + t.val) := by unfold ft; decide +kernel

private theorem count11C38 : ∀ t : Fin 12, ft (456 + t.val) := by unfold ft; decide +kernel

private theorem count11C39 : ∀ t : Fin 12, ft (468 + t.val) := by unfold ft; decide +kernel

private theorem count11C40 : ∀ t : Fin 12, ft (480 + t.val) := by unfold ft; decide +kernel

private theorem count11C41 : ∀ t : Fin 12, ft (492 + t.val) := by unfold ft; decide +kernel

private theorem count11C42 : ∀ t : Fin 12, ft (504 + t.val) := by unfold ft; decide +kernel

private theorem count11C43 : ∀ t : Fin 12, ft (516 + t.val) := by unfold ft; decide +kernel

private theorem count11C44 : ∀ t : Fin 12, ft (528 + t.val) := by unfold ft; decide +kernel

private theorem count11C45 : ∀ t : Fin 12, ft (540 + t.val) := by unfold ft; decide +kernel

private theorem count11C46 : ∀ t : Fin 12, ft (552 + t.val) := by unfold ft; decide +kernel

private theorem count11C47 : ∀ t : Fin 12, ft (564 + t.val) := by unfold ft; decide +kernel

private theorem count11C48 : ∀ t : Fin 12, ft (576 + t.val) := by unfold ft; decide +kernel

private theorem count11C49 : ∀ t : Fin 12, ft (588 + t.val) := by unfold ft; decide +kernel

private theorem count11C50 : ∀ t : Fin 12, ft (600 + t.val) := by unfold ft; decide +kernel

private theorem count11C51 : ∀ t : Fin 12, ft (612 + t.val) := by unfold ft; decide +kernel

private theorem count11C52 : ∀ t : Fin 12, ft (624 + t.val) := by unfold ft; decide +kernel

private theorem count11C53 : ∀ t : Fin 12, ft (636 + t.val) := by unfold ft; decide +kernel

private theorem count11C54 : ∀ t : Fin 12, ft (648 + t.val) := by unfold ft; decide +kernel

private theorem count11C55 : ∀ t : Fin 12, ft (660 + t.val) := by unfold ft; decide +kernel

private theorem count11C56 : ∀ t : Fin 12, ft (672 + t.val) := by unfold ft; decide +kernel

private theorem count11C57 : ∀ t : Fin 12, ft (684 + t.val) := by unfold ft; decide +kernel

private theorem count11C58 : ∀ t : Fin 12, ft (696 + t.val) := by unfold ft; decide +kernel

private theorem count11C59 : ∀ t : Fin 12, ft (708 + t.val) := by unfold ft; decide +kernel

private theorem count11C60 : ∀ t : Fin 12, ft (720 + t.val) := by unfold ft; decide +kernel

private theorem count11C61 : ∀ t : Fin 12, ft (732 + t.val) := by unfold ft; decide +kernel

private theorem count11C62 : ∀ t : Fin 12, ft (744 + t.val) := by unfold ft; decide +kernel

private theorem count11C63 : ∀ t : Fin 12, ft (756 + t.val) := by unfold ft; decide +kernel

private theorem count11C64 : ∀ t : Fin 12, ft (768 + t.val) := by unfold ft; decide +kernel

private theorem count11C65 : ∀ t : Fin 12, ft (780 + t.val) := by unfold ft; decide +kernel

private theorem count11C66 : ∀ t : Fin 12, ft (792 + t.val) := by unfold ft; decide +kernel

private theorem count11C67 : ∀ t : Fin 12, ft (804 + t.val) := by unfold ft; decide +kernel

private theorem count11C68 : ∀ t : Fin 12, ft (816 + t.val) := by unfold ft; decide +kernel

private theorem count11C69 : ∀ t : Fin 12, ft (828 + t.val) := by unfold ft; decide +kernel

private theorem count11C70 : ∀ t : Fin 12, ft (840 + t.val) := by unfold ft; decide +kernel

private theorem count11C71 : ∀ t : Fin 12, ft (852 + t.val) := by unfold ft; decide +kernel

private theorem count11C72 : ∀ t : Fin 12, ft (864 + t.val) := by unfold ft; decide +kernel

private theorem count11C73 : ∀ t : Fin 12, ft (876 + t.val) := by unfold ft; decide +kernel

private theorem count11C74 : ∀ t : Fin 12, ft (888 + t.val) := by unfold ft; decide +kernel

private theorem count11C75 : ∀ t : Fin 12, ft (900 + t.val) := by unfold ft; decide +kernel

private theorem count11C76 : ∀ t : Fin 12, ft (912 + t.val) := by unfold ft; decide +kernel

private theorem count11C77 : ∀ t : Fin 12, ft (924 + t.val) := by unfold ft; decide +kernel

private theorem count11C78 : ∀ t : Fin 12, ft (936 + t.val) := by unfold ft; decide +kernel

private theorem count11C79 : ∀ t : Fin 12, ft (948 + t.val) := by unfold ft; decide +kernel

private theorem count11C80 : ∀ t : Fin 12, ft (960 + t.val) := by unfold ft; decide +kernel

private theorem count11C81 : ∀ t : Fin 12, ft (972 + t.val) := by unfold ft; decide +kernel

private theorem count11C82 : ∀ t : Fin 12, ft (984 + t.val) := by unfold ft; decide +kernel

private theorem count11C83 : ∀ t : Fin 12, ft (996 + t.val) := by unfold ft; decide +kernel

private theorem count11C84 : ∀ t : Fin 12, ft (1008 + t.val) := by unfold ft; decide +kernel

private theorem count11C85 : ∀ t : Fin 12, ft (1020 + t.val) := by unfold ft; decide +kernel

private theorem count11C86 : ∀ t : Fin 12, ft (1032 + t.val) := by unfold ft; decide +kernel

private theorem count11C87 : ∀ t : Fin 12, ft (1044 + t.val) := by unfold ft; decide +kernel

private theorem count11C88 : ∀ t : Fin 12, ft (1056 + t.val) := by unfold ft; decide +kernel

private theorem count11C89 : ∀ t : Fin 12, ft (1068 + t.val) := by unfold ft; decide +kernel

private theorem count11C90 : ∀ t : Fin 12, ft (1080 + t.val) := by unfold ft; decide +kernel

private theorem count11C91 : ∀ t : Fin 12, ft (1092 + t.val) := by unfold ft; decide +kernel

private theorem count11C92 : ∀ t : Fin 12, ft (1104 + t.val) := by unfold ft; decide +kernel

private theorem count11C93 : ∀ t : Fin 12, ft (1116 + t.val) := by unfold ft; decide +kernel

private theorem count11C94 : ∀ t : Fin 12, ft (1128 + t.val) := by unfold ft; decide +kernel

private theorem count11C95 : ∀ t : Fin 12, ft (1140 + t.val) := by unfold ft; decide +kernel

private theorem count11C96 : ∀ t : Fin 12, ft (1152 + t.val) := by unfold ft; decide +kernel

private theorem count11C97 : ∀ t : Fin 12, ft (1164 + t.val) := by unfold ft; decide +kernel

private theorem count11C98 : ∀ t : Fin 12, ft (1176 + t.val) := by unfold ft; decide +kernel

private theorem count11C99 : ∀ t : Fin 12, ft (1188 + t.val) := by unfold ft; decide +kernel

private theorem count11C100 : ∀ t : Fin 12, ft (1200 + t.val) := by unfold ft; decide +kernel

private theorem count11C101 : ∀ t : Fin 12, ft (1212 + t.val) := by unfold ft; decide +kernel

private theorem count11C102 : ∀ t : Fin 12, ft (1224 + t.val) := by unfold ft; decide +kernel

private theorem count11C103 : ∀ t : Fin 12, ft (1236 + t.val) := by unfold ft; decide +kernel

private theorem count11C104 : ∀ t : Fin 12, ft (1248 + t.val) := by unfold ft; decide +kernel

private theorem count11C105 : ∀ t : Fin 12, ft (1260 + t.val) := by unfold ft; decide +kernel

private theorem count11C106 : ∀ t : Fin 12, ft (1272 + t.val) := by unfold ft; decide +kernel

private theorem count11C107 : ∀ t : Fin 12, ft (1284 + t.val) := by unfold ft; decide +kernel

private theorem count11C108 : ∀ t : Fin 12, ft (1296 + t.val) := by unfold ft; decide +kernel

private theorem count11C109 : ∀ t : Fin 12, ft (1308 + t.val) := by unfold ft; decide +kernel

private theorem count11C110 : ∀ t : Fin 11, ft (1320 + t.val) := by unfold ft; decide +kernel

private theorem count11 (n : ℕ) (hn : n ≤ 1330) : ft n := by
  by_cases high : 1320 ≤ n
  · let t : Fin 11 := ⟨n - 1320, by omega⟩; have e : 1320 + t.val = n := by dsimp [t]; omega
    exact e ▸ count11C110 t
  let b : Fin 110 := ⟨n / 12, by omega⟩; let t : Fin 12 := Fin.ofNat 12 n;
  have h : ∀ b : Fin 110, ft (12 * b.val + t.val) := by
    intro b; fin_cases b
    · exact count11C0 t
    · exact count11C1 t
    · exact count11C2 t
    · exact count11C3 t
    · exact count11C4 t
    · exact count11C5 t
    · exact count11C6 t
    · exact count11C7 t
    · exact count11C8 t
    · exact count11C9 t
    · exact count11C10 t
    · exact count11C11 t
    · exact count11C12 t
    · exact count11C13 t
    · exact count11C14 t
    · exact count11C15 t
    · exact count11C16 t
    · exact count11C17 t
    · exact count11C18 t
    · exact count11C19 t
    · exact count11C20 t
    · exact count11C21 t
    · exact count11C22 t
    · exact count11C23 t
    · exact count11C24 t
    · exact count11C25 t
    · exact count11C26 t
    · exact count11C27 t
    · exact count11C28 t
    · exact count11C29 t
    · exact count11C30 t
    · exact count11C31 t
    · exact count11C32 t
    · exact count11C33 t
    · exact count11C34 t
    · exact count11C35 t
    · exact count11C36 t
    · exact count11C37 t
    · exact count11C38 t
    · exact count11C39 t
    · exact count11C40 t
    · exact count11C41 t
    · exact count11C42 t
    · exact count11C43 t
    · exact count11C44 t
    · exact count11C45 t
    · exact count11C46 t
    · exact count11C47 t
    · exact count11C48 t
    · exact count11C49 t
    · exact count11C50 t
    · exact count11C51 t
    · exact count11C52 t
    · exact count11C53 t
    · exact count11C54 t
    · exact count11C55 t
    · exact count11C56 t
    · exact count11C57 t
    · exact count11C58 t
    · exact count11C59 t
    · exact count11C60 t
    · exact count11C61 t
    · exact count11C62 t
    · exact count11C63 t
    · exact count11C64 t
    · exact count11C65 t
    · exact count11C66 t
    · exact count11C67 t
    · exact count11C68 t
    · exact count11C69 t
    · exact count11C70 t
    · exact count11C71 t
    · exact count11C72 t
    · exact count11C73 t
    · exact count11C74 t
    · exact count11C75 t
    · exact count11C76 t
    · exact count11C77 t
    · exact count11C78 t
    · exact count11C79 t
    · exact count11C80 t
    · exact count11C81 t
    · exact count11C82 t
    · exact count11C83 t
    · exact count11C84 t
    · exact count11C85 t
    · exact count11C86 t
    · exact count11C87 t
    · exact count11C88 t
    · exact count11C89 t
    · exact count11C90 t
    · exact count11C91 t
    · exact count11C92 t
    · exact count11C93 t
    · exact count11C94 t
    · exact count11C95 t
    · exact count11C96 t
    · exact count11C97 t
    · exact count11C98 t
    · exact count11C99 t
    · exact count11C100 t
    · exact count11C101 t
    · exact count11C102 t
    · exact count11C103 t
    · exact count11C104 t
    · exact count11C105 t
    · exact count11C106 t
    · exact count11C107 t
    · exact count11C108 t
    · exact count11C109 t
  have e : 12 * b.val + t.val = n := by change 12 * (n / 12) + n % 12 = n; omega
  exact e ▸ h b

private theorem residues (i : Fin 2) (u : ℕ) (x : ℤ) :
    sol i x u ↔ ∃ j : Fin (p i), x % (m i) = rep i u j.val := by
  rw [normC];
  have modulus : m i = (a i * (p i : ℤ) ^ 3) * (p i : ℤ) :=
    (by decide +kernel : ∀ i : Fin 2, m i = (a i * (p i : ℤ) ^ 3) * (p i : ℤ)) i
  have pos : 0 < (p i : ℤ) := (by decide +kernel : ∀ i : Fin 2, 0 < (p i : ℤ)) i
  constructor
  · rintro ⟨v, hv, t, ht⟩;
    let j : Fin (p i) := ⟨(t % (p i : ℤ)).toNat, by have l := Int.emod_lt_of_pos t pos; omega⟩
    refine ⟨j, ?_⟩; unfold rep; change Int.ModEq (m i) x _; apply Int.modEq_iff_dvd.mpr;
    use -(t / (p i : ℤ))
    have e : (j.val : ℤ) = t % (p i : ℤ) := by
      dsimp [j]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [e, hv, modulus]; have z := Int.emod_add_mul_ediv t (p i : ℤ);
    linear_combination -(a i) * ht + (a i) * (p i : ℤ) ^ 3 * z
  · rintro ⟨j, h⟩;
    change Int.ModEq (m i) x (s i + a i * ((u : ℤ) ^ e i + (p i : ℤ) ^ 3 * j.val)) at h;
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp h
    rw [modulus] at hz;
    refine ⟨(u : ℤ) ^ e i + (p i : ℤ) ^ 3 * ((j.val : ℤ) - (p i : ℤ) * z), ?_, ?_⟩
    · linear_combination -hz
    · use (j.val : ℤ) - (p i : ℤ) * z; ring

private theorem inj (i : Fin 2) (u : ℕ) :
    Function.Injective (fun j : Fin (p i) ↦ rep i u j.val) := by
  intro j l eq; unfold rep at eq;
  have h := Int.modEq_iff_dvd.mp (show Int.ModEq (m i) _ _ from eq)
  obtain ⟨z, hz⟩ := h;
  have m : m i = (a i * (p i : ℤ) ^ 3) * (p i : ℤ) :=
    (by decide +kernel : ∀ i : Fin 2, m i = (a i * (p i : ℤ) ^ 3) * (p i : ℤ)) i
  have ne : a i * (p i : ℤ) ^ 3 ≠ 0 :=
    (by decide +kernel : ∀ i : Fin 2, a i * (p i : ℤ) ^ 3 ≠ 0) i
  have e : ((l.val : ℤ) - (j.val : ℤ)) = (p i : ℤ) * z := by
    apply mul_left_cancel₀ ne
    rw [m] at hz; linear_combination hz
  have hj : (j.val : ℤ) % (p i : ℤ) = j.val :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)
  have hl : (l.val : ℤ) % (p i : ℤ) = l.val :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l.isLt)
  have v : Int.ModEq (p i : ℤ) (j.val : ℤ) l.val := Int.modEq_iff_dvd.mpr ⟨z, e⟩;
  change _ % _ = _ % _ at v; rw [hj, hl] at v; exact Fin.ext (by exact_mod_cast v)

private theorem pairInj (i : Fin 2) :
    Function.Injective
      (fun z : Fin ((m i).toNat / (p i) ^ 2) × Fin (p i) ↦
        ((p i : ℤ) ^ 2 * z.1.val, rep i z.1.val z.2.val)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ eq; have h := Prod.mk.inj eq;
  have ne : (p i : ℤ) ^ 2 ≠ 0 := (by decide +kernel : ∀ i : Fin 2, (p i : ℤ) ^ 2 ≠ 0) i
  have ac : a = c := Fin.ext (by
  exact_mod_cast mul_left_cancel₀ ne h.1); subst c
  exact Prod.ext rfl (inj i a.val h.2)

/-- **Asymmetric local fibers for the Catalan signature eleven and five**

For the congruence $x^{11}-y^5\equiv1\pmod{11^{13}}$ put $y=11^2u$. All solutions have
$x=1+11^9v$ with $v\equiv u^5\pmod{1331}$, and conversely. At modulus $5^{25}$ put
$x=5^2u$. The corresponding condition is $y=-1+5^{21}v$, $v\equiv u^{11}\pmod{125}$.

At eleven the normalized image consists of zero and the 242 residues congruent to $1$ or
$-1$ modulo eleven. The zero fiber has size 121 and each nonzero fiber has size five.
At five the image consists of zero and the 100 units, with fiber sizes 25 and one.
For each square-divisible base there are eleven and five choices of the other base in the
respective full moduli. The pair counts are $11^{12}$ and $5^{24}$. No integral solution is
asserted by these finite local conditions.

Source: Andrew Granville,
[The latest on Catalan’s conjecture](https://dms.umontreal.ca/~andrew/PDF/catalan.pdf#page=3),
undated preprint on the author's Université de Montréal page (no date stated), equation (1′) on
p. 1 and the strengthening of Cassels’s divisibility on p. 3. The local fiber criteria and
multiplicities for the selected exponents are derived here. -/
public theorem asymmetric_local_fibers_for_the_catalan_signature_eleven_five :
    let m : Fin 2 → ℤ := ![11 ^ 13, 5 ^ 25]
    let p : Fin 2 → ℕ := ![11, 5]
    let e : Fin 2 → ℕ := ![5, 11]
    let s : Fin 2 → ℤ := ![1, -1]
    let a : Fin 2 → ℤ := ![11 ^ 9, 5 ^ 21]
    let sol (i : Fin 2) (x u : ℤ) : Prop :=
      m i ∣ x ^ (p i) - s i - ((p i : ℤ) ^ 2 * u) ^ (e i)
    let fiber (i : Fin 2) (v : ℕ) : ℕ :=
      ((range ((p i) ^ 3)).filter (fun u ↦ u ^ (e i) % ((p i) ^ 3) = v)).card
    let rep (i : Fin 2) (u j : ℕ) : ℤ :=
      (s i + a i * ((u : ℤ) ^ (e i) + (p i : ℤ) ^ 3 * j)) % (m i)
    (∀ i : Fin 2,
        ∀ x u : ℤ, sol i x u ↔ ∃ v : ℤ, x = s i + a i * v ∧ (p i : ℤ) ^ 3 ∣ v - u ^ (e i)) ∧
      (∀ v : ℕ,
          v < 1331 →
            fiber 0 v = (if v = 0 then 121 else if v % 11 = 1 ∨ v % 11 = 10 then 5 else 0)) ∧
        (∀ v : ℕ, v < 125 → fiber 1 v = (if v = 0 then 25 else if v % 5 = 0 then 0 else 1)) ∧
          (∀ i : Fin 2,
              ∀ u : ℕ, ∀ x : ℤ, sol i x u ↔ ∃! j : Fin (p i), x % (m i) = rep i u j.val) ∧
            (∀ i : Fin 2,
              (univ.image
                    (fun z : Fin ((m i).toNat / (p i) ^ 2) × Fin (p i) ↦
                      ((p i : ℤ) ^ 2 * z.1.val, rep i z.1.val z.2.val))).card =
                (![11 ^ 12, 5 ^ 24] : Fin 2 → ℕ) i) := by
  intro m p e s a sol fiber rep
  refine ⟨normC, fun v hv ↦ count11 v (by omega), ?_, ?_, ?_⟩
  · intro v h;
    exact
      (by decide +kernel :
          ∀ v : Fin 125,
            MetaMathlibExt.fiber 1 v.val =
              (if v.val = 0 then 25 else if v.val % 5 = 0 then 0 else 1))
        ⟨v, h⟩
  · intro i u x; change MetaMathlibExt.sol i x u ↔ _; rw [residues]; constructor
    · rintro ⟨j, h⟩; exact ⟨j, h, fun l hl ↦ inj i u (hl.symm.trans h)⟩
    · rintro ⟨j, h, _⟩; exact ⟨j, h⟩
  · intro i;
    change
      (univ.image
            (fun z :
                Fin ((MetaMathlibExt.m i).toNat / (MetaMathlibExt.p i) ^ 2) ×
                  Fin (MetaMathlibExt.p i) ↦
              ((MetaMathlibExt.p i : ℤ) ^ 2 * z.1.val,
                MetaMathlibExt.rep i z.1.val z.2.val))).card =
        _;
    rw [card_image_of_injective _ (pairInj i), card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin];
    exact
      (by decide +kernel :
          ∀ i : Fin 2,
            ((MetaMathlibExt.m i).toNat / (MetaMathlibExt.p i) ^ 2) * MetaMathlibExt.p i =
              (![11 ^ 12, 5 ^ 24] : Fin 2 → ℕ) i)
        i

end MetaMathlibExt
