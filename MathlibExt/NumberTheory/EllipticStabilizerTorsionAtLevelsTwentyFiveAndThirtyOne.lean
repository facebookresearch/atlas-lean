/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Elliptic stabilizer torsion at levels twenty-five and thirty-one -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def vec25 : Fin 30 → ℤ × ℤ :=
  ![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1),
    (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1),
    (21, 1), (22, 1), (23, 1), (24, 1), (1, 0), (1, 5), (1, 10), (1, 15), (1, 20)]

private def idx25 (c d : ℤ) : Fin 30 :=
  Fin.ofNat 30
    (((List.finRange 30).find? (fun k ↦ (c * (vec25 k).2 - d * (vec25 k).1) % 25 == 0)).getD
        0).val

private def sig25 (i : Fin 30) : Fin 30 :=
  let (c, d) := vec25 i;
  idx25 d (-c)

private def rot25 (i : Fin 30) : Fin 30 :=
  let (c, d) := vec25 i;
  idx25 (c + d) (-c)

private def trans25 (i : Fin 30) : Fin 30 :=
  let (c, d) := vec25 i;
  idx25 c (c + d)

private def orbs25 : List (List (Fin 30)) :=
  [[0],
    [1, 13, 17, 19, 26, 21, 18, 22, 14, 27, 16, 23, 2, 9, 28, 11, 3, 7, 4, 29, 6, 8, 12, 24,
      25],
    [5], [10], [15], [20]]

private def lab25 (i : Fin 30) : ℕ :=
  (orbs25).findIdx (fun l ↦ l.contains i)

private def boundary25 (i : Fin 30) (j : Fin 6) : ℤ :=
  (if lab25 i = j.val then 1 else 0) - (if lab25 (sig25 i) = j.val then 1 else 0)

private def free25 : Fin 5 → Fin 30 :=
  ![25, 26, 27, 28, 29]

private def bd25 (v : Fin 5 → ℚ) (j : Fin 6) : ℚ :=
  ∑ k : Fin 5, v k * (boundary25 (free25 k) j : ℤ)

private def valid25 {G : Type} [_inst : AddCommGroup G] (f : Fin 30 → G) : Prop :=
  ∀ i : Fin 30, f i + f (sig25 i) = 0 ∧ f i + f (rot25 i) + f (rot25 (rot25 i)) = 0

private def expand25 {G : Type} [_inst : AddCommGroup G] (v : Fin 5 → G) (t : G) :
    Fin 30 → G :=
  ![-(v 0), 0, t, t, 0, -(v 4), 0, -(t), -(t), 0, -(v 3), 0, -(t), -(t), 0, -(v 2), 0, -(t),
    t, 0, -(v 1), 0, t, t, 0, v 0, v 1, v 2, v 3, v 4]

private def vec31 : Fin 32 → ℤ × ℤ :=
  ![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1),
    (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1),
    (21, 1), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (28, 1), (29, 1), (30, 1),
    (1, 0)]

private def idx31 (c d : ℤ) : Fin 32 :=
  Fin.ofNat 32
    (((List.finRange 32).find? (fun k ↦ (c * (vec31 k).2 - d * (vec31 k).1) % 31 == 0)).getD
        0).val

private def sig31 (i : Fin 32) : Fin 32 :=
  let (c, d) := vec31 i;
  idx31 d (-c)

private def rot31 (i : Fin 32) : Fin 32 :=
  let (c, d) := vec31 i;
  idx31 (c + d) (-c)

private def trans31 (i : Fin 32) : Fin 32 :=
  let (c, d) := vec31 i;
  idx31 c (c + d)

private def orbs31 : List (List (Fin 32)) :=
  [[0],
    [1, 16, 21, 8, 25, 26, 9, 4, 7, 28, 17, 13, 12, 20, 29, 2, 11, 19, 18, 14, 3, 24, 27, 22,
      5, 6, 23, 10, 15, 30, 31]]

private def lab31 (i : Fin 32) : ℕ :=
  (orbs31).findIdx (fun l ↦ l.contains i)

private def boundary31 (i : Fin 32) (j : Fin 2) : ℤ :=
  (if lab31 i = j.val then 1 else 0) - (if lab31 (sig31 i) = j.val then 1 else 0)

private def free31 : Fin 5 → Fin 32 :=
  ![19, 27, 28, 29, 31]

private def bd31 (v : Fin 5 → ℚ) (j : Fin 2) : ℚ :=
  ∑ k : Fin 5, v k * (boundary31 (free31 k) j : ℤ)

private def valid31 {G : Type} [_inst : AddCommGroup G] (f : Fin 32 → G) : Prop :=
  ∀ i : Fin 32, f i + f (sig31 i) = 0 ∧ f i + f (rot31 i) + f (rot31 (rot31 i)) = 0

private def expand31 {G : Type} [_inst : AddCommGroup G] (v : Fin 5 → G) (t : G) :
    Fin 32 → G :=
  ![-(v 4), 0, v 3, v 2, -(v 1) + v 2 + t, t, -(t), -(v 1) + v 2, -(v 1), -(v 1) + t, -(v 2),
    -(v 2) + v 3, -(v 0) + -(v 2) + v 3, -(v 0), v 2 + -(v 3), -(v 3), -(v 3), v 2 + -(v 3),
    v 0 + v 2 + -(v 3), v 0, -(v 2) + v 3, -(v 2), v 1 + -(v 2), v 1 + -(v 2) + -(t),
    v 1 + -(t), -(t), t, v 1, v 2, v 3, 0, v 4]

private theorem geo25 :
    (∀ c d : Fin 25,
        (c.val.gcd d.val).Coprime 25 →
          (List.finRange 30).countP
              (fun i ↦ ((c.val : ℤ) * (vec25 i).2 - (d.val : ℤ) * (vec25 i).1) % 25 == 0) =
            1) ∧
      (List.finRange 30).countP (fun i ↦ sig25 i == i) = 2 ∧
        (List.finRange 30).countP (fun i ↦ rot25 i == i) = 0 ∧
          (orbs25.flatten.Nodup ∧
              orbs25.flatten.toFinset = univ ∧
                orbs25.map List.length = [1, 25, 1, 1, 1, 1] ∧
                  ∀ l ∈ orbs25, l.map trans25 = l.rotate 1) ∧
            (∀ i j,
                boundary25 i j + boundary25 (sig25 i) j = 0 ∧
                  boundary25 i j + boundary25 (rot25 i) j + boundary25 (rot25 (rot25 i)) j =
                    0) ∧
              ∀ j, boundary25 23 j = 0 :=
  by repeat' apply And.intro <;> decide +kernel

private theorem recover25 {G : Type} [_inst : AddCommGroup G] (f : Fin 30 → G)
    (h : valid25 f) : (2 : ℤ) • f 23 = 0 ∧ f = expand25 (f ∘ free25) (f 23) := by
  have e0 : f 0 + f 25 = 0 := (h 0).1
  have e1 : f 1 + f 24 = 0 := (h 1).1
  have e2 : f 2 + f 12 = 0 := (h 2).1
  have e3 : f 3 + f 8 = 0 := (h 3).1
  have e4 : f 4 + f 6 = 0 := (h 4).1
  have e5 : f 5 + f 29 = 0 := (h 5).1
  have e7 : f 7 + f 7 = 0 := (h 7).1
  have e9 : f 9 + f 11 = 0 := (h 9).1
  have e10 : f 10 + f 28 = 0 := (h 10).1
  have e13 : f 13 + f 23 = 0 := (h 13).1
  have e14 : f 14 + f 16 = 0 := (h 14).1
  have e15 : f 15 + f 27 = 0 := (h 15).1
  have e17 : f 17 + f 22 = 0 := (h 17).1
  have e19 : f 19 + f 21 = 0 := (h 19).1
  have e20 : f 20 + f 26 = 0 := (h 20).1
  have e30 : f 0 + f 25 + f 24 = 0 := (h 0).2
  have e31 : f 1 + f 23 + f 12 = 0 := (h 1).2
  have e32 : f 2 + f 11 + f 8 = 0 := (h 2).2
  have e33 : f 3 + f 7 + f 6 = 0 := (h 3).2
  have e34 : f 4 + f 5 + f 29 = 0 := (h 4).2
  have e39 : f 9 + f 10 + f 28 = 0 := (h 9).2
  have e43 : f 13 + f 22 + f 16 = 0 := (h 13).2
  have e44 : f 14 + f 15 + f 27 = 0 := (h 14).2
  have e47 : f 17 + f 21 + f 18 = 0 := (h 17).2
  have e49 : f 19 + f 20 + f 26 = 0 := (h 19).2
  constructor
  · linear_combination (norm := module)
      (-2 : ℤ) • (e0) + (-2 : ℤ) • (e1) + (-2 : ℤ) • (e2) + (-2 : ℤ) • (e3) +
                            (-2 : ℤ) • (e4) +
                          (-2 : ℤ) • (e5) +
                        -(e7) +
                      (-2 : ℤ) • (e9) +
                    (-2 : ℤ) • (e10) +
                  (2 : ℤ) • (e30) +
                (2 : ℤ) • (e31) +
              (2 : ℤ) • (e32) +
            (2 : ℤ) • (e33) +
          (2 : ℤ) • (e34) +
        (2 : ℤ) • (e39)
  · funext i; fin_cases i
    · change f 0 = -(f 25); linear_combination (norm := module) e0
    · change f 1 = 0; linear_combination (norm := module) e0 + e1 + -(e30)
    · change f 2 = f 23; linear_combination (norm := module) e0 + e1 + e2 + -(e30) + -(e31)
    · change f 3 = f 23;
      linear_combination (norm := module)
        e0 + e1 + e2 + e3 + e9 + e10 + -(e30) + -(e31) + -(e32) + -(e39)
    · change f 4 = 0; linear_combination (norm := module) -(e5) + e34
    · change f 5 = -(f 29); linear_combination (norm := module) e5
    · change f 6 = 0; linear_combination (norm := module) e4 + e5 + -(e34)
    · change f 7 = -(f 23);
      linear_combination (norm := module)
        -(e0) + -(e1) + -(e2) + -(e3) + -(e4) + -(e5) + -(e9) + -(e10) + e30 + e31 + e32 +
              e33 +
            e34 +
          e39
    · change f 8 = -(f 23);
      linear_combination (norm := module)
        -(e0) + -(e1) + -(e2) + -(e9) + -(e10) + e30 + e31 + e32 + e39
    · change f 9 = 0; linear_combination (norm := module) -(e10) + e39
    · change f 10 = -(f 28); linear_combination (norm := module) e10
    · change f 11 = 0; linear_combination (norm := module) e9 + e10 + -(e39)
    · change f 12 = -(f 23); linear_combination (norm := module) -(e0) + -(e1) + e30 + e31
    · change f 13 = -(f 23); linear_combination (norm := module) e13
    · change f 14 = 0; linear_combination (norm := module) -(e15) + e44
    · change f 15 = -(f 27); linear_combination (norm := module) e15
    · change f 16 = 0; linear_combination (norm := module) e14 + e15 + -(e44)
    · change f 17 = -(f 23);
      linear_combination (norm := module) e13 + e14 + e15 + e17 + -(e43) + -(e44)
    · change f 18 = f 23;
      linear_combination (norm := module)
        -(e13) + -(e14) + -(e15) + -(e17) + -(e19) + -(e20) + e43 + e44 + e47 + e49
    · change f 19 = 0; linear_combination (norm := module) -(e20) + e49
    · change f 20 = -(f 26); linear_combination (norm := module) e20
    · change f 21 = 0; linear_combination (norm := module) e19 + e20 + -(e49)
    · change f 22 = f 23;
      linear_combination (norm := module) -(e13) + -(e14) + -(e15) + e43 + e44
    · rfl
    · change f 24 = 0; linear_combination (norm := module) -(e0) + e30
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

private theorem realize25 {G : Type} [_inst : AddCommGroup G] (v : Fin 5 → G) (t : G)
    (h : (2 : ℤ) • t = 0) :
    valid25 (expand25 v t) ∧ (∀ j, expand25 v t (free25 j) = v j) ∧ expand25 v t 23 = t := by
  refine ⟨?_, ?_, rfl⟩
  · intro i; fin_cases i
    · change (-(v 0)) + (v 0) = 0 ∧ (-(v 0)) + (v 0) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (t) + (-(t)) = 0; constructor
      · module
      · module
    · change (t) + (-(t)) = 0 ∧ (t) + (0) + (-(t)) = 0; constructor
      · module
      · module
    · change (t) + (-(t)) = 0 ∧ (t) + (-(t)) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (-(v 4)) + (v 4) = 0; constructor
      · module
      · module
    · change (-(v 4)) + (v 4) = 0 ∧ (-(v 4)) + (v 4) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (t) + (-(t)) = 0; constructor
      · module
      · module
    · change (-(t)) + (-(t)) = 0 ∧ (-(t)) + (0) + (t) = 0; constructor
      · linear_combination (norm := module) -(h)
      · module
    · change (-(t)) + (t) = 0 ∧ (-(t)) + (t) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (-(v 3)) + (v 3) = 0; constructor
      · module
      · module
    · change (-(v 3)) + (v 3) = 0 ∧ (-(v 3)) + (v 3) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (-(t)) + (t) = 0; constructor
      · module
      · module
    · change (-(t)) + (t) = 0 ∧ (-(t)) + (0) + (t) = 0; constructor
      · module
      · module
    · change (-(t)) + (t) = 0 ∧ (-(t)) + (t) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (-(v 2)) + (v 2) = 0; constructor
      · module
      · module
    · change (-(v 2)) + (v 2) = 0 ∧ (-(v 2)) + (v 2) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (-(t)) + (t) = 0; constructor
      · module
      · module
    · change (-(t)) + (t) = 0 ∧ (-(t)) + (0) + (t) = 0; constructor
      · module
      · module
    · change (t) + (t) = 0 ∧ (t) + (-(t)) + (0) = 0; constructor
      · linear_combination (norm := module) h
      · module
    · change (0) + (0) = 0 ∧ (0) + (-(v 1)) + (v 1) = 0; constructor
      · module
      · module
    · change (-(v 1)) + (v 1) = 0 ∧ (-(v 1)) + (v 1) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (t) + (-(t)) = 0; constructor
      · module
      · module
    · change (t) + (-(t)) = 0 ∧ (t) + (0) + (-(t)) = 0; constructor
      · module
      · module
    · change (t) + (-(t)) = 0 ∧ (t) + (-(t)) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (-(v 0)) + (v 0) = 0; constructor
      · module
      · module
    · change (v 0) + (-(v 0)) = 0 ∧ (v 0) + (0) + (-(v 0)) = 0; constructor
      · module
      · module
    · change (v 1) + (-(v 1)) = 0 ∧ (v 1) + (0) + (-(v 1)) = 0; constructor
      · module
      · module
    · change (v 2) + (-(v 2)) = 0 ∧ (v 2) + (0) + (-(v 2)) = 0; constructor
      · module
      · module
    · change (v 3) + (-(v 3)) = 0 ∧ (v 3) + (0) + (-(v 3)) = 0; constructor
      · module
      · module
    · change (v 4) + (-(v 4)) = 0 ∧ (v 4) + (0) + (-(v 4)) = 0; constructor
      · module
      · module
  · intro j; fin_cases j <;> rfl

private theorem bvalues25 :
    ∀ i : Fin 5,
      ∀ j : Fin 6,
        boundary25 (free25 i) j =
          (![![-1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, -1], ![0, 1, 0, 0, -1, 0],
                ![0, 1, 0, -1, 0, 0], ![0, 1, -1, 0, 0, 0]]
              i j :
            ℤ) :=
  by decide +kernel

private theorem kernel25 : ∀ v : Fin 5 → ℚ, (∀ j, bd25 v j = 0) ↔ (∀ k, v k = 0) := by
  intro v;
  have calcB (j : Fin 6) :
    bd25 v j = ![-(v 0), v 0 + v 1 + v 2 + v 3 + v 4, -(v 4), -(v 3), -(v 2), -(v 1)] j := by
    unfold bd25; simp_rw [bvalues25]; fin_cases j <;> norm_num [Fin.sum_univ_succ]; ring
  simp_rw [calcB]; constructor
  · intro h k; fin_cases k
    · have z := h 0; change -(v 0) = 0 at z; simpa using z
    · have z := h 5; change -(v 1) = 0 at z; simpa using z
    · have z := h 4; change -(v 2) = 0 at z; simpa using z
    · have z := h 3; change -(v 3) = 0 at z; simpa using z
    · have z := h 2; change -(v 4) = 0 at z; simpa using z
  · intro h j; fin_cases j <;> simp [h]

private theorem geo31 :
    (∀ c d : Fin 31,
        (c.val.gcd d.val).Coprime 31 →
          (List.finRange 32).countP
              (fun i ↦ ((c.val : ℤ) * (vec31 i).2 - (d.val : ℤ) * (vec31 i).1) % 31 == 0) =
            1) ∧
      (List.finRange 32).countP (fun i ↦ sig31 i == i) = 0 ∧
        (List.finRange 32).countP (fun i ↦ rot31 i == i) = 2 ∧
          (orbs31.flatten.Nodup ∧
              orbs31.flatten.toFinset = univ ∧
                orbs31.map List.length = [1, 31] ∧ ∀ l ∈ orbs31, l.map trans31 = l.rotate 1) ∧
            (∀ i j,
                boundary31 i j + boundary31 (sig31 i) j = 0 ∧
                  boundary31 i j + boundary31 (rot31 i) j + boundary31 (rot31 (rot31 i)) j =
                    0) ∧
              ∀ j, boundary31 26 j = 0 :=
  by repeat' apply And.intro <;> decide +kernel

private theorem recover31 {G : Type} [_inst : AddCommGroup G] (f : Fin 32 → G)
    (h : valid31 f) : (3 : ℤ) • f 26 = 0 ∧ f = expand31 (f ∘ free31) (f 26) := by
  have e0 : f 0 + f 31 = 0 := (h 0).1
  have e1 : f 1 + f 30 = 0 := (h 1).1
  have e2 : f 2 + f 15 = 0 := (h 2).1
  have e3 : f 3 + f 10 = 0 := (h 3).1
  have e4 : f 4 + f 23 = 0 := (h 4).1
  have e5 : f 5 + f 6 = 0 := (h 5).1
  have e7 : f 7 + f 22 = 0 := (h 7).1
  have e8 : f 8 + f 27 = 0 := (h 8).1
  have e9 : f 9 + f 24 = 0 := (h 9).1
  have e11 : f 11 + f 14 = 0 := (h 11).1
  have e12 : f 12 + f 18 = 0 := (h 12).1
  have e13 : f 13 + f 19 = 0 := (h 13).1
  have e16 : f 16 + f 29 = 0 := (h 16).1
  have e17 : f 17 + f 20 = 0 := (h 17).1
  have e21 : f 21 + f 28 = 0 := (h 21).1
  have e25 : f 25 + f 26 = 0 := (h 25).1
  have e32 : f 0 + f 31 + f 30 = 0 := (h 0).2
  have e33 : f 1 + f 29 + f 15 = 0 := (h 1).2
  have e34 : f 2 + f 14 + f 10 = 0 := (h 2).2
  have e35 : f 3 + f 9 + f 23 = 0 := (h 3).2
  have e36 : f 4 + f 22 + f 6 = 0 := (h 4).2
  have e37 : f 5 + f 5 + f 5 = 0 := (h 5).2
  have e39 : f 7 + f 21 + f 27 = 0 := (h 7).2
  have e40 : f 8 + f 26 + f 24 = 0 := (h 8).2
  have e43 : f 11 + f 13 + f 18 = 0 := (h 11).2
  have e44 : f 12 + f 17 + f 19 = 0 := (h 12).2
  have e48 : f 16 + f 28 + f 20 = 0 := (h 16).2
  constructor
  · linear_combination (norm := module)
      (-3 : ℤ) • (e0) + (-3 : ℤ) • (e1) + (-3 : ℤ) • (e2) + (-3 : ℤ) • (e3) +
                                                  (-3 : ℤ) • (e4) +
                                                (-3 : ℤ) • (e5) +
                                              (-3 : ℤ) • (e7) +
                                            (-3 : ℤ) • (e8) +
                                          (-3 : ℤ) • (e9) +
                                        (-3 : ℤ) • (e11) +
                                      (-3 : ℤ) • (e12) +
                                    (-3 : ℤ) • (e13) +
                                  (-3 : ℤ) • (e16) +
                                (-3 : ℤ) • (e17) +
                              (-3 : ℤ) • (e21) +
                            (3 : ℤ) • (e32) +
                          (3 : ℤ) • (e33) +
                        (3 : ℤ) • (e34) +
                      (3 : ℤ) • (e35) +
                    (3 : ℤ) • (e36) +
                  e37 +
                (3 : ℤ) • (e39) +
              (3 : ℤ) • (e40) +
            (3 : ℤ) • (e43) +
          (3 : ℤ) • (e44) +
        (3 : ℤ) • (e48)
  · funext i; fin_cases i
    · change f 0 = -(f 31); linear_combination (norm := module) e0
    · change f 1 = 0; linear_combination (norm := module) e0 + e1 + -(e32)
    · change f 2 = f 29; linear_combination (norm := module) e0 + e1 + e2 + -(e32) + -(e33)
    · change f 3 = f 28;
      linear_combination (norm := module)
        e0 + e1 + e2 + e3 + e11 + e12 + e13 + e16 + e17 + -(e32) + -(e33) + -(e34) + -(e43) +
            -(e44) +
          -(e48)
    · change f 4 = -(f 27) + f 28 + f 26;
      linear_combination (norm := module)
        e0 + e1 + e2 + e3 + e4 + e8 + e9 + e11 + e12 + e13 + e16 + e17 + -(e32) + -(e33) +
                    -(e34) +
                  -(e35) +
                -(e40) +
              -(e43) +
            -(e44) +
          -(e48)
    · change f 5 = f 26;
      linear_combination (norm := module)
        e0 + e1 + e2 + e3 + e4 + e5 + e7 + e8 + e9 + e11 + e12 + e13 + e16 + e17 + e21 +
                            -(e32) +
                          -(e33) +
                        -(e34) +
                      -(e35) +
                    -(e36) +
                  -(e39) +
                -(e40) +
              -(e43) +
            -(e44) +
          -(e48)
    · change f 6 = -(f 26);
      linear_combination (norm := module)
        -(e0) + -(e1) + -(e2) + -(e3) + -(e4) + -(e7) + -(e8) + -(e9) + -(e11) + -(e12) +
                                    -(e13) +
                                  -(e16) +
                                -(e17) +
                              -(e21) +
                            e32 +
                          e33 +
                        e34 +
                      e35 +
                    e36 +
                  e39 +
                e40 +
              e43 +
            e44 +
          e48
    · change f 7 = -(f 27) + f 28; linear_combination (norm := module) -(e21) + e39
    · change f 8 = -(f 27); linear_combination (norm := module) e8
    · change f 9 = -(f 27) + f 26; linear_combination (norm := module) e8 + e9 + -(e40)
    · change f 10 = -(f 28);
      linear_combination (norm := module)
        -(e0) + -(e1) + -(e2) + -(e11) + -(e12) + -(e13) + -(e16) + -(e17) + e32 + e33 + e34 +
              e43 +
            e44 +
          e48
    · change f 11 = -(f 28) + f 29;
      linear_combination (norm := module) -(e12) + -(e13) + -(e16) + -(e17) + e43 + e44 + e48
    · change f 12 = -(f 19) + -(f 28) + f 29;
      linear_combination (norm := module) -(e16) + -(e17) + e44 + e48
    · change f 13 = -(f 19); linear_combination (norm := module) e13
    · change f 14 = f 28 + -(f 29);
      linear_combination (norm := module)
        e11 + e12 + e13 + e16 + e17 + -(e43) + -(e44) + -(e48)
    · change f 15 = -(f 29); linear_combination (norm := module) -(e0) + -(e1) + e32 + e33
    · change f 16 = -(f 29); linear_combination (norm := module) e16
    · change f 17 = f 28 + -(f 29); linear_combination (norm := module) e16 + e17 + -(e48)
    · change f 18 = f 19 + f 28 + -(f 29);
      linear_combination (norm := module) e12 + e16 + e17 + -(e44) + -(e48)
    · rfl
    · change f 20 = -(f 28) + f 29; linear_combination (norm := module) -(e16) + e48
    · change f 21 = -(f 28); linear_combination (norm := module) e21
    · change f 22 = f 27 + -(f 28); linear_combination (norm := module) e7 + e21 + -(e39)
    · change f 23 = f 27 + -(f 28) + -(f 26);
      linear_combination (norm := module)
        -(e0) + -(e1) + -(e2) + -(e3) + -(e8) + -(e9) + -(e11) + -(e12) + -(e13) + -(e16) +
                          -(e17) +
                        e32 +
                      e33 +
                    e34 +
                  e35 +
                e40 +
              e43 +
            e44 +
          e48
    · change f 24 = f 27 + -(f 26); linear_combination (norm := module) -(e8) + e40
    · change f 25 = -(f 26); linear_combination (norm := module) e25
    · rfl
    · rfl
    · rfl
    · rfl
    · change f 30 = 0; linear_combination (norm := module) -(e0) + e32
    · rfl

private theorem realize31 {G : Type} [_inst : AddCommGroup G] (v : Fin 5 → G) (t : G)
    (h : (3 : ℤ) • t = 0) :
    valid31 (expand31 v t) ∧ (∀ j, expand31 v t (free31 j) = v j) ∧ expand31 v t 26 = t := by
  refine ⟨?_, ?_, rfl⟩
  · intro i; fin_cases i
    · change (-(v 4)) + (v 4) = 0 ∧ (-(v 4)) + (v 4) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (v 3) + (-(v 3)) = 0; constructor
      · module
      · module
    · change (v 3) + (-(v 3)) = 0 ∧ (v 3) + (v 2 + -(v 3)) + (-(v 2)) = 0; constructor
      · module
      · module
    · change (v 2) + (-(v 2)) = 0 ∧ (v 2) + (-(v 1) + t) + (v 1 + -(v 2) + -(t)) = 0;
      constructor
      · module
      · module
    · change
        (-(v 1) + v 2 + t) + (v 1 + -(v 2) + -(t)) = 0 ∧
          (-(v 1) + v 2 + t) + (v 1 + -(v 2)) + (-(t)) = 0;
      constructor
      · module
      · module
    · change (t) + (-(t)) = 0 ∧ (t) + (t) + (t) = 0; constructor
      · module
      · linear_combination (norm := module) h
    · change (-(t)) + (t) = 0 ∧ (-(t)) + (-(v 1) + v 2 + t) + (v 1 + -(v 2)) = 0; constructor
      · module
      · module
    · change (-(v 1) + v 2) + (v 1 + -(v 2)) = 0 ∧ (-(v 1) + v 2) + (-(v 2)) + (v 1) = 0;
      constructor
      · module
      · module
    · change (-(v 1)) + (v 1) = 0 ∧ (-(v 1)) + (t) + (v 1 + -(t)) = 0; constructor
      · module
      · module
    · change
        (-(v 1) + t) + (v 1 + -(t)) = 0 ∧ (-(v 1) + t) + (v 1 + -(v 2) + -(t)) + (v 2) = 0;
      constructor
      · module
      · module
    · change (-(v 2)) + (v 2) = 0 ∧ (-(v 2)) + (v 3) + (v 2 + -(v 3)) = 0; constructor
      · module
      · module
    · change
        (-(v 2) + v 3) + (v 2 + -(v 3)) = 0 ∧
          (-(v 2) + v 3) + (-(v 0)) + (v 0 + v 2 + -(v 3)) = 0;
      constructor
      · module
      · module
    · change
        (-(v 0) + -(v 2) + v 3) + (v 0 + v 2 + -(v 3)) = 0 ∧
          (-(v 0) + -(v 2) + v 3) + (v 2 + -(v 3)) + (v 0) = 0;
      constructor
      · module
      · module
    · change (-(v 0)) + (v 0) = 0 ∧ (-(v 0)) + (v 0 + v 2 + -(v 3)) + (-(v 2) + v 3) = 0;
      constructor
      · module
      · module
    · change (v 2 + -(v 3)) + (-(v 2) + v 3) = 0 ∧ (v 2 + -(v 3)) + (-(v 2)) + (v 3) = 0;
      constructor
      · module
      · module
    · change (-(v 3)) + (v 3) = 0 ∧ (-(v 3)) + (0) + (v 3) = 0; constructor
      · module
      · module
    · change (-(v 3)) + (v 3) = 0 ∧ (-(v 3)) + (v 2) + (-(v 2) + v 3) = 0; constructor
      · module
      · module
    · change
        (v 2 + -(v 3)) + (-(v 2) + v 3) = 0 ∧
          (v 2 + -(v 3)) + (v 0) + (-(v 0) + -(v 2) + v 3) = 0;
      constructor
      · module
      · module
    · change
        (v 0 + v 2 + -(v 3)) + (-(v 0) + -(v 2) + v 3) = 0 ∧
          (v 0 + v 2 + -(v 3)) + (-(v 2) + v 3) + (-(v 0)) = 0;
      constructor
      · module
      · module
    · change (v 0) + (-(v 0)) = 0 ∧ (v 0) + (-(v 0) + -(v 2) + v 3) + (v 2 + -(v 3)) = 0;
      constructor
      · module
      · module
    · change (-(v 2) + v 3) + (v 2 + -(v 3)) = 0 ∧ (-(v 2) + v 3) + (-(v 3)) + (v 2) = 0;
      constructor
      · module
      · module
    · change (-(v 2)) + (v 2) = 0 ∧ (-(v 2)) + (v 1) + (-(v 1) + v 2) = 0; constructor
      · module
      · module
    · change
        (v 1 + -(v 2)) + (-(v 1) + v 2) = 0 ∧
          (v 1 + -(v 2)) + (-(t)) + (-(v 1) + v 2 + t) = 0;
      constructor
      · module
      · module
    · change
        (v 1 + -(v 2) + -(t)) + (-(v 1) + v 2 + t) = 0 ∧
          (v 1 + -(v 2) + -(t)) + (v 2) + (-(v 1) + t) = 0;
      constructor
      · module
      · module
    · change (v 1 + -(t)) + (-(v 1) + t) = 0 ∧ (v 1 + -(t)) + (-(v 1)) + (t) = 0; constructor
      · module
      · module
    · change (-(t)) + (t) = 0 ∧ (-(t)) + (-(t)) + (-(t)) = 0; constructor
      · module
      · linear_combination (norm := module) -(h)
    · change (t) + (-(t)) = 0 ∧ (t) + (v 1 + -(t)) + (-(v 1)) = 0; constructor
      · module
      · module
    · change (v 1) + (-(v 1)) = 0 ∧ (v 1) + (-(v 1) + v 2) + (-(v 2)) = 0; constructor
      · module
      · module
    · change (v 2) + (-(v 2)) = 0 ∧ (v 2) + (-(v 2) + v 3) + (-(v 3)) = 0; constructor
      · module
      · module
    · change (v 3) + (-(v 3)) = 0 ∧ (v 3) + (-(v 3)) + (0) = 0; constructor
      · module
      · module
    · change (0) + (0) = 0 ∧ (0) + (-(v 4)) + (v 4) = 0; constructor
      · module
      · module
    · change (v 4) + (-(v 4)) = 0 ∧ (v 4) + (0) + (-(v 4)) = 0; constructor
      · module
      · module
  · intro j; fin_cases j <;> rfl

private theorem bvalues31 :
    ∀ i : Fin 5,
      ∀ j : Fin 2,
        boundary31 (free31 i) j = (![![0, 0], ![0, 0], ![0, 0], ![0, 0], ![-1, 1]] i j : ℤ) :=
  by decide +kernel

private theorem kernel31 : ∀ v : Fin 5 → ℚ, (∀ j, bd31 v j = 0) ↔ v 4 = 0 := by
  intro v;
  have calcB (j : Fin 2) : bd31 v j = ![-(v 4), v 4] j := by
    unfold bd31; simp_rw [bvalues31]
    fin_cases j <;> norm_num [Fin.sum_univ_succ]
  simp_rw [calcB]; constructor
  · intro h; exact h 1
  · intro h j; fin_cases j <;> simp [h]

/-- **Elliptic stabilizer torsion at levels twenty-five and thirty-one**

For $N=25,31$ take primitive projective pairs, with $S(c:d)=(d:-c)$,
$R(c:d)=(c+d:-c)$ and $T(c:d)=(c:c+d)$. Impose $e_x+e_{Sx}=0$ and
$e_x+e_{Rx}+e_{R^2x}=0$ over $\mathbb Z$. The two groups are $\mathbb Z^5\oplus\mathbb Z/2$
and $\mathbb Z^5\oplus\mathbb Z/3$. This concerns the integral symbol relations,
not torsion in the homology of the compact surfaces. In each case a homomorphism
to any abelian group is uniquely specified by five arbitrary elements and a sixth
annihilated by two or three, respectively. There are 30 and 32 symbols. At 25 two
are fixed by $S$ and none by $R$; at 31 none are fixed by $S$ and two by $R$.
For the boundary $e_x\mapsto [x]-[Sx]$ in the free group on translation cycles,
the cusp widths are $1,1,1,1,1,25$ and $1,31$. The boundary on the free coordinates
has ranks five and one, so its rational kernels have dimensions zero and four.

Source: J. E. Cremona, [Algorithms for Modular Elliptic Curves](https://johncremona.github.io/book/fulltext/chapter2.pdf#page=9),
second edition, §2.2, (2.2.5)–(2.2.7), pp. 15–17, and Lemma 2.15.2, p. 49.
The integral comparison is derived here. -/
public theorem elliptic_stabilizer_torsion_at_levels_twenty_five_and_thirty_one :
    let vec25 : Fin 30 → ℤ × ℤ :=
      ![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1),
        (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1),
        (19, 1), (20, 1), (21, 1), (22, 1), (23, 1), (24, 1), (1, 0), (1, 5), (1, 10),
        (1, 15), (1, 20)]
    let idx25 (c d : ℤ) : Fin 30 :=
      Fin.ofNat 30
        (((List.finRange 30).find?
                (fun k ↦ (c * (vec25 k).2 - d * (vec25 k).1) % 25 == 0)).getD
            0).val
    let sig25 (i : Fin 30) : Fin 30 :=
      let (c, d) := vec25 i;
      idx25 d (-c)
    let rot25 (i : Fin 30) : Fin 30 :=
      let (c, d) := vec25 i;
      idx25 (c + d) (-c)
    let trans25 (i : Fin 30) : Fin 30 :=
      let (c, d) := vec25 i;
      idx25 c (c + d)
    let orbs25 : List (List (Fin 30)) :=
      [[0],
        [1, 13, 17, 19, 26, 21, 18, 22, 14, 27, 16, 23, 2, 9, 28, 11, 3, 7, 4, 29, 6, 8, 12,
          24, 25],
        [5], [10], [15], [20]]
    let lab25 (i : Fin 30) : ℕ := (orbs25).findIdx (fun l ↦ l.contains i)
    let boundary25 (i : Fin 30) (j : Fin 6) : ℤ :=
      (if lab25 i = j.val then 1 else 0) - (if lab25 (sig25 i) = j.val then 1 else 0)
    let free25 : Fin 5 → Fin 30 := ![25, 26, 27, 28, 29]
    let bd25 (v : Fin 5 → ℚ) (j : Fin 6) : ℚ :=
      ∑ k : Fin 5, v k * (boundary25 (free25 k) j : ℤ)
    let valid25 {G : Type} [_inst : AddCommGroup G] (f : Fin 30 → G) : Prop :=
      ∀ i : Fin 30, f i + f (sig25 i) = 0 ∧ f i + f (rot25 i) + f (rot25 (rot25 i)) = 0
    let expand25 {G : Type} [_inst : AddCommGroup G] (v : Fin 5 → G) (t : G) : Fin 30 → G :=
      ![-(v 0), 0, t, t, 0, -(v 4), 0, -(t), -(t), 0, -(v 3), 0, -(t), -(t), 0, -(v 2), 0,
        -(t), t, 0, -(v 1), 0, t, t, 0, v 0, v 1, v 2, v 3, v 4]
    let vec31 : Fin 32 → ℤ × ℤ :=
      ![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1),
        (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1),
        (19, 1), (20, 1), (21, 1), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (27, 1),
        (28, 1), (29, 1), (30, 1), (1, 0)]
    let idx31 (c d : ℤ) : Fin 32 :=
      Fin.ofNat 32
        (((List.finRange 32).find?
                (fun k ↦ (c * (vec31 k).2 - d * (vec31 k).1) % 31 == 0)).getD
            0).val
    let sig31 (i : Fin 32) : Fin 32 :=
      let (c, d) := vec31 i;
      idx31 d (-c)
    let rot31 (i : Fin 32) : Fin 32 :=
      let (c, d) := vec31 i;
      idx31 (c + d) (-c)
    let trans31 (i : Fin 32) : Fin 32 :=
      let (c, d) := vec31 i;
      idx31 c (c + d)
    let orbs31 : List (List (Fin 32)) :=
      [[0],
        [1, 16, 21, 8, 25, 26, 9, 4, 7, 28, 17, 13, 12, 20, 29, 2, 11, 19, 18, 14, 3, 24, 27,
          22, 5, 6, 23, 10, 15, 30, 31]]
    let lab31 (i : Fin 32) : ℕ := (orbs31).findIdx (fun l ↦ l.contains i)
    let boundary31 (i : Fin 32) (j : Fin 2) : ℤ :=
      (if lab31 i = j.val then 1 else 0) - (if lab31 (sig31 i) = j.val then 1 else 0)
    let free31 : Fin 5 → Fin 32 := ![19, 27, 28, 29, 31]
    let bd31 (v : Fin 5 → ℚ) (j : Fin 2) : ℚ :=
      ∑ k : Fin 5, v k * (boundary31 (free31 k) j : ℤ)
    let valid31 {G : Type} [_inst : AddCommGroup G] (f : Fin 32 → G) : Prop :=
      ∀ i : Fin 32, f i + f (sig31 i) = 0 ∧ f i + f (rot31 i) + f (rot31 (rot31 i)) = 0
    let expand31 {G : Type} [_inst : AddCommGroup G] (v : Fin 5 → G) (t : G) : Fin 32 → G :=
      ![-(v 4), 0, v 3, v 2, -(v 1) + v 2 + t, t, -(t), -(v 1) + v 2, -(v 1), -(v 1) + t,
        -(v 2), -(v 2) + v 3, -(v 0) + -(v 2) + v 3, -(v 0), v 2 + -(v 3), -(v 3), -(v 3),
        v 2 + -(v 3), v 0 + v 2 + -(v 3), v 0, -(v 2) + v 3, -(v 2), v 1 + -(v 2),
        v 1 + -(v 2) + -(t), v 1 + -(t), -(t), t, v 1, v 2, v 3, 0, v 4]
    (((∀ c d : Fin 25,
            (c.val.gcd d.val).Coprime 25 →
              (List.finRange 30).countP
                  (fun i ↦
                    ((c.val : ℤ) * (vec25 i).2 - (d.val : ℤ) * (vec25 i).1) % 25 == 0) =
                1) ∧
          (List.finRange 30).countP (fun i ↦ sig25 i == i) = 2 ∧
            (List.finRange 30).countP (fun i ↦ rot25 i == i) = 0 ∧
              (orbs25.flatten.Nodup ∧
                  orbs25.flatten.toFinset = univ ∧
                    orbs25.map List.length = [1, 25, 1, 1, 1, 1] ∧
                      ∀ l ∈ orbs25, l.map trans25 = l.rotate 1) ∧
                (∀ i j,
                    boundary25 i j + boundary25 (sig25 i) j = 0 ∧
                      boundary25 i j + boundary25 (rot25 i) j +
                          boundary25 (rot25 (rot25 i)) j =
                        0) ∧
                  ∀ j, boundary25 23 j = 0) ∧
        (∀ (G : Type) [_inst : AddCommGroup G] (f : Fin 30 → G),
            valid25 f → (2 : ℤ) • f 23 = 0 ∧ f = expand25 (f ∘ free25) (f 23)) ∧
          (∀ (G : Type) [_inst : AddCommGroup G] (v : Fin 5 → G) (t : G),
              (2 : ℤ) • t = 0 →
                valid25 (expand25 v t) ∧
                  (∀ j, expand25 v t (free25 j) = v j) ∧ expand25 v t 23 = t) ∧
            (∀ v : Fin 5 → ℚ, (∀ j, bd25 v j = 0) ↔ (∀ k, v k = 0))) ∧
      (((∀ c d : Fin 31,
            (c.val.gcd d.val).Coprime 31 →
              (List.finRange 32).countP
                  (fun i ↦
                    ((c.val : ℤ) * (vec31 i).2 - (d.val : ℤ) * (vec31 i).1) % 31 == 0) =
                1) ∧
          (List.finRange 32).countP (fun i ↦ sig31 i == i) = 0 ∧
            (List.finRange 32).countP (fun i ↦ rot31 i == i) = 2 ∧
              (orbs31.flatten.Nodup ∧
                  orbs31.flatten.toFinset = univ ∧
                    orbs31.map List.length = [1, 31] ∧
                      ∀ l ∈ orbs31, l.map trans31 = l.rotate 1) ∧
                (∀ i j,
                    boundary31 i j + boundary31 (sig31 i) j = 0 ∧
                      boundary31 i j + boundary31 (rot31 i) j +
                          boundary31 (rot31 (rot31 i)) j =
                        0) ∧
                  ∀ j, boundary31 26 j = 0) ∧
        (∀ (G : Type) [_inst : AddCommGroup G] (f : Fin 32 → G),
            valid31 f → (3 : ℤ) • f 26 = 0 ∧ f = expand31 (f ∘ free31) (f 26)) ∧
          (∀ (G : Type) [_inst : AddCommGroup G] (v : Fin 5 → G) (t : G),
              (3 : ℤ) • t = 0 →
                valid31 (expand31 v t) ∧
                  (∀ j, expand31 v t (free31 j) = v j) ∧ expand31 v t 26 = t) ∧
            (∀ v : Fin 5 → ℚ, (∀ j, bd31 v j = 0) ↔ v 4 = 0)) := by
  intro vec25 idx25 sig25 rot25 trans25 orbs25 lab25 boundary25 free25 bd25 valid25 expand25
    vec31 idx31 sig31 rot31 trans31 orbs31 lab31 boundary31 free31 bd31 valid31 expand31
  exact
    ⟨⟨geo25, fun _ _ _ ↦ recover25 _, fun _ _ _ _ ↦ realize25 _ _, kernel25⟩,
      ⟨geo31, fun _ _ _ ↦ recover31 _, fun _ _ _ _ ↦ realize31 _ _, kernel31⟩⟩

end MetaMathlibExt
