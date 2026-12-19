/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

namespace MetaMathlibExt

local instance binaryClassPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

namespace BinaryLinearThree

private abbrev Mat := Matrix (Fin 3) (Fin 3) (ZMod 2)
private abbrev G := Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)

private def unpack (s : Fin 512) : Mat := fun i j =>
  ((s.val / 2 ^ (3 * j.val + i.val) % 2 : ℕ) : ZMod 2)

private def pack (A : Mat) : Fin 512 :=
  Fin.ofNat 512 (∑ j : Fin 3, ∑ i : Fin 3, (A i j).val * 2 ^ (3 * j.val + i.val))

private lemma unpack_pack : ∀ A : Mat, unpack (pack A) = A := by decide +kernel

private def codes (i : Fin 168) : Fin 512 :=
  (#[273, 337, 401, 465, 281, 345, 409, 473, 161, 225, 417, 481, 169, 233, 425, 489, 177,
    241, 305, 369, 185, 249, 313, 377, 266, 330, 394, 458, 282, 346, 410, 474, 98, 226, 354,
    482, 106, 234, 298, 426, 114, 242, 370, 498, 122, 250, 314, 442, 267, 331, 395, 459,
    275, 339, 403, 467, 99, 163, 355, 419, 107, 171, 299, 491, 115, 179, 307, 499, 123, 187,
    379, 443, 140, 204, 396, 460, 84, 212, 340, 468, 92, 156, 348, 412, 172, 236, 428, 492,
    116, 244, 372, 500, 124, 188, 380, 444, 141, 205, 397, 461, 85, 213, 277, 405, 93, 157,
    285, 477, 165, 229, 421, 485, 117, 181, 309, 501, 125, 253, 317, 445, 142, 206, 270,
    334, 86, 214, 342, 470, 94, 158, 286, 478, 102, 230, 358, 486, 110, 174, 302, 494, 190,
    254, 318, 382, 143, 207, 271, 335, 87, 215, 279, 407, 95, 159, 351, 415, 103, 167, 359,
    423, 111, 239, 303, 431, 183, 247, 311, 375] : Array (Fin 512))[i.val]!

private def index (i : Fin 512) : Fin 168 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 100,
    124, 148, 0, 0, 0, 0, 80, 104, 128, 152, 0, 0, 32, 56, 0, 0, 132, 156, 0, 0, 36, 60,
    0, 0, 136, 160, 0, 0, 40, 64, 88, 112, 0, 0, 0, 0, 44, 68, 92, 116, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 72, 96, 120, 144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 81, 105,
    129, 153, 0, 8, 0, 57, 0, 108, 0, 157, 0, 12, 0, 61, 84, 0, 137, 0, 0, 16, 0, 65, 0,
    113, 0, 164, 0, 20, 0, 69, 93, 0, 140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 73, 97,
    121, 145, 0, 0, 0, 0, 77, 101, 125, 149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 33, 0, 0, 109,
    133, 0, 0, 13, 37, 0, 85, 0, 0, 161, 0, 17, 41, 0, 89, 0, 0, 165, 0, 21, 45, 0, 0, 117,
    141, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 48, 0, 0, 122, 146, 0, 0, 0, 52, 0, 102, 0,
    150, 0, 4, 28, 0, 0, 106, 130, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 62, 0, 0, 138, 162,
    0, 18, 0, 66, 0, 114, 0, 166, 0, 22, 46, 0, 0, 118, 142, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 25, 49, 0, 0, 123, 147, 0, 1, 0, 53, 78, 0, 126, 0, 0, 5, 29, 0, 82, 0, 0, 154, 0,
    0, 34, 58, 0, 0, 134, 158, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 42, 0, 90, 0, 0, 167, 0, 23,
    0, 70, 94, 0, 143, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 50, 74, 98, 0, 0, 0, 2, 0, 54,
    0, 103, 0, 151, 0, 6, 30, 0, 83, 0, 0, 155, 0, 10, 0, 59, 0, 110, 0, 159, 0, 14, 39,
    0, 86, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 71, 95, 119, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 27, 51, 75, 99, 0, 0, 0, 3, 0, 55, 79, 0, 127, 0, 0, 7, 31, 0, 0, 107,
    131, 0, 0, 11, 35, 0, 0, 111, 135, 0, 0, 15, 0, 63, 87, 0, 139, 0, 0, 0, 43, 67, 91,
    115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 168))[i.val]!

private def classNo (i : Fin 168) : Fin 6 :=
  (#[0, 1, 1, 1, 1, 1, 3, 3, 1, 3, 2, 2, 3, 1, 2, 2, 2, 2, 1, 3, 2, 2, 1, 3, 1, 3, 3, 1, 2,
    2, 2, 2, 2, 4, 5, 3, 4, 2, 3, 5, 5, 3, 4, 2, 3, 5, 2, 4, 2, 2, 2, 2, 1, 3, 1, 3, 5, 3,
    4, 2, 3, 5, 2, 4, 4, 2, 3, 5, 2, 4, 5, 3, 2, 4, 5, 3, 1, 3, 2, 2, 3, 5, 2, 4, 4, 2, 3,
    5, 3, 5, 2, 4, 1, 3, 2, 2, 5, 3, 4, 2, 2, 2, 1, 3, 2, 4, 3, 5, 3, 5, 2, 4, 2, 2, 1, 3,
    2, 4, 3, 5, 4, 2, 3, 5, 3, 1, 2, 2, 5, 3, 2, 4, 4, 2, 3, 5, 2, 2, 1, 3, 5, 3, 2, 4, 3,
    5, 2, 4, 2, 2, 1, 3, 4, 2, 3, 5, 3, 1, 2, 2, 5, 3, 2, 4, 2, 4, 3, 5] : Array (Fin 6))[i.val]!

private def witness (i : Fin 168) : Fin 168 :=
  (#[0, 0, 24, 48, 8, 16, 0, 2, 120, 16, 0, 5, 18, 144, 1, 4, 2, 7, 72, 8, 6, 3, 96, 10, 56,
    48, 49, 60, 72, 120, 144, 96, 155, 0, 0, 104, 1, 131, 80, 1, 2, 152, 2, 106, 128, 3,
    82, 3, 73, 145, 97, 121, 32, 24, 36, 25, 7, 124, 7, 102, 148, 6, 78, 6, 5, 151, 76, 5,
    127, 4, 4, 100, 154, 9, 10, 129, 100, 36, 24, 30, 96, 8, 122, 10, 8, 126, 149, 11, 97,
    9, 146, 11, 104, 60, 48, 55, 15, 153, 13, 130, 25, 31, 76, 32, 147, 15, 72, 12, 125,
    14, 150, 12, 49, 54, 80, 56, 123, 14, 73, 13, 17, 107, 81, 18, 38, 148, 26, 28, 16, 144,
    74, 18, 19, 98, 145, 17, 53, 50, 152, 58, 19, 101, 79, 16, 105, 23, 83, 21, 29, 27, 124,
    34, 23, 99, 120, 20, 62, 128, 51, 52, 21, 121, 75, 22,
    103, 20, 77, 22] : Array (Fin 168))[i.val]!

private def repIndex (i : Fin 6) : Fin 168 :=
  (#[0, 1, 10, 6, 33, 34] : Array (Fin 168))[i.val]!

private def mat (j : Fin 168) : Mat := unpack (codes j)

private def det3 (A : Mat) : ZMod 2 :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
    A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

private lemma det_eq (A : Mat) : A.det = det3 A := by rw [Matrix.det_fin_three]; unfold det3; ring

private lemma invertible_code : ∀ j, det3 (mat j) ≠ 0 := by decide +kernel

private def elt (j : Fin 168) : G :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (mat j) (by rw [det_eq]; exact invertible_code j)

private lemma enumerates : ∀ j, det3 (unpack j) ≠ 0 → codes (index j) = j := by decide +kernel

private def enum : Fin 168 ≃ G where
  toFun := elt
  invFun g := index (pack g.val)
  left_inv := by change ∀ j, index (pack (mat j)) = j; decide +kernel
  right_inv g := by
    apply Units.ext
    change unpack (codes (index (pack g.val))) = g.val
    rw [enumerates, unpack_pack]
    rw [unpack_pack, ← det_eq]
    exact g.det_ne_zero

private def rep (i : Fin 6) : G := elt (repIndex i)

private def ord : Fin 6 → ℕ := ![1, 2, 3, 4, 7, 7]

private def size : Fin 6 → ℕ := ![1, 21, 56, 42, 24, 24]

private lemma conj_by {x y : G} (b : G)
    (h : (b.val * x.val : Mat) = y.val * b.val) : IsConj x y := by
  apply isConj_iff.mpr
  exact ⟨b, mul_inv_eq_iff_eq_mul.mpr (Units.ext h)⟩

private lemma class_mem (j : Fin 168) : IsConj (rep (classNo j)) (elt j) := by
  apply conj_by (elt (witness j))
  exact (by decide +kernel : ∀ k, mat (witness k) * mat (repIndex (classNo k)) =
    mat k * mat (witness k)) j

private lemma rep_order (i : Fin 6) : orderOf (rep i) = ord i := by
  apply (orderOf_eq_iff ((by decide : ∀ j, 0 < ord j) i)).mpr
  constructor
  · apply Units.ext
    exact (by decide +kernel : ∀ j, mat (repIndex j) ^ ord j = 1) i
  · intro k hk hpos he
    have bound : k < 8 := hk.trans_le ((by decide : ∀ j, ord j ≤ 8) i)
    have h := (by decide +kernel : ∀ j (l : Fin 8), 0 < l.val → l.val < ord j →
      mat (repIndex j) ^ l.val ≠ 1) i ⟨k,bound⟩ hpos hk
    exact h (congrArg Units.val he)

private lemma rep_distinct {i j : Fin 6} (h : IsConj (rep i) (rep j)) : i = j := by
  obtain ⟨b,hb⟩ := isConj_iff.mp h
  have he := mul_inv_eq_iff_eq_mul.mp hb
  have ho : ord i = ord j := by
    rw [← rep_order, ← rep_order]
    exact SemiconjBy.orderOf_eq b he
  have ht : (mat (repIndex i)).trace = (mat (repIndex j)).trace := by
    change (rep i).val.trace = (rep j).val.trace
    rw [← hb]
    change (rep i).val.trace = (b.val * (rep i).val * b.inv).trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, b.inv_val, one_mul]
  exact (by decide +kernel : ∀ u v, ord u = ord v → (mat (repIndex u)).trace =
    (mat (repIndex v)).trace → u = v) i j ho ht

private lemma cardinal (i : Fin 6) : Nat.card {g : G // IsConj (rep i) g} = size i := by
  have ok (k : Fin 168) : IsConj (rep i) (enum k) ↔ classNo k = i := by
    constructor
    · intro h
      exact rep_distinct ((class_mem k).trans h.symm)
    · rintro rfl
      exact class_mem k
  let e : {k : Fin 168 // classNo k = i} ≃ {g : G // IsConj (rep i) g} :=
    enum.subtypeEquiv (fun k => (ok k).symm)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ i, Fintype.card {k : Fin 168 // classNo k = i} = size i) i

private def action (a : ℕ) : Equiv.Perm (Fin 6) :=
  if a % 7 ∈ ([1, 2, 4] : List ℕ) then 1 else Equiv.swap 4 5

private def powerWitness (i : Fin 48) : Fin 168 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0,
    0, 0, 2, 0, 0, 10, 5, 16, 21, 15, 0, 0, 0, 11, 14, 20, 5, 17, 0] : Array (Fin 168))[i.val]!

private def pw (i : Fin 6) (a : Fin 8) := powerWitness ⟨8 * i.val + a.val, by omega⟩

private lemma power_class (a : ℕ) (ha : a.Coprime 168) (i : Fin 6) :
    IsConj (rep (action a i)) (rep i ^ a) := by
  let r : Fin 168 := ⟨a % 168, Nat.mod_lt _ (by decide)⟩
  have hr : r.val.Coprime 168 := by
    change Nat.gcd (a % 168) 168 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact ha
  let l : Fin 8 := ⟨r.val % ord i, lt_of_lt_of_le
    (Nat.mod_lt _ ((by decide : ∀ z, 0 < ord z) i)) ((by decide : ∀ z, ord z ≤ 8) i)⟩
  have hlo : l.val = a % orderOf (rep i) := by
    change a % 168 % ord i = _
    rw [Nat.mod_mod_of_dvd _ ((by decide : ∀ z, ord z ∣ 168) i), rep_order]
  have hact : action a = action r.val := by
    simp [action, r, Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 168)]
  rw [hact, ← pow_mod_orderOf (rep i) a, ← hlo]
  apply conj_by (elt (pw i l))
  have hl := (by decide +kernel : ∀ (t : Fin 168) j (v : Fin 8), t.val.Coprime 168 →
    v.val = t.val % ord j → classNo (index (pack (mat (repIndex j) ^ v.val))) = action t.val j)
    r i l hr rfl
  have hw := (by decide +kernel : ∀ i (v : Fin 8),
    mat (pw i v) * mat (repIndex (classNo (index (pack (mat (repIndex i) ^ v.val))))) =
      mat (repIndex i) ^ v.val * mat (pw i v)) i l
  rwa [hl] at hw


private lemma sign_action {a : ℕ} (ha : a.Coprime 168) :
    (Equiv.Perm.sign (action a) : ℤ) = legendreSym 7 a := by
  let u : Fin 7 := ⟨a % 7, Nat.mod_lt _ (by decide)⟩
  have h7 : ¬ 7 ∣ a := fun h =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 7) h (by decide : 7 ∣ 168) ha
  have hn : u.val ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
  have hs : ∀ j : Fin 7, j.val ≠ 0 →
      (if j.val ∈ ([1,2,4] : List ℕ) then (1 : ℤ) else -1) = legendreSym 7 j.val := by
    intro j
    fin_cases j <;> norm_num
  rw [legendreSym.mod, ← Int.natCast_mod]
  change (Equiv.Perm.sign (action a) : ℤ) = legendreSym 7 u.val
  rw [← hs u hn]
  by_cases hp : a % 7 ∈ ([1,2,4] : List ℕ) <;> simp [action, hp, u]

end BinaryLinearThree

open BinaryLinearThree in
/-- **The signs of power maps on the six conjugacy classes of GL₃(𝔽₂).**
The six classes of invertible binary three-by-three matrices have respective orders 1, 2, 3, 4,
7 and 7, and sizes 1, 21, 56, 42, 24 and 24. Assume a positive exponent is coprime to 168.
Powering fixes the first four classes. It fixes the last pair for residues 1, 2 and 4 modulo seven
and exchanges them otherwise. Its sign is therefore the Legendre symbol of the exponent modulo
seven. The four inverse-stable classes give the signed class discriminant −16128 = −7·48².

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction* (2018),
[Chapter 5 §5, p. 77](http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=77).
The group and its class arithmetic specialize the noncommutative power action described there. -/
public theorem power_signs_on_the_six_classes_of_the_binary_linear_group :
    ∃ R : Fin 6 → Matrix.GeneralLinearGroup (Fin 3) (ZMod 2),
      Function.Bijective (fun i => ConjClasses.mk (R i)) ∧
      (∀ i, orderOf (R i) = (![1,2,3,4,7,7] : Fin 6 → ℕ) i ∧
        Nat.card {g // IsConj (R i) g} = (![1,21,56,42,24,24] : Fin 6 → ℕ) i) ∧
      (∀ a : ℕ, a.Coprime 168 →
        let σ : Equiv.Perm (Fin 6) := if a % 7 ∈ ([1,2,4] : List ℕ) then 1 else Equiv.swap 4 5
        (∀ i, IsConj (R (σ i)) (R i ^ a)) ∧
          (Equiv.Perm.sign σ : ℤ) = @legendreSym 7 ⟨by decide⟩ a) ∧
      (-(Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) : ℚ) ^ 4 /
        (∏ i : Fin 4, (Nat.card {g // IsConj (R i.castSucc.castSucc) g} : ℚ))) = -7 * 48 ^ 2 := by
  refine ⟨rep, ⟨fun i j h => rep_distinct (ConjClasses.mk_eq_mk_iff_isConj.mp h), ?_⟩,
    fun i => ⟨rep_order i, cardinal i⟩, fun a ha => ⟨power_class a ha, sign_action ha⟩, ?_⟩
  · intro C
    obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective C
    obtain ⟨k,rfl⟩ := enum.surjective g
    exact ⟨classNo k, ConjClasses.mk_eq_mk_iff_isConj.mpr (class_mem k)⟩
  · have hg : Nat.card G = 168 := by rw [← Nat.card_congr enum, Nat.card_fin]
    change -(Nat.card G : ℚ) ^ 4 / _ = _
    simp_rw [cardinal]
    rw [hg, Fin.prod_univ_four]
    norm_num [size]

end MetaMathlibExt
