/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Data.Fintype.Prod
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Two septic Frey curves over finite fields
-/
namespace SepticFreyFibers
open Finset Polynomial
private def septic {K : Type*} [CommRing K] (x : K) : K :=
  x ^ 7 - 7 * x ^ 5 + 14 * x ^ 3 - 7 * x

private def cubic {K : Type*} [CommRing K] (x : K) : K :=
  x ^ 3 - x ^ 2 - 2 * x + 1

private lemma squareFac {K : Type*} [CommRing K] (x : K) :
    septic x + 2 = (x + 2) * cubic x ^ 2 := by unfold septic cubic; ring

private lemma dickson {K : Type*} [Field K] (u : K) (h : u ≠ 0) :
    septic (u + u⁻¹) = u ^ 7 + (u⁻¹) ^ 7 := by unfold septic; field_simp; ring

private lemma pairEq {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + a⁻¹ = b + b⁻¹) : a = b ∨ a = b⁻¹ := by
  have z : (a - b) * (a * b - 1) = 0 := by field_simp at h; linear_combination h
  rcases mul_eq_zero.mp z with e | e
  · exact Or.inl (sub_eq_zero.mp e)
  · right; apply mul_right_cancel₀ hb; rw [inv_mul_cancel₀ hb]; exact sub_eq_zero.mp e

private lemma cover {K : Type*} [Field K] [Fintype K] (x : K) :
    let L := AlgebraicClosure K
    ∃ u : L, u ≠ 0 ∧ u + u⁻¹ = algebraMap K L x ∧ u ^ (Fintype.card K ^ 2 - 1) = 1 := by
  intro L; let a := algebraMap K L x; let p : L[X] := X ^ 2 - C a * X + 1
  have deg : p.natDegree = 2 := by unfold p; compute_degree!
  obtain ⟨u, h⟩ :=
    IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne (by rw [deg]; decide))
  change p.eval u = 0 at h
  simp only [p, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] at h
  have hu : u ≠ 0 := by intro e; subst u; norm_num at h
  have e : u + u⁻¹ = a := by field_simp; linear_combination h
  let q := Fintype.card K; let F := FiniteField.frobeniusAlgHom K L
  have H := congrArg F e; rw [map_add, map_inv₀, F.commutes] at H
  change u ^ q + (u ^ q)⁻¹ = a at H
  have k : u ^ q = u ∨ u ^ q = u⁻¹ := pairEq (pow_ne_zero _ hu) hu (H.trans e.symm)
  have sq : u ^ (q ^ 2) = u := by
    rw [pow_two, pow_mul]; rcases k with k | k
    · rw [k, k]
    · rw [k, inv_pow, k, inv_inv]
  refine ⟨u, hu, e, ?_⟩; have qpos : 0 < q := Fintype.card_pos
  have qp : 0 < q ^ 2 := by positivity
  change u ^ (q ^ 2 - 1) = 1; apply mul_right_cancel₀ hu
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel qp, sq]

private lemma perm {K : Type*} [Field K] [Fintype K]
    (h : Nat.Coprime 7 (Fintype.card K ^ 2 - 1)) : Function.Bijective (septic (K := K)) := by
  apply Finite.injective_iff_bijective.mp; intro x y e; let L := AlgebraicClosure K
  let m := Fintype.card K ^ 2 - 1; obtain ⟨u, hu, hx, uz⟩ := cover x
  obtain ⟨v, hv, hy, vz⟩ := cover y
  have transfer (r : K) : algebraMap K L (septic r) = septic (algebraMap K L r) := by
    simp only [septic, map_mul, map_add, map_sub, map_pow, map_ofNat]
  have H := congrArg (algebraMap K L) e
  rw [transfer, transfer, ← hx, ← hy, dickson u hu, dickson v hv, inv_pow, inv_pow] at H
  have unique {a b : L} (hb : b ≠ 0) (a7 : a ^ 7 = b ^ 7) (am : a ^ m = 1)
    (bm : b ^ m = 1) : a = b := by
    have s : orderOf (a / b) ∣ 7 :=
      orderOf_dvd_of_pow_eq_one (by rw [div_pow, a7, div_self (pow_ne_zero _ hb)])
    have t : orderOf (a / b) ∣ m :=
      orderOf_dvd_of_pow_eq_one (by rw [div_pow, am, bm, div_one])
    have r : orderOf (a / b) = 1 :=
      Nat.dvd_one.mp ((Nat.dvd_gcd s t).trans h.gcd_eq_one.dvd)
    exact (div_eq_one_iff_eq hb).mp (orderOf_eq_one_iff.mp r)
  apply (algebraMap K L).injective; rw [← hx, ← hy]
  rcases pairEq (pow_ne_zero _ hu) (pow_ne_zero _ hv) H with s | s
  · rw [unique hv s uz vz]
  · have z : (v⁻¹) ^ m = 1 := by rw [inv_pow, vz, inv_one]
    rw [← inv_pow] at s; rw [unique (inv_ne_zero hv) s uz z, inv_inv, add_comm]

private instance instPrimeSeven : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private lemma cop (q n : ℕ) (h : q % 7 ∈ ({ 2, 3, 4, 5 } : Finset ℕ)) (hn : ¬3 ∣ n)
    (hq : 1 < q) : Nat.Coprime 7 ((q ^ n) ^ 2 - 1) := by
  have hp : 0 < (q ^ n) ^ 2 := by positivity
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr; intro hd
  have E : ((q : ZMod 7) ^ n) ^ 2 = 1 := by
    have z : (((q ^ n) ^ 2 - 1 : ℕ) : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
    rw [Nat.cast_sub hp, Nat.cast_one, Nat.cast_pow, Nat.cast_pow, sub_eq_zero] at z
    exact z
  let a : ZMod 7 := q
  have A : a ≠ 0 := by
    intro z; have r : 7 ∣ q := (ZMod.natCast_eq_zero_iff ..).mp z
    rw [Nat.mod_eq_zero_of_dvd r] at h; norm_num at h
  have z : a ^ (n % 6) = a ^ n := by
    conv_rhs =>
      rw [← Nat.mod_add_div n 6, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one A,
        one_pow, mul_one]
  have H :
    ∀ a : ZMod 7,
      ∀ b : Fin 6,
        a.val ∈ ({ 2, 3, 4, 5 } : Finset ℕ) → b.val % 3 ≠ 0 → (a ^ b.val) ^ 2 ≠ 1 :=
    by decide +kernel
  apply
    H a ⟨n % 6, Nat.mod_lt _ (by decide)⟩ (by simpa [a, ZMod.val_natCast] using h)
      (by change (n % 6) % 3 ≠ 0; rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]; omega)
  change (a ^ (n % 6)) ^ 2 = 1; rw [z]; exact E

private abbrev minus {K : Type*} [Field K] (t : K) :=
  { v : K × K // v.2 ^ 2 = septic v.1 + 2 - 4 * t }

private abbrev plus {K : Type*} [Field K] (t : K) :=
  { v : K × K // v.2 ^ 2 = (v.1 + 2) * (septic v.1 + 2 - 4 * t) }

private abbrev conic {K : Type*} [Field K] (t : K) :=
  { v : K × K // v.2 ^ 2 = (v.1 + 2) * (v.1 + 2 - 4 * t) }

private noncomputable def minusEquiv {K : Type*} [Field K] (t : K)
    (h : Function.Bijective (septic (K := K))) : minus t ≃ K
    where
  toFun v := v.val.2
  invFun
    y :=
    ⟨((Equiv.ofBijective _ h).symm (y ^ 2 - 2 + 4 * t), y), by
      change _ = Equiv.ofBijective _ h _ + 2 - 4 * t; rw [Equiv.apply_symm_apply]; ring⟩
  left_inv
    v := by
    apply Subtype.ext; refine Prod.ext ?_ rfl; apply h.1
    change Equiv.ofBijective _ h _ = septic _; rw [Equiv.apply_symm_apply, v.property]
    ring
  right_inv _ := rfl

private noncomputable def factor {K : Type*} [Field K] [DecidableEq K] (x : K) : K :=
  if x = -2 then 1 else cubic x

private lemma factorFacts {K : Type*} [Field K] [DecidableEq K]
    (h : Function.Injective (septic (K := K))) (x : K) :
    factor x ≠ 0 ∧ (x + 2) * (factor x) ^ 2 = septic x + 2 := by
  have m : septic (-2 : K) = -2 := by unfold septic; ring
  by_cases e : x = -2
  · subst x; rw [factor, ite_eq_left rfl, m]; simp
  · rw [factor, ite_eq_right e]; refine ⟨?_, (squareFac x).symm⟩; intro z; apply e
    apply h; rw [m]; have w := squareFac x; rw [z, zero_pow (by decide), mul_zero] at w
    linear_combination w

private noncomputable def plusEquiv {K : Type*} [Field K] [DecidableEq K] (t : K)
    (h : Function.Bijective (septic (K := K))) : plus t ≃ conic t := by
  let e := Equiv.ofBijective _ h
  let f (v : plus t) : conic t :=
    ⟨(e v.val.1, v.val.2 * factor v.val.1), by
      have v0 := v.property
      change _ = (septic v.val.1 + 2) * (septic v.val.1 + 2 - 4 * t); rw [mul_pow, v0]
      linear_combination (septic v.val.1 + 2 - 4 * t) * (factorFacts h.1 v.val.1).2⟩
  apply Equiv.ofBijective f; constructor
  · intro a b ab; obtain ⟨p, q⟩ := Prod.mk.inj (congrArg Subtype.val ab)
    apply Subtype.ext; apply Prod.ext (e.injective p)
    change a.val.2 * factor a.val.1 = b.val.2 * factor b.val.1 at q
    rw [e.injective p] at q; exact mul_right_cancel₀ (factorFacts h.1 _).1 q
  · intro v; let x := e.symm v.val.1
    have hx : septic x = v.val.1 := e.apply_symm_apply _
    let a : plus t :=
      ⟨(x, v.val.2 / factor x), by
        change _ = (x + 2) * (septic x + 2 - 4 * t)
        rw [div_pow, div_eq_iff (pow_ne_zero _ (factorFacts h.1 x).1), v.property, ← hx, ←
          (factorFacts h.1 x).2]
        ring⟩
    refine ⟨a, Subtype.ext (Prod.ext hx ?_)⟩
    exact div_mul_cancel₀ _ (factorFacts h.1 x).1

private noncomputable def hyp {K : Type*} [Field K] (t : K) (ht : t ≠ 0)
    (h2 : (2 : K) ≠ 0) : conic t ≃ Kˣ := by
  let X (v : conic t) : K := v.val.1 + 2 - 2 * t; let Y (v : conic t) : K := v.val.2
  have z (v : conic t) : (X v + Y v) * (X v - Y v) = 4 * t ^ 2 := by
    unfold X Y
    linear_combination -v.property
  have hn : 4 * t ^ 2 ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) (pow_ne_zero _ ht)
  let f (v : conic t) : Kˣ :=
    Units.mk0 (X v + Y v) (fun e => hn (by rw [← z v, e, zero_mul]))
  let g (a : Kˣ) : conic t :=
    let b : K := 4 * t ^ 2 / (a : K)
    ⟨(((a : K) + b) / 2 - 2 + 2 * t, ((a : K) - b) / 2), by dsimp [b]; field_simp; ring⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro v
    have hb : 4 * t ^ 2 / (f v : K) = X v - Y v := by
      apply (div_eq_iff (Units.ne_zero _)).mpr; rw [← z v, mul_comm]; rfl
    apply Subtype.ext; apply Prod.ext
    · change (((f v : K) + 4 * t ^ 2 / (f v : K)) / 2 - 2 + 2 * t) = _; rw [hb]
      change ((X v + Y v) + (X v - Y v)) / 2 - 2 + 2 * t = _; unfold X; field_simp; ring
    · change (((f v : K) - 4 * t ^ 2 / (f v : K)) / 2) = _; rw [hb]
      change ((X v + Y v) - (X v - Y v)) / 2 = Y v; field_simp; ring
  · intro a; apply Units.ext
    change
      ((a : K) + 4 * t ^ 2 / a) / 2 - 2 + 2 * t + 2 - 2 * t +
          ((a : K) - 4 * t ^ 2 / a) / 2 =
        a
    field_simp; ring

private abbrev K :=
  ZMod 3

private instance inst3 : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

private abbrev I :=
  Fin 2

private def e (i : I) : ℕ :=
  3 * (i.val + 1)

private def m (i : I) : ℕ :=
  3 ^ e i - 1

private instance instM (i : I) : NeZero (m i) :=
  ⟨(by decide +kernel : ∀ i : I, m i ≠ 0) i⟩

private abbrev J (i : I) :=
  Fin (e i)

private abbrev Ex (i : I) :=
  Fin (m i)

private abbrev Pt (i : I) :=
  Option (Ex i)

private def ix {i : I} : Pt i → ℕ
  | none => 0
  | some x => x.val + 1

private def el (i : I) (n : ℕ) : Pt i :=
  if n = 0 then none else some (Fin.ofNat (m i) (n - 1))

private def grid (l : Array (Array ℕ)) (x : ℕ) : ℕ :=
  (l.getD (x / 32) #[]).getD (x % 32) 0

private def dig0x0 : Array ℕ :=
  #[0, 1, 3, 9, 11, 17, 8, 24, 10, 14, 26, 16, 5, 15, 2, 6, 18, 19, 22, 4, 12, 20, 25, 13,
    23, 7, 21]

private def digLens0 : Array (Array ℕ) :=
  #[dig0x0]

private def dig1x0 : Array ℕ :=
  #[0, 1, 3, 9, 27, 81, 243, 637, 638, 632, 641, 587, 668, 182, 546, 365, 184, 552, 383,
    76, 228, 684, 77, 231, 693, 23, 69, 207, 621, 617, 488, 452]

private def dig1x32 : Array ℕ :=
  #[445, 424, 361, 172, 516, 275, 724, 89, 267, 601, 530, 308, 499, 467, 301, 559, 350,
    112, 336, 106, 318, 538, 260, 571, 683, 38, 114, 342, 124, 372, 214, 642]

private def dig1x64 : Array ℕ :=
  #[572, 677, 47, 141, 423, 367, 163, 489, 437, 481, 289, 685, 80, 240, 720, 104, 312,
    493, 449, 409, 397, 37, 111, 333, 97, 291, 700, 17, 51, 153, 459, 313]

private def dig1x96 : Array ℕ :=
  #[487, 458, 436, 478, 280, 658, 242, 726, 95, 285, 655, 206, 618, 500, 461, 310, 505,
    431, 355, 235, 705, 113, 339, 88, 264, 619, 503, 470, 256, 586, 674, 173]

private def dig1x128 : Array ℕ :=
  #[519, 284, 670, 170, 510, 419, 346, 127, 381, 79, 237, 711, 158, 474, 250, 622, 620,
    497, 479, 283, 667, 188, 564, 338, 103, 309, 511, 422, 328, 154, 462, 322]

private def dig1x160 : Array ℕ :=
  #[514, 296, 679, 35, 105, 315, 529, 314, 490, 440, 463, 316, 523, 323, 517, 278, 706,
    116, 348, 115, 345, 133, 399, 52, 156, 468, 259, 568, 701, 11, 33, 99]

private def dig1x192 : Array ℕ :=
  #[297, 556, 395, 4, 12, 36, 108, 324, 151, 453, 457, 433, 469, 253, 577, 728, 92, 276,
    709, 125, 375, 196, 588, 653, 191, 573, 689, 56, 168, 504, 428, 373]

private def dig1x224 : Array ℕ :=
  #[208, 624, 599, 515, 290, 688, 62, 186, 558, 347, 130, 390, 25, 75, 225, 675, 50, 150,
    450, 448, 406, 388, 10, 30, 90, 270, 718, 152, 456, 439, 460, 307]

private def dig1x256 : Array ℕ :=
  #[496, 485, 274, 721, 107, 321, 520, 287, 652, 197, 591, 662, 218, 654, 203, 609, 554,
    380, 67, 201, 603, 563, 326, 148, 444, 430, 352, 226, 678, 32, 96, 288]

private def dig1x288 : Array ℕ :=
  #[691, 71, 213, 639, 590, 650, 209, 627, 608, 542, 371, 202, 606, 545, 353, 229, 687,
    59, 177, 531, 266, 616, 494, 443, 418, 343, 118, 354, 241, 723, 86, 258]

private def dig1x320 : Array ℕ :=
  #[574, 692, 65, 195, 585, 671, 164, 492, 446, 427, 370, 199, 597, 518, 272, 715, 143,
    429, 358, 217, 651, 194, 582, 716, 137, 411, 385, 55, 165, 495, 482, 292]

private def dig1x352 : Array ℕ :=
  #[694, 26, 78, 234, 702, 131, 393, 7, 21, 63, 189, 567, 698, 2, 6, 18, 54, 162, 486,
    455, 454, 451, 442, 415, 334, 91, 273, 727, 98, 294, 682, 44]

private def dig1x384 : Array ℕ :=
  #[132, 396, 43, 129, 387, 16, 48, 144, 432, 475, 244, 631, 647, 578, 722, 101, 303, 547,
    368, 166, 498, 464, 319, 532, 269, 598, 521, 281, 661, 224, 672, 176]

private def dig1x416 : Array ℕ :=
  #[528, 311, 508, 413, 382, 73, 219, 657, 239, 717, 149, 447, 412, 379, 64, 192, 576,
    725, 83, 249, 628, 611, 551, 398, 40, 120, 360, 178, 534, 248, 643, 575]

private def dig1x448 : Array ℕ :=
  #[686, 74, 222, 666, 185, 555, 392, 22, 66, 198, 594, 536, 245, 634, 629, 605, 560, 344,
    121, 363, 187, 561, 329, 157, 471, 268, 595, 539, 254, 580, 710, 119]

private def dig1x480 : Array ℕ :=
  #[357, 223, 669, 167, 501, 473, 265, 613, 512, 416, 337, 100, 300, 565, 341, 85, 255,
    592, 665, 227, 681, 41, 123, 369, 205, 615, 491, 434, 472, 262, 604, 566]

private def dig1x512 : Array ℕ :=
  #[335, 94, 282, 673, 179, 537, 257, 589, 656, 200, 600, 527, 299, 553, 386, 58, 174,
    522, 320, 535, 251, 625, 602, 524, 317, 526, 305, 544, 359, 220, 660, 221]

private def dig1x544 : Array ℕ :=
  #[663, 230, 690, 68, 204, 612, 509, 407, 391, 19, 57, 171, 513, 293, 697, 8, 24, 72,
    216, 648, 212, 636, 635, 623, 614, 506, 425, 364, 181, 543, 356, 238]

private def dig1x576 : Array ℕ :=
  #[714, 140, 420, 331, 136, 408, 403, 28, 84, 252, 583, 719, 146, 438, 466, 298, 550,
    404, 31, 93, 279, 664, 233, 699, 14, 42, 126, 378, 70, 210, 630, 644]

private def dig1x608 : Array ℕ :=
  #[569, 695, 20, 60, 180, 540, 374, 211, 633, 626, 596, 533, 263, 607, 548, 362, 175,
    525, 302, 562, 332, 139, 417, 349, 109, 327, 160, 480, 295, 676, 53, 159]

private def dig1x640 : Array ℕ :=
  #[477, 286, 649, 215, 645, 581, 704, 128, 384, 61, 183, 549, 401, 49, 147, 441, 421,
    325, 145, 435, 484, 271, 712, 161, 483, 277, 703, 134, 402, 34, 102, 306]

private def dig1x672 : Array ℕ :=
  #[502, 476, 247, 640, 593, 659, 236, 708, 122, 366, 169, 507, 410, 400, 46, 138, 414,
    340, 82, 246, 646, 584, 713, 155, 465, 304, 541, 377, 193, 579, 707, 110]

private def dig1x704 : Array ℕ :=
  #[330, 142, 426, 376, 190, 570, 680, 29, 87, 261, 610, 557, 389, 13, 39, 117, 351, 232,
    696, 5, 15, 45, 135, 405, 394]

private def digLens1 : Array (Array ℕ) :=
  #[dig1x0, dig1x32, dig1x64, dig1x96, dig1x128, dig1x160, dig1x192, dig1x224, dig1x256,
    dig1x288, dig1x320, dig1x352, dig1x384, dig1x416, dig1x448, dig1x480, dig1x512,
    dig1x544, dig1x576, dig1x608, dig1x640, dig1x672, dig1x704]

private def digT (i : I) (v : ℕ) : ℕ :=
  grid (![digLens0, digLens1] i) v

private def log0x0 : Array ℕ :=
  #[0, 1, 14, 2, 19, 12, 15, 25, 6, 3, 8, 4, 20, 23, 9, 13, 11, 5, 16, 17, 21, 26, 18, 24,
    7, 22, 10]

private def logLens0 : Array (Array ℕ) :=
  #[log0x0]

private def log1x0 : Array ℕ :=
  #[0, 1, 365, 2, 195, 723, 366, 359, 559, 3, 246, 189, 196, 717, 600, 724, 389, 91, 367,
    553, 610, 360, 455, 25, 560, 236, 353, 4, 583, 711, 247, 594]

private def log1x32 : Array ℕ :=
  #[285, 190, 669, 163, 197, 85, 57, 718, 440, 501, 601, 386, 383, 725, 686, 66, 390, 653,
    240, 92, 183, 638, 368, 347, 219, 554, 527, 305, 611, 649, 230, 361]

private def log1x64 : Array ℕ :=
  #[430, 322, 456, 274, 547, 26, 604, 289, 561, 421, 449, 237, 19, 22, 354, 137, 76, 5,
    690, 434, 584, 495, 318, 712, 119, 39, 248, 377, 208, 595, 513, 104]

private def log1x96 : Array ℕ :=
  #[286, 88, 380, 191, 491, 399, 670, 152, 79, 164, 51, 260, 198, 632, 703, 86, 49, 117,
    58, 179, 177, 719, 314, 479, 441, 466, 680, 502, 60, 211, 602, 135]

private def log1x128 : Array ℕ :=
  #[647, 387, 234, 357, 384, 181, 667, 726, 580, 344, 687, 629, 577, 67, 705, 336, 391,
    658, 588, 654, 279, 426, 241, 200, 251, 93, 157, 695, 184, 471, 140, 639]

private def log1x160 : Array ℕ :=
  #[634, 663, 369, 70, 326, 348, 403, 483, 220, 682, 131, 555, 35, 127, 528, 624, 415,
    306, 443, 516, 612, 572, 13, 650, 16, 452, 231, 468, 149, 362, 708, 216]

private def log1x192 : Array ℕ :=
  #[431, 700, 341, 323, 213, 265, 457, 331, 521, 275, 299, 270, 548, 504, 107, 27, 224,
    294, 605, 615, 564, 290, 62, 643, 562, 339, 268, 422, 541, 543, 450, 481]

private def log1x224 : Array ℕ :=
  #[413, 238, 283, 499, 20, 303, 545, 23, 721, 598, 355, 115, 678, 138, 575, 424, 77, 316,
    102, 6, 394, 460, 691, 674, 445, 435, 142, 532, 585, 205, 476, 496]

private def log1x256 : Array ℕ :=
  #[124, 518, 319, 186, 54, 713, 509, 620, 120, 486, 308, 40, 473, 408, 249, 661, 334,
    378, 258, 37, 209, 665, 175, 596, 100, 411, 514, 147, 129, 105, 641, 263]

private def log1x288 : Array ℕ :=
  #[287, 74, 228, 89, 351, 557, 381, 636, 161, 192, 591, 524, 492, 46, 626, 400, 697, 538,
    671, 255, 43, 153, 111, 417, 80, 95, 167, 165, 171, 536, 52, 406]

private def log1x320 : Array ℕ :=
  #[530, 261, 159, 173, 199, 657, 278, 633, 156, 470, 704, 579, 628, 87, 376, 512, 50,
    490, 151, 118, 689, 494, 59, 313, 465, 180, 134, 233, 178, 631, 48, 720]

private def log1x352 : Array ℕ :=
  #[282, 302, 315, 114, 574, 480, 338, 540, 442, 34, 623, 467, 571, 15, 681, 69, 402, 503,
    330, 298, 61, 223, 614, 212, 707, 699, 603, 429, 273, 136, 420, 18]

private def log1x384 : Array ℕ :=
  #[648, 346, 526, 388, 245, 716, 235, 552, 454, 358, 728, 194, 385, 84, 439, 182, 685,
    652, 668, 582, 593, 727, 244, 551, 581, 83, 684, 345, 428, 419, 688, 375]

private def log1x416 : Array ℕ :=
  #[489, 630, 312, 133, 578, 656, 155, 68, 33, 570, 706, 329, 222, 337, 281, 113, 392,
    203, 507, 659, 98, 72, 589, 253, 169, 655, 374, 311, 280, 32, 328, 427]

private def log1x448 : Array ℕ :=
  #[243, 82, 242, 373, 31, 201, 372, 371, 252, 202, 97, 94, 254, 110, 158, 170, 405, 696,
    590, 45, 185, 204, 123, 472, 508, 485, 141, 393, 673, 640, 99, 146]

private def log1x480 : Array ℕ :=
  #[635, 73, 350, 664, 660, 257, 370, 96, 30, 71, 168, 506, 327, 81, 310, 349, 256, 145,
    404, 44, 109, 484, 672, 122, 221, 112, 569, 683, 418, 550, 132, 154]

private def log1x512 : Array ℕ :=
  #[488, 556, 160, 227, 36, 174, 333, 128, 262, 410, 529, 172, 535, 625, 537, 523, 416,
    166, 42, 307, 407, 619, 444, 531, 459, 517, 53, 475, 613, 698, 297, 573]

private def log1x544 : Array ℕ :=
  #[539, 301, 14, 401, 622, 651, 592, 438, 17, 525, 272, 453, 193, 715, 232, 47, 464, 469,
    627, 277, 150, 493, 511, 363, 187, 608, 709, 55, 64, 217, 320, 447]

private def log1x576 : Array ℕ :=
  #[432, 206, 397, 701, 477, 645, 342, 586, 693, 324, 125, 11, 214, 519, 292, 266, 497,
    676, 458, 474, 618, 332, 409, 226, 522, 41, 534, 276, 510, 463, 300, 621]

private def log1x608 : Array ℕ :=
  #[296, 271, 714, 437, 549, 487, 568, 505, 309, 29, 108, 121, 144, 28, 143, 567, 225,
    533, 617, 295, 436, 462, 606, 395, 9, 616, 461, 566, 565, 7, 8, 291]

private def log1x640 : Array ℕ :=
  #[675, 10, 63, 446, 607, 644, 692, 396, 563, 642, 293, 340, 264, 215, 269, 106, 520,
    423, 101, 677, 542, 412, 267, 544, 597, 498, 451, 148, 12, 482, 130, 325]

private def log1x672 : Array ℕ :=
  #[414, 515, 126, 239, 637, 65, 284, 162, 710, 500, 382, 56, 21, 75, 448, 304, 229, 218,
    546, 288, 321, 24, 352, 609, 722, 558, 364, 599, 90, 188, 356, 666]

private def log1x704 : Array ℕ :=
  #[646, 116, 176, 702, 679, 210, 478, 139, 662, 694, 576, 335, 343, 425, 250, 587, 78,
    259, 398, 317, 38, 433, 103, 379, 207]

private def logLens1 : Array (Array ℕ) :=
  #[log1x0, log1x32, log1x64, log1x96, log1x128, log1x160, log1x192, log1x224, log1x256,
    log1x288, log1x320, log1x352, log1x384, log1x416, log1x448, log1x480, log1x512,
    log1x544, log1x576, log1x608, log1x640, log1x672, log1x704]

private def logT (i : I) (v : ℕ) : ℕ :=
  grid (![logLens0, logLens1] i) v

private def zech0x0 : Array ℕ :=
  #[14, 19, 8, 3, 13, 15, 22, 4, 20, 7, 5, 2, 11, 0, 25, 17, 21, 24, 12, 23, 16, 10, 9,
    26, 6, 18]

private def zechLens0 : Array (Array ℕ) :=
  #[zech0x0]

private def zech1x0 : Array ℕ :=
  #[365, 195, 246, 583, 690, 394, 8, 565, 606, 291, 324, 451, 612, 401, 467, 452, 525,
    136, 22, 303, 75, 237, 721, 352, 360, 604, 224, 143, 505, 370, 242, 328]

private def zech1x32 : Array ℕ :=
  #[570, 623, 127, 174, 378, 433, 712, 473, 534, 416, 671, 109, 696, 626, 464, 178, 117,
    490, 260, 406, 475, 319, 64, 500, 197, 179, 313, 211, 223, 643, 446, 709]

private def zech1x64 : Array ℕ :=
  #[239, 725, 705, 33, 402, 326, 168, 659, 350, 228, 448, 354, 316, 259, 670, 95, 310,
    427, 684, 439, 57, 49, 376, 380, 351, 188, 724, 183, 157, 254, 167, 30]

private def zech1x96 : Array ℕ :=
  #[252, 72, 146, 411, 677, 77, 379, 595, 641, 520, 548, 121, 404, 94, 417, 569, 337, 574,
    678, 176, 86, 689, 39, 486, 144, 484, 185, 518, 11, 414, 555, 262]

private def zech1x128 : Array ℕ :=
  #[514, 325, 220, 154, 630, 233, 647, 420, 76, 575, 662, 184, 393, 532, 567, 108, 349,
    640, 129, 12, 231, 493, 50, 79, 111, 488, 578, 470, 695, 170, 173, 227]

private def zech1x160 : Array ℕ :=
  #[381, 710, 190, 51, 171, 42, 80, 506, 589, 405, 536, 535, 261, 333, 209, 702, 58, 631,
    177, 134, 667, 685, 638, 471, 204, 54, 608, 599, 3, 669, 491, 591]

private def zech1x192 : Array ℕ :=
  #[715, 358, 723, 717, 85, 632, 657, 251, 372, 97, 507, 123, 476, 397, 103, 248, 665,
    478, 502, 707, 265, 519, 340, 362, 320, 304, 368, 682, 112, 706, 614, 294]

private def zech1x224 : Array ℕ :=
  #[533, 332, 556, 287, 218, 611, 468, 47, 180, 357, 552, 353, 19, 283, 637, 390, 200,
    373, 82, 551, 716, 189, 594, 377, 661, 587, 241, 202, 169, 110, 43, 145]

private def zech1x256 : Array ℕ :=
  #[664, 37, 398, 164, 159, 410, 105, 215, 323, 497, 542, 562, 106, 275, 714, 17, 603,
    547, 299, 510, 469, 199, 426, 32, 113, 302, 499, 162, 247, 88, 74, 321]

private def zech1x288 : Array ℕ :=
  #[26, 62, 675, 214, 563, 27, 436, 300, 613, 503, 270, 621, 573, 720, 545, 229, 554, 443,
    407, 120, 29, 327, 655, 133, 465, 479, 114, 102, 38, 584, 186, 447]

private def zech1x320 : Array ℕ :=
  #[546, 361, 213, 125, 482, 369, 81, 280, 222, 298, 521, 409, 36, 249, 343, 67, 281, 540,
    268, 264, 431, 586, 576, 726, 428, 526, 219, 403, 256, 635, 557, 609]

private def zech1x352 : Array ℕ :=
  #[560, 137, 115, 666, 387, 728, 559, 455, 430, 708, 187, 722, 0, 359, 553, 347, 70, 96,
    201, 371, 31, 311, 489, 512, 208, 258, 207, 286, 636, 56, 601, 181]

private def zech1x384 : Array ℕ :=
  #[84, 383, 234, 245, 91, 653, 658, 203, 673, 460, 9, 644, 432, 78, 191, 697, 622, 681,
    483, 44, 158, 530, 619, 40, 226, 128, 596, 267, 450, 515, 528, 166]

private def zech1x416 : Array ℕ :=
  #[153, 550, 345, 18, 449, 541, 101, 138, 250, 654, 243, 419, 273, 322, 700, 206, 317, 5,
    142, 462, 271, 651, 385, 501, 466, 34, 516, 531, 691, 607, 217, 21]

private def zech1x448 : Array ℕ :=
  #[561, 481, 148, 650, 193, 235, 25, 274, 331, 474, 444, 6, 566, 295, 276, 232, 59, 680,
    571, 149, 627, 633, 140, 508, 408, 618, 517, 585, 645, 679, 719, 338]

private def zech1x480 : Array ℕ :=
  #[413, 130, 348, 672, 472, 308, 568, 132, 688, 151, 399, 46, 511, 118, 318, 124, 676,
    544, 238, 382, 718, 60, 330, 107, 309, 71, 392, 485, 620, 463, 150, 87]

private def zech1x512 : Array ℕ :=
  #[104, 147, 126, 306, 53, 496, 292, 269, 457, 41, 625, 192, 272, 648, 305, 624, 172, 52,
    459, 435, 617, 522, 529, 165, 523, 400, 301, 480, 543, 412, 422, 597]

private def zech1x544 : Array ℕ :=
  #[20, 288, 456, 504, 487, 683, 727, 454, 610, 527, 35, 160, 89, 364, 366, 236, 421, 339,
    642, 605, 7, 616, 28, 549, 221, 68, 15, 13, 539, 315, 424, 335]

private def zech1x576 : Array ℕ :=
  #[687, 656, 628, 344, 83, 593, 711, 495, 205, 693, 425, 391, 253, 45, 524, 438, 668,
    285, 513, 100, 498, 23, 90, 196, 386, 135, 429, 289, 615, 395, 63, 363]

private def zech1x608 : Array ℕ :=
  #[24, 367, 649, 572, 698, 61, 564, 461, 225, 458, 307, 713, 296, 14, 442, 415, 537, 492,
    277, 704, 577, 312, 48, 703, 156, 663, 73, 161, 65, 92, 634, 99]

private def zech1x640 : Array ℕ :=
  #[263, 293, 290, 692, 701, 356, 602, 346, 230, 16, 592, 182, 240, 279, 374, 155, 278,
    588, 98, 257, 334, 694, 639, 660, 175, 646, 384, 582, 163, 152, 255, 122]

private def zech1x672 : Array ℕ :=
  #[141, 445, 10, 266, 423, 355, 210, 441, 69, 131, 418, 581, 652, 66, 629, 375, 494, 434,
    674, 396, 342, 139, 93, 590, 538, 297, 212, 341, 477, 116, 198, 579]

private def zech1x704 : Array ℕ :=
  #[336, 329, 699, 216, 55, 284, 4, 119, 509, 437, 453, 388, 600, 440, 314, 282, 598, 558,
    2, 389, 686, 580, 244, 194]

private def zechLens1 : Array (Array ℕ) :=
  #[zech1x0, zech1x32, zech1x64, zech1x96, zech1x128, zech1x160, zech1x192, zech1x224,
    zech1x256, zech1x288, zech1x320, zech1x352, zech1x384, zech1x416, zech1x448,
    zech1x480, zech1x512, zech1x544, zech1x576, zech1x608, zech1x640, zech1x672,
    zech1x704]

private def zechT (i : I) (v : ℕ) : ℕ :=
  grid (![zechLens0, zechLens1] i) v

private def digit (i : I) (x : Pt i) (j : J i) : K :=
  (((digT i (ix x)) / 3 ^ j.val) % 3 : ℕ)

private def rule (i : I) (j : J i) : K :=
  ((![#[2, 0, 1], #[1, 2, 1, 2, 1, 2]] i).getD j.val 0 : ℕ)

private noncomputable def modulus (i : I) : K[X] :=
  X ^ (e i) - ofFn (e i) (rule i)

private lemma mon (i : I) : (modulus i).Monic :=
  monic_X_pow_sub (ofFn_degree_lt _)

private lemma deg (i : I) : (modulus i).natDegree = e i := by
  unfold modulus; rw [natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · rw [natDegree_X_pow]; exact ofFn_natDegree_lt (by unfold e; omega) _

private abbrev Q (i : I) :=
  AdjoinRoot (modulus i)

private noncomputable def val (i : I) (x : Pt i) : Q i :=
  AdjoinRoot.mk _ (ofFn (e i) (digit i x))

private noncomputable def g (i : I) : Q i :=
  AdjoinRoot.root _

private def pack (i : I) (f : J i → K) : ℕ :=
  ∑ j : J i, (f j).val * 3 ^ j.val

private def last (i : I) : J i :=
  ⟨e i - 1, by unfold e; omega⟩

private def shift (i : I) (k : Ex i) (j : J i) : K :=
  if j.val = 0 then 0 else digit i (some k) ⟨j.val - 1, by have h := j.isLt; omega⟩

private def zech (i : I) (k : Ex i) : Pt i :=
  el i (zechT i k.val)

private def good (i : I) (k : Ex i) : Prop :=
  el i (logT i (pack i (digit i (some k)))) = some k ∧
    (∀ j : J i,
        digit i (some (k + 1)) j = shift i k j + digit i (some k) (last i) * rule i j) ∧
      (∀ j : J i, digit i (zech i k) j = digit i (some 0) j + digit i (some k) j)

private instance instGood (i : I) (k : Ex i) : Decidable (good i k) := by
  unfold good
  infer_instance

private lemma checks0 : ∀ k : Ex 0, good 0 k := by decide +kernel

private lemma checks1 : ∀ k : Ex 1, good 1 k := by decide +kernel

private lemma check (i : I) : ∀ k : Ex i, good i k := by
  fin_cases i <;>
    first
    | exact checks0
    | exact checks1

private lemma init :
    ∀ i : I,
      el i (logT i (pack i (digit i none))) = none ∧
        (∀ j : J i, digit i none j = 0) ∧
          (∀ j : J i, digit i (some 0) j = if j.val = 0 then 1 else 0) :=
  by decide +kernel

private lemma inj (i : I) : Function.Injective (val i) := by
  intro x y h; have d := AdjoinRoot.mk_eq_mk.mp h
  have eq : ofFn (e i) (digit i x) = ofFn (e i) (digit i y) := by
    apply sub_eq_zero.mp
    by_contra ne; have lo := natDegree_le_of_dvd d ne; rw [deg] at lo
    have hi := natDegree_sub_le (ofFn (e i) (digit i x)) (ofFn (e i) (digit i y))
    have a := ofFn_natDegree_lt (by unfold e; omega : 1 ≤ e i) (digit i x)
    have b := ofFn_natDegree_lt (by unfold e; omega : 1 ≤ e i) (digit i y); omega
  have dec (v : Pt i) : el i (logT i (pack i (digit i v))) = v := by
    cases v with
    | none => exact (init i).1
    | some k => exact (check i k).1
  rw [← dec x, ← dec y, (injective_ofFn (e i)) eq]

private lemma onto (i : I) : Function.Surjective (val i) := by
  let B := (AdjoinRoot.powerBasis' (mon i)).basis
  have f : Finite (Q i) := Finite.of_equiv _ B.equivFun.toEquiv.symm
  apply (Nat.bijective_iff_injective_and_card _).2 ⟨inj i, ?_⟩ |>.2
  have eq := Nat.card_congr B.equivFun.toEquiv
  change Nat.card (Q i) = Nat.card (Fin ((modulus i).natDegree) → K) at eq
  rw [eq, Nat.card_fun, Nat.card_fin, Nat.card_zmod, deg]; simp [Pt, Ex, m]
  have z : 0 < 3 ^ e i := by positivity
  omega

private lemma vzero (i : I) : val i none = 0 := by
  have h : digit i none = 0 := funext (init i).2.1; unfold val; rw [h, map_zero, map_zero]

private lemma vone (i : I) : val i (some 0) = 1 := by
  have h : ofFn (e i) (digit i (some 0)) = 1 := by
    ext j; by_cases hj : j < e i
    · rw [ofFn_coeff_eq_val_of_lt _ hj, (init i).2.2, coeff_one]
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), coeff_one]
      simp [show j ≠ 0 by unfold e at hj; omega]
  unfold val; rw [h, map_one]

private lemma step (i : I) (k : Ex i) : val i (some (k + 1)) = g i * val i (some k) := by
  let f := ofFn (e i) (digit i (some k)); let z := digit i (some k) (last i)
  have ee : ofFn (e i) (digit i (some (k + 1))) = X * f - C z * modulus i := by
    ext j; rw [coeff_sub, coeff_C_mul, modulus, coeff_sub, coeff_X_pow]
    by_cases hj : j < e i
    · rw [ofFn_coeff_eq_val_of_lt _ hj, ofFn_coeff_eq_val_of_lt _ hj, (check i k).2.1]
      have ne : j ≠ e i := by omega
      rw [ite_eq_right ne]; unfold shift
      cases j with
      | zero => simp [z]
      | succ j => simp [f, ofFn_coeff_eq_val_of_lt _ (by omega : j < e i), z]
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), ofFn_coeff_eq_zero_of_ge _ (by omega)]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by unfold e at hj; omega : j ≠ 0)
      rw [coeff_X_mul]; by_cases h : j + 1 = e i
      · have lt : j < e i := by omega
        rw [ite_eq_left h]; simp [f, ofFn_coeff_eq_val_of_lt _ lt, z, last, ← h]
      · rw [ite_eq_right h]; simp [f, ofFn_coeff_eq_zero_of_ge _ (by omega : e i ≤ j)]
  change AdjoinRoot.mk _ _ = _
  rw [ee, map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero,
    AdjoinRoot.mk_X]
  rfl

private lemma power (i : I) (k : ℕ) : val i (some (Fin.ofNat (m i) k)) = g i ^ k := by
  induction k with
  | zero => simpa using vone i
  | succ k
    ih =>
    have eq : Fin.ofNat (m i) (k + 1) = Fin.ofNat (m i) k + 1 := by
      apply Fin.ext
      simp [Fin.val_add, Nat.add_mod]
    rw [eq, step, ih, pow_succ']

private def mult {i : I} : Pt i → Pt i → Pt i
  | some x, some y => some (x + y)
  | _, _ => none

private lemma vMul (i : I) (x y : Pt i) : val i (mult x y) = val i x * val i y := by
  cases x <;> cases y <;> simp only [mult, vzero, zero_mul, mul_zero]; rename_i x y
  have eq (k : Ex i) : val i (some k) = g i ^ k.val := by simpa using power i k.val
  have t := power i (x.val + y.val)
  change val i (some (x + y)) = g i ^ (x.val + y.val) at t; rw [t, pow_add, eq, eq]

private def add {i : I} : Pt i → Pt i → Pt i
  | none, x => x
  | some x, none => some x
  | some x, some y => mult (some x) (zech i (y - x))

private lemma vZech (i : I) (k : Ex i) : val i (zech i k) = 1 + val i (some k) := by
  rw [← vone i]; unfold val; rw [← map_add, ← map_add]
  exact congrArg (fun v => AdjoinRoot.mk _ (ofFn (e i) v)) (funext ((check i k).2.2))

private lemma vAdd (i : I) (x y : Pt i) : val i (add x y) = val i x + val i y := by
  cases x <;> cases y <;> simp only [add, vzero, zero_add, add_zero]; rename_i x y
  rw [vMul, vZech, mul_add, mul_one, ← vMul]; change _ + val i (some (x + (y - x))) = _
  rw [add_comm x, sub_add_cancel]

private lemma fieldQ (i : I) : IsField (Q i)
    where
  exists_pair_ne :=
    ⟨val i none, val i (some 0), fun h => by have e := inj i h; contradiction⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx; obtain ⟨v, rfl⟩ := onto i x
    cases v with
    | none => exact (hx (vzero i)).elim
    | some k =>
      refine ⟨val i (some (-k)), ?_⟩; rw [← vMul]
      change val i (some (k + -k)) = 1; rw [add_neg_cancel, vone]

private noncomputable instance instFieldQ (i : I) : Field (Q i) :=
  (fieldQ i).toField

private noncomputable instance instFintypeQ (i : I) : Fintype (Q i) :=
  Fintype.ofEquiv (Pt i) (Equiv.ofBijective _ ⟨inj i, onto i⟩)

private lemma cardQ (i : I) : Fintype.card (Q i) = 3 ^ e i := by
  rw [Fintype.card_congr (Equiv.ofBijective _ ⟨inj i, onto i⟩).symm]
  exact (by decide +kernel : ∀ i : I, Fintype.card (Pt i) = 3 ^ e i) i

private def sign {i : I} : Pt i → ℤ
  | none => 0
  | some k => if k.val % 2 = 0 then 1 else -1

private lemma sqs (i : I) (k : Ex i) :
    let a := k.val / 2
    let b := a + m i / 2
    ∀ y : Ex i, (y + y = k ↔ k.val % 2 = 0 ∧ (y.val = a ∨ y.val = b)) := by
  intro a b y; have hy := y.isLt; have hk := k.isLt
  have even := (by decide +kernel : ∀ i : I, m i = 2 * (m i / 2)) i
  rw [Fin.ext_iff, Fin.val_add]; by_cases small : y.val + y.val < m i
  · rw [Nat.mod_eq_of_lt small]; unfold a b; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; unfold a b; omega

private def sqCount (i : I) (k : Ex i) : ℕ :=
  (univ.filter (fun y : Ex i => y + y = k)).card

private lemma squareFib (i : I) (k : Ex i) :
    sqCount i k = if k.val % 2 = 0 then 2 else 0 := by
  unfold sqCount; have pos : 0 < m i := Nat.pos_of_ne_zero (NeZero.ne _)
  have even := (by decide +kernel : ∀ i : I, m i = 2 * (m i / 2)) i; have bound := k.isLt
  let a : Ex i := ⟨k.val / 2, by omega⟩; let b : Ex i := ⟨k.val / 2 + m i / 2, by omega⟩
  by_cases ok : k.val % 2 = 0
  · have eq : (univ.filter (fun y : Ex i => y + y = k)) = { a, b } := by
      ext y
      rw [mem_filter, mem_insert, mem_singleton]; simp only [mem_univ, true_and]
      rw [sqs]; simp only [ok, true_and, Fin.ext_iff]; rfl
    rw [eq, ite_eq_left ok,
      card_pair
        (by
          intro h; have z := congrArg Fin.val h
          change k.val / 2 = k.val / 2 + m i / 2 at z; omega)]
  · have eq : (univ.filter (fun y : Ex i => y + y = k)) = ∅ := by ext y; simp [sqs, ok]
    rw [eq, ite_eq_right ok, card_empty]

private lemma parity (i : I) (x y : Ex i) : (x - y).val % 2 = 0 ↔ x.val % 2 = y.val % 2 := by
  have hr := (by decide +kernel : ∀ i : I, m i = 2 * (m i / 2)) i; have hx := x.isLt
  have hy := y.isLt
  by_cases h : y ≤ x
  · rw [Fin.sub_val_of_le h]; change y.val ≤ x.val at h; omega
  · have lt : x.val < y.val := Fin.lt_def.mp (lt_of_not_ge h)
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega : m i - y.val + x.val < m i)]; omega

private lemma fibers (i : I) (d : Ex i) (x : Pt i) :
    (((univ.filter (fun y : Pt i => mult (some d) (mult y y) = x)).card : ℕ) : ℤ) =
      1 + sign (some d) * sign x := by
  cases x with
  |
    none =>
    have eq :
      (univ.filter (fun y : Pt i => mult (some d) (mult y y) = none)) = { none } := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      cases y <;> simp [mult]
    rw [eq, card_singleton]; simp [sign]
  | some
    k =>
    have eq :
      (univ.filter (fun y : Pt i => mult (some d) (mult y y) = some k)) =
        (univ.filter (fun y : Ex i => y + y = k - d)).image some := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_image]
      cases y with
      | none => simp [mult]
      | some v =>
        simp only [mult, Option.some.injEq]; constructor
        · intro h; refine ⟨v, ?_, rfl⟩; rw [← h]; abel
        · rintro ⟨w, u, rfl⟩; rw [u]; abel
    rw [eq, card_image_of_injective _ (Option.some_injective _), ← sqCount, squareFib]
    by_cases a : d.val % 2 = 0 <;> by_cases b : k.val % 2 = 0 <;>
        simp [sign, parity, a, b] <;>
      omega

private def two (i : I) : Pt i :=
  add (some 0) (some 0)

private lemma vTwo (i : I) : val i (two i) = 2 := by rw [two, vAdd, vone]; norm_num

private def rhs (i : I) (b : Bool) (x : Pt i) : Pt i :=
  let w := mult x x
  let d := two i
  let h := mult x (add d (mult w (add d (mult w (add d w)))))
  if b then mult (add x d) h else h

private def poly {A : Type*} [CommRing A] (b : Bool) (t x : A) : A :=
  let r := septic x + 2 - 4 * t
  if b then (x + 2) * r else r

private lemma rhsEval (i : I) (b : Bool) (x : Pt i) :
    val i (rhs i b x) = poly b 2 (val i x) := by
  have z : (3 : Q i) = 0 := by
    have h := congrArg (algebraMap K (Q i)) (by decide : (3 : K) = 0)
    simpa only [map_ofNat, map_zero] using h
  have eq :
    val i x * (2 + (val i x) ^ 2 * (2 + (val i x) ^ 2 * (2 + (val i x) ^ 2))) =
      septic (val i x) + 2 - 4 * 2 := by
    unfold septic
    linear_combination (3 * (val i x) ^ 5 - 4 * (val i x) ^ 3 + 3 * val i x + 2) * z
  cases b <;>
    simp only [rhs, poly, Bool.false_eq_true, ite_false, ite_true, vMul, vAdd, vTwo,
      ← pow_two, eq]

private def plusNum (i : I) (b : Bool) : ℕ :=
  if i = 0 then (if b then 26 else 27) else if b then 890 else 891

private lemma sumCert (i : I) (b : Bool) :
    (∑ x : Pt i, (1 + sign (rhs i b x))) = (plusNum i b : ℤ) := by
  fin_cases i <;> cases b <;> decide +kernel

private lemma affineCount (i : I) (b : Bool) {A : Type*} [Field A] [Fintype A]
    (c : Fintype.card A = 3 ^ e i) :
    Nat.card { v : A × A // v.2 ^ 2 = poly b 2 v.1 } = plusNum i b := by
  classical
  let L : Q i ≃+* A := FiniteField.ringEquivOfCardEq ((cardQ i).trans c.symm)
  let H : Pt i ≃ A := (Equiv.ofBijective _ ⟨inj i, onto i⟩).trans L.toEquiv
  let accept := fun v : Pt i × Pt i => mult v.2 v.2 = rhs i b v.1
  have he (x y : Pt i) : mult y y = rhs i b x ↔ (H y) ^ 2 = poly b 2 (H x) := by
    rw [← (inj i).eq_iff, vMul, rhsEval, ← L.injective.eq_iff]
    change _ ↔ (L (val i y)) ^ 2 = poly b 2 (L (val i x))
    cases b <;>
      simp only [poly, septic, ite_true, Bool.false_eq_true, ite_false, map_mul, map_pow,
        map_sub, map_add, map_ofNat, pow_two]
  let E :=
    Equiv.subtypeEquiv (H.prodCongr H) (p := accept) (q := fun v : A × A =>
      v.2 ^ 2 = poly b 2 v.1) (fun v => he ..)
  rw [← Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let fs : Finset (Pt i × Pt i) := univ.filter accept
  have split :
    fs.card = ∑ x : Pt i, (univ.filter (fun y : Pt i => mult y y = rhs i b x)).card := by
    rw [← card_sigma]; apply card_bij (fun xy _ => ⟨xy.1, xy.2⟩)
    · intro xy h; simpa [fs, accept] using h
    · intro x _ y _ h; cases x; cases y; simpa using h
    · rintro ⟨x, y⟩ h; exact ⟨(x, y), by simpa [fs, accept] using h, rfl⟩
  have oneM (y : Pt i) : mult (some 0) (mult y y) = mult y y := by cases y <;> simp [mult]
  have fib (x : Pt i) :
    ((univ.filter (fun y : Pt i => mult y y = rhs i b x)).card : ℤ) =
      1 + sign (rhs i b x) := by
    simpa only [oneM, sign, Fin.val_zero, Nat.zero_mod, ite_true, one_mul] using
      fibers i 0 (rhs i b x)
  change fs.card = _; apply Int.natCast_inj.mp; rw [split, Nat.cast_sum]; simp_rw [fib]
  exact sumCert i b

/--
**Point counts for the septic Frey pair.** Put $f(X)=X^7-7X^5+14X^3-7X$. For a finite field
$A$ and $t\in A$, let $M_t$ be one more than the number of points $(x,y)\in A^2$ of the affine
curve $C^-_t:\ y^2=f(x)+2-4t$, and $P_t$ two more than the number of points of the affine
curve $C^+_t:\ y^2=(x+2)(f(x)+2-4t)$.

Suppose $2\ne0$ in $A$, and let $q>1$ and $n$ be natural numbers with $|A|=q^n$,
$q\equiv2,3,4,5\pmod7$ and $3\nmid n$. Then $f$ permutes $A$, and for every $t\in A$ with
$t\ne0$ and $t\ne1$, the curve $C^-_t$ has exactly $q^n$ affine points and $C^+_t$ exactly
$q^n-1$, so $M_t=P_t=q^n+1$. The count does not use $t\ne1$; the hypothesis is kept to match
the parameter range of the source's family.

For $t=2$: if $|A|=27$, the two affine curves have $27$ and $26$ points, so $M_2=P_2=28$; if
$|A|=729$, they have $891$ and $890$ points, so $M_2=P_2=892$.

Source: Henri Darmon, [Rigid local systems, Hilbert modular forms, and Fermat’s last theorem](https://swc-math.github.io/aws/1998/98Darmon.pdf#page=11), §1.3, pp. 11–12, equations (3) and (4). The point counts for these two septic models are derived here.
-/
-- Read projectively, the constants 1 and 2 stand for the points at infinity of smooth
-- models of the two curves; that reading is not proved here.
public theorem point_counts_for_the_septic_frey_pair_over_finite_fields (A : Type*)
    [Field A] [Fintype A] :
    let f (x : A) := x ^ 7 - 7 * x ^ 5 + 14 * x ^ 3 - 7 * x
    let M (t : A) := Nat.card { v : A × A // v.2 ^ 2 = f v.1 + 2 - 4 * t } + 1
    let P (t : A) :=
      Nat.card { v : A × A // v.2 ^ 2 = (v.1 + 2) * (f v.1 + 2 - 4 * t) } + 2
    (∀ q n : ℕ,
        1 < q →
          q % 7 ∈ ({ 2, 3, 4, 5 } : Finset ℕ) →
            ¬3 ∣ n →
              Fintype.card A = q ^ n →
                (2 : A) ≠ 0 →
                  Function.Bijective f ∧
                    ∀ t : A, t ≠ 0 → t ≠ 1 → M t = q ^ n + 1 ∧ P t = q ^ n + 1) ∧
      (Fintype.card A = 27 → M 2 = 28 ∧ P 2 = 28) ∧
        (Fintype.card A = 729 → M 2 = 892 ∧ P 2 = 892) := by
  classical
  intro f M P; constructor
  · intro q n hq h hn c h2
    have gcd : Nat.Coprime 7 (Fintype.card A ^ 2 - 1) := c.symm ▸ cop q n h hn hq
    have bij := perm (K := A) gcd; refine ⟨bij, ?_⟩; intro t ht _
    change Nat.card (minus t) + 1 = _ ∧ Nat.card (plus t) + 2 = _
    rw [Nat.card_congr (minusEquiv t bij),
      Nat.card_congr ((plusEquiv t bij).trans (hyp t ht h2)), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_units, c]
    have poss : 0 < q ^ n := by positivity
    omega
  · constructor
    · intro c; have m := affineCount 0 false (A := A) c
      have p := affineCount 0 true (A := A) c; change Nat.card (minus (2 : A)) = 27 at m
      change Nat.card (plus (2 : A)) = 26 at p
      change Nat.card (minus (2 : A)) + 1 = _ ∧ Nat.card (plus (2 : A)) + 2 = _
      rw [m, p]; decide
    · intro c; have m := affineCount 1 false (A := A) c
      have p := affineCount 1 true (A := A) c; change Nat.card (minus (2 : A)) = 891 at m
      change Nat.card (plus (2 : A)) = 890 at p
      change Nat.card (minus (2 : A)) + 1 = _ ∧ Nat.card (plus (2 : A)) + 2 = _
      rw [m, p]; decide


end SepticFreyFibers
