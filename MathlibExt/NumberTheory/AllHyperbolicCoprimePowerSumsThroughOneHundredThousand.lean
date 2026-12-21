/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # All hyperbolic coprime power sums through one hundred thousand -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def hit : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {(2, 5, 7, 2, 3, 4), (2, 7, 17, 3, 71, 2), (13, 2, 7, 3, 2, 9), (3, 5, 11, 4, 122, 2)}

private def good (x p y q z r : ℕ) : Prop :=
  2 ≤ x ∧
    2 ≤ y ∧
      2 ≤ z ∧
        2 ≤ p ∧
          2 ≤ q ∧
            2 ≤ r ∧
              x ^ p ≤ y ^ q ∧
                x ^ p + y ^ q = z ^ r ∧
                  z ^ r ≤ 100000 ∧ Nat.gcd x y = 1 ∧ p * q + p * r + q * r < p * q * r

private abbrev R :=
  ℕ × ℕ × ℕ

private def rep (v : R) : Prop :=
  2 ≤ v.2.1 ∧ 2 ≤ v.2.2 ∧ v.1 = v.2.1 ^ v.2.2 ∧ v.1 ≤ 100000

private def atomsG0 : Array R :=
  #[(4, 2, 2), (8, 2, 3), (16, 2, 4), (32, 2, 5), (64, 2, 6), (128, 2, 7), (256, 2, 8),
    (512, 2, 9), (1024, 2, 10), (2048, 2, 11), (4096, 2, 12), (8192, 2, 13)]

private def atomsG1 : Array R :=
  #[(16384, 2, 14), (32768, 2, 15), (65536, 2, 16), (9, 3, 2), (27, 3, 3), (81, 3, 4),
    (243, 3, 5), (729, 3, 6), (2187, 3, 7), (6561, 3, 8), (19683, 3, 9), (59049, 3, 10)]

private def atomsG2 : Array R :=
  #[(16, 4, 2), (64, 4, 3), (256, 4, 4), (1024, 4, 5), (4096, 4, 6), (16384, 4, 7),
    (65536, 4, 8), (25, 5, 2), (125, 5, 3), (625, 5, 4), (3125, 5, 5), (15625, 5, 6)]

private def atomsG3 : Array R :=
  #[(78125, 5, 7), (36, 6, 2), (216, 6, 3), (1296, 6, 4), (7776, 6, 5), (46656, 6, 6),
    (49, 7, 2), (343, 7, 3), (2401, 7, 4), (16807, 7, 5), (64, 8, 2), (512, 8, 3)]

private def atomsG4 : Array R :=
  #[(4096, 8, 4), (32768, 8, 5), (81, 9, 2), (729, 9, 3), (6561, 9, 4), (59049, 9, 5),
    (100, 10, 2), (1000, 10, 3), (10000, 10, 4), (100000, 10, 5), (121, 11, 2), (1331, 11, 3)]

private def atomsG5 : Array R :=
  #[(14641, 11, 4), (144, 12, 2), (1728, 12, 3), (20736, 12, 4), (169, 13, 2), (2197, 13, 3),
    (28561, 13, 4), (196, 14, 2), (2744, 14, 3), (38416, 14, 4), (225, 15, 2), (3375, 15, 3)]

private def atomsG6 : Array R :=
  #[(50625, 15, 4), (256, 16, 2), (4096, 16, 3), (65536, 16, 4), (289, 17, 2), (4913, 17, 3),
    (83521, 17, 4), (324, 18, 2), (5832, 18, 3), (361, 19, 2), (6859, 19, 3), (400, 20, 2)]

private def atomsG7 : Array R :=
  #[(8000, 20, 3), (441, 21, 2), (9261, 21, 3), (484, 22, 2), (10648, 22, 3), (529, 23, 2),
    (12167, 23, 3), (576, 24, 2), (13824, 24, 3), (625, 25, 2), (15625, 25, 3), (676, 26, 2)]

private def atomsG8 : Array R :=
  #[(17576, 26, 3), (729, 27, 2), (19683, 27, 3), (784, 28, 2), (21952, 28, 3), (841, 29, 2),
    (24389, 29, 3), (900, 30, 2), (27000, 30, 3), (961, 31, 2), (29791, 31, 3), (1024, 32, 2)]

private def atomsG9 : Array R :=
  #[(32768, 32, 3), (1089, 33, 2), (35937, 33, 3), (1156, 34, 2), (39304, 34, 3),
    (1225, 35, 2), (42875, 35, 3), (1296, 36, 2), (46656, 36, 3), (1369, 37, 2),
    (50653, 37, 3), (1444, 38, 2)]

private def atomsG10 : Array R :=
  #[(54872, 38, 3), (1521, 39, 2), (59319, 39, 3), (1600, 40, 2), (64000, 40, 3),
    (1681, 41, 2), (68921, 41, 3), (1764, 42, 2), (74088, 42, 3), (1849, 43, 2),
    (79507, 43, 3), (1936, 44, 2)]

private def atomsG11 : Array R :=
  #[(85184, 44, 3), (2025, 45, 2), (91125, 45, 3), (2116, 46, 2), (97336, 46, 3),
    (2209, 47, 2), (2304, 48, 2), (2401, 49, 2), (2500, 50, 2), (2601, 51, 2), (2704, 52, 2),
    (2809, 53, 2)]

private def atomsG12 : Array R :=
  #[(2916, 54, 2), (3025, 55, 2), (3136, 56, 2), (3249, 57, 2), (3364, 58, 2), (3481, 59, 2),
    (3600, 60, 2), (3721, 61, 2), (3844, 62, 2), (3969, 63, 2), (4096, 64, 2), (4225, 65, 2)]

private def atomsG13 : Array R :=
  #[(4356, 66, 2), (4489, 67, 2), (4624, 68, 2), (4761, 69, 2), (4900, 70, 2), (5041, 71, 2),
    (5184, 72, 2), (5329, 73, 2), (5476, 74, 2), (5625, 75, 2), (5776, 76, 2), (5929, 77, 2)]

private def atomsG14 : Array R :=
  #[(6084, 78, 2), (6241, 79, 2), (6400, 80, 2), (6561, 81, 2), (6724, 82, 2), (6889, 83, 2),
    (7056, 84, 2), (7225, 85, 2), (7396, 86, 2), (7569, 87, 2), (7744, 88, 2), (7921, 89, 2)]

private def atomsG15 : Array R :=
  #[(8100, 90, 2), (8281, 91, 2), (8464, 92, 2), (8649, 93, 2), (8836, 94, 2), (9025, 95, 2),
    (9216, 96, 2), (9409, 97, 2), (9604, 98, 2), (9801, 99, 2), (10000, 100, 2),
    (10201, 101, 2)]

private def atomsG16 : Array R :=
  #[(10404, 102, 2), (10609, 103, 2), (10816, 104, 2), (11025, 105, 2), (11236, 106, 2),
    (11449, 107, 2), (11664, 108, 2), (11881, 109, 2), (12100, 110, 2), (12321, 111, 2),
    (12544, 112, 2), (12769, 113, 2)]

private def atomsG17 : Array R :=
  #[(12996, 114, 2), (13225, 115, 2), (13456, 116, 2), (13689, 117, 2), (13924, 118, 2),
    (14161, 119, 2), (14400, 120, 2), (14641, 121, 2), (14884, 122, 2), (15129, 123, 2),
    (15376, 124, 2), (15625, 125, 2)]

private def atomsG18 : Array R :=
  #[(15876, 126, 2), (16129, 127, 2), (16384, 128, 2), (16641, 129, 2), (16900, 130, 2),
    (17161, 131, 2), (17424, 132, 2), (17689, 133, 2), (17956, 134, 2), (18225, 135, 2),
    (18496, 136, 2), (18769, 137, 2)]

private def atomsG19 : Array R :=
  #[(19044, 138, 2), (19321, 139, 2), (19600, 140, 2), (19881, 141, 2), (20164, 142, 2),
    (20449, 143, 2), (20736, 144, 2), (21025, 145, 2), (21316, 146, 2), (21609, 147, 2),
    (21904, 148, 2), (22201, 149, 2)]

private def atomsG20 : Array R :=
  #[(22500, 150, 2), (22801, 151, 2), (23104, 152, 2), (23409, 153, 2), (23716, 154, 2),
    (24025, 155, 2), (24336, 156, 2), (24649, 157, 2), (24964, 158, 2), (25281, 159, 2),
    (25600, 160, 2), (25921, 161, 2)]

private def atomsG21 : Array R :=
  #[(26244, 162, 2), (26569, 163, 2), (26896, 164, 2), (27225, 165, 2), (27556, 166, 2),
    (27889, 167, 2), (28224, 168, 2), (28561, 169, 2), (28900, 170, 2), (29241, 171, 2),
    (29584, 172, 2), (29929, 173, 2)]

private def atomsG22 : Array R :=
  #[(30276, 174, 2), (30625, 175, 2), (30976, 176, 2), (31329, 177, 2), (31684, 178, 2),
    (32041, 179, 2), (32400, 180, 2), (32761, 181, 2), (33124, 182, 2), (33489, 183, 2),
    (33856, 184, 2), (34225, 185, 2)]

private def atomsG23 : Array R :=
  #[(34596, 186, 2), (34969, 187, 2), (35344, 188, 2), (35721, 189, 2), (36100, 190, 2),
    (36481, 191, 2), (36864, 192, 2), (37249, 193, 2), (37636, 194, 2), (38025, 195, 2),
    (38416, 196, 2), (38809, 197, 2)]

private def atomsG24 : Array R :=
  #[(39204, 198, 2), (39601, 199, 2), (40000, 200, 2), (40401, 201, 2), (40804, 202, 2),
    (41209, 203, 2), (41616, 204, 2), (42025, 205, 2), (42436, 206, 2), (42849, 207, 2),
    (43264, 208, 2), (43681, 209, 2)]

private def atomsG25 : Array R :=
  #[(44100, 210, 2), (44521, 211, 2), (44944, 212, 2), (45369, 213, 2), (45796, 214, 2),
    (46225, 215, 2), (46656, 216, 2), (47089, 217, 2), (47524, 218, 2), (47961, 219, 2),
    (48400, 220, 2), (48841, 221, 2)]

private def atomsG26 : Array R :=
  #[(49284, 222, 2), (49729, 223, 2), (50176, 224, 2), (50625, 225, 2), (51076, 226, 2),
    (51529, 227, 2), (51984, 228, 2), (52441, 229, 2), (52900, 230, 2), (53361, 231, 2),
    (53824, 232, 2), (54289, 233, 2)]

private def atomsG27 : Array R :=
  #[(54756, 234, 2), (55225, 235, 2), (55696, 236, 2), (56169, 237, 2), (56644, 238, 2),
    (57121, 239, 2), (57600, 240, 2), (58081, 241, 2), (58564, 242, 2), (59049, 243, 2),
    (59536, 244, 2), (60025, 245, 2)]

private def atomsG28 : Array R :=
  #[(60516, 246, 2), (61009, 247, 2), (61504, 248, 2), (62001, 249, 2), (62500, 250, 2),
    (63001, 251, 2), (63504, 252, 2), (64009, 253, 2), (64516, 254, 2), (65025, 255, 2),
    (65536, 256, 2), (66049, 257, 2)]

private def atomsG29 : Array R :=
  #[(66564, 258, 2), (67081, 259, 2), (67600, 260, 2), (68121, 261, 2), (68644, 262, 2),
    (69169, 263, 2), (69696, 264, 2), (70225, 265, 2), (70756, 266, 2), (71289, 267, 2),
    (71824, 268, 2), (72361, 269, 2)]

private def atomsG30 : Array R :=
  #[(72900, 270, 2), (73441, 271, 2), (73984, 272, 2), (74529, 273, 2), (75076, 274, 2),
    (75625, 275, 2), (76176, 276, 2), (76729, 277, 2), (77284, 278, 2), (77841, 279, 2),
    (78400, 280, 2), (78961, 281, 2)]

private def atomsG31 : Array R :=
  #[(79524, 282, 2), (80089, 283, 2), (80656, 284, 2), (81225, 285, 2), (81796, 286, 2),
    (82369, 287, 2), (82944, 288, 2), (83521, 289, 2), (84100, 290, 2), (84681, 291, 2),
    (85264, 292, 2), (85849, 293, 2)]

private def atomsG32 : Array R :=
  #[(86436, 294, 2), (87025, 295, 2), (87616, 296, 2), (88209, 297, 2), (88804, 298, 2),
    (89401, 299, 2), (90000, 300, 2), (90601, 301, 2), (91204, 302, 2), (91809, 303, 2),
    (92416, 304, 2), (93025, 305, 2)]

private def atomsG33 : Array R :=
  #[(93636, 306, 2), (94249, 307, 2), (94864, 308, 2), (95481, 309, 2), (96100, 310, 2),
    (96721, 311, 2), (97344, 312, 2), (97969, 313, 2), (98596, 314, 2), (99225, 315, 2),
    (99856, 316, 2)]

private def atoms (n : ℕ) : R :=
  let bank : Fin 34 → Array R :=
    ![atomsG0, atomsG1, atomsG2, atomsG3, atomsG4, atomsG5, atomsG6, atomsG7, atomsG8,
      atomsG9, atomsG10, atomsG11, atomsG12, atomsG13, atomsG14, atomsG15, atomsG16, atomsG17,
      atomsG18, atomsG19, atomsG20, atomsG21, atomsG22, atomsG23, atomsG24, atomsG25,
      atomsG26, atomsG27, atomsG28, atomsG29, atomsG30, atomsG31, atomsG32, atomsG33];
  (bank (Fin.ofNat 34 (n / 12)))[n % 12]!

private def getR (i : Fin 407) : R :=
  atoms i.val

private def reps : Finset R :=
  univ.image getR

private def value : Finset ℕ :=
  reps.image Prod.fst

private theorem limits (x e : ℕ) (xb : 2 ≤ x) (eb : 2 ≤ e) (h : x ^ e ≤ 100000) :
    x ≤ 316 ∧ e ≤ 16 := by
  constructor
  · by_contra! bad; have v : 317 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by
    omega) _
    have w : x ^ 2 ≤ x ^ e := Nat.pow_le_pow_right (by omega) eb; omega
  · by_contra! bad; have v : 2 ^ 17 ≤ 2 ^ e := Nat.pow_le_pow_right (by
    decide) bad
    have w : 2 ^ e ≤ x ^ e := Nat.pow_le_pow_left xb _; omega

private def startG0 : Array ℕ :=
  #[0, 0, 0, 15, 24, 31, 37, 42, 46, 50, 54, 58, 61, 64, 67, 70]

private def startG1 : Array ℕ :=
  #[73, 76, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103, 105]

private def startG2 : Array ℕ :=
  #[107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137]

private def startG3 : Array ℕ :=
  #[138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153]

private def startG4 : Array ℕ :=
  #[154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169]

private def startG5 : Array ℕ :=
  #[170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185]

private def startG6 : Array ℕ :=
  #[186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201]

private def startG7 : Array ℕ :=
  #[202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217]

private def startG8 : Array ℕ :=
  #[218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233]

private def startG9 : Array ℕ :=
  #[234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249]

private def startG10 : Array ℕ :=
  #[250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265]

private def startG11 : Array ℕ :=
  #[266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281]

private def startG12 : Array ℕ :=
  #[282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297]

private def startG13 : Array ℕ :=
  #[298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313]

private def startG14 : Array ℕ :=
  #[314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329]

private def startG15 : Array ℕ :=
  #[330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345]

private def startG16 : Array ℕ :=
  #[346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361]

private def startG17 : Array ℕ :=
  #[362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377]

private def startG18 : Array ℕ :=
  #[378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393]

private def startG19 : Array ℕ :=
  #[394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406]

private def start (n : ℕ) : ℕ :=
  let bank : Fin 20 → Array ℕ :=
    ![startG0, startG1, startG2, startG3, startG4, startG5, startG6, startG7, startG8,
      startG9, startG10, startG11, startG12, startG13, startG14, startG15, startG16, startG17,
      startG18, startG19];
  (bank (Fin.ofNat 20 (n / 16)))[n % 16]!

private def chooseR (b e : ℕ) : Fin 407 :=
  Fin.ofNat 407 (start b + e - 2)

private theorem present (v : R) : v ∈ reps ↔ rep v := by
  constructor
  · intro h; obtain ⟨i, _, rfl⟩ := mem_image.mp h;
    exact (by unfold rep; decide +kernel : ∀ i : Fin 407, rep (getR i)) i
  · rintro ⟨xb, eb, eq, le⟩; have l := limits v.2.1 v.2.2 xb eb (eq ▸ le)
    let x : Fin 317 := ⟨v.2.1, by omega⟩; let e : Fin 17 := ⟨v.2.2, by omega⟩
    have h :=
      (by decide +kernel :
          ∀ x : Fin 317,
            ∀ e : Fin 17,
              2 ≤ x.val →
                2 ≤ e.val →
                  x.val ^ e.val ≤ 100000 →
                    getR (chooseR x.val e.val) = (x.val ^ e.val, x.val, e.val))
        x e xb eb (eq ▸ le)
    exact mem_image.mpr ⟨_, mem_univ _, h.trans (Prod.ext eq.symm rfl)⟩

private def bucketG0 : Array (List (Fin 407)) :=
  #[[217, 344], [5, 12, 29, 82, 216, 218, 343, 345],
    [6, 13, 26, 49, 73, 108, 201, 233, 328, 360], [],
    [0, 7, 14, 30, 35, 47, 75, 94, 215, 219, 342, 346], [102, 130], [], [],
    [1, 8, 27, 107, 120, 185, 249, 312, 376], [15, 214, 220, 341, 347], [122],
    [103, 187, 247, 314, 374]]

private def bucketG1 : Array (List (Fin 407)) :=
  #[[], [111, 183, 251, 310, 378], [], [143, 164, 270, 291, 397],
    [2, 9, 24, 213, 221, 340, 348], [61, 205, 229, 332, 356], [138, 169, 265, 296, 392],
    [83, 197, 237, 324, 364], [36], [89, 194, 240, 321, 367], [99, 189, 245, 316, 372], []]

private def bucketG2 : Array (List (Fin 407)) :=
  #[[], [31, 212, 222, 339, 349], [39, 115, 181, 253, 308, 380], [16], [20], [40],
    [125, 176, 258, 303, 385], [131, 173, 261, 300, 388],
    [3, 10, 28, 48, 74, 153, 154, 280, 281], [], [152, 155, 279, 282, 406],
    [63, 76, 200, 234, 327, 361]]

private def bucketG3 : Array (List (Fin 407)) :=
  #[[37, 60, 211, 223, 338, 350], [142, 165, 269, 292, 396], [65, 151, 156, 278, 283, 405],
    [], [], [95, 191, 243, 318, 370], [64, 204, 230, 331, 357], [45],
    [150, 157, 277, 284, 404], [], [], [41, 116, 119, 128, 179, 255, 306, 382]]

private def bucketG4 : Array (List (Fin 407)) :=
  #[[], [42, 210, 224, 337, 351], [96, 137, 170, 264, 297, 391], [57],
    [149, 158, 276, 285, 403], [], [136], [], [], [], [], []]

private def bucketG5 : Array (List (Fin 407)) :=
  #[[85, 196, 238, 323, 365], [59, 112, 141, 166, 268, 293, 395],
    [69, 148, 159, 275, 286, 402], [], [4, 11, 25, 46, 209, 225, 336, 352], [], [134], [],
    [91, 193, 241, 320, 368], [67, 203, 231, 330, 358], [79, 199, 235, 326, 362],
    [129, 174, 260, 301, 387]]

private def bucketG6 : Array (List (Fin 407)) :=
  #[[105, 186, 248, 313, 375], [71, 106, 109, 184, 250, 311, 377], [147, 160, 274, 287, 401],
    [], [104, 114, 123, 177, 257, 304, 384], [34, 62, 68], [], [72, 101, 188, 246, 315, 373],
    [], [17, 50, 208, 226, 335, 353], [78, 113, 182, 252, 309, 379], []]

private def bucketG7 : Array (List (Fin 407)) :=
  #[[21, 52, 135, 171, 263, 298, 390], [], [], [77, 126, 140, 167, 267, 294, 394],
    [146, 161, 273, 288, 400], [38, 43], [], [], [], [],
    [19, 51, 56, 97, 132, 190, 244, 317, 371], []]

private def bucketG8 : Array (List (Fin 407)) :=
  #[[], [], [70, 202, 232, 329, 359], [117, 180, 254, 307, 381], [54, 207, 227, 334, 354], [],
    [90], [87, 195, 239, 322, 366], [145, 162, 272, 289, 399], [], [],
    [81, 88, 118, 198, 236, 325, 363]]

private def bucketG9 : Array (List (Fin 407)) :=
  #[[92, 100], [], [], [55], [], [66, 127, 175, 259, 302, 386], [],
    [44, 139, 168, 266, 295, 393], [18], [33, 80, 86, 93, 192, 242, 319, 369], [], [124]]

private def bucketG10 : Array (List (Fin 407)) :=
  #[[133, 172, 262, 299, 389], [23, 53, 58, 206, 228, 333, 355], [144, 163, 271, 290, 398],
    [110], [121, 178, 256, 305, 383], [22, 32, 98], [84]]

private def bucket (n : ℕ) : (List (Fin 407)) :=
  let bank : Fin 11 → Array (List (Fin 407)) :=
    ![bucketG0, bucketG1, bucketG2, bucketG3, bucketG4, bucketG5, bucketG6, bucketG7,
      bucketG8, bucketG9, bucketG10];
  (bank (Fin.ofNat 11 (n / 12)))[n % 12]!

private theorem member (i : Fin 407) : i ∈ bucket ((getR i).1 % 127) :=
  (by decide +kernel : ∀ i : Fin 407, i ∈ bucket ((getR i).1 % 127)) i

private def test (i j : Fin 407) : Prop :=
  let a := getR i;
  let b := getR j;
  let s := a.1 + b.1;
  a.1 ≤ b.1 →
    s ≤ 100000 →
      ∀ l ∈ bucket (s % 127),
        let c := getR l;
        c.1 = s →
          Nat.gcd a.2.1 b.2.1 = 1 →
            a.2.2 * b.2.2 + a.2.2 * c.2.2 + b.2.2 * c.2.2 < a.2.2 * b.2.2 * c.2.2 →
              (a.2.1, a.2.2, b.2.1, b.2.2, c.2.1, c.2.2) ∈ hit

private def pass (i j : Fin 407) : Bool :=
  let a := getR i;
  let b := getR j;
  let s := a.1 + b.1;
  if a.1 ≤ b.1 ∧ s ≤ 100000 then
    (bucket (s % 127)).all
      (fun l ↦
        let c := getR l;
        if
            c.1 = s ∧
              Nat.gcd a.2.1 b.2.1 = 1 ∧
                a.2.2 * b.2.2 + a.2.2 * c.2.2 + b.2.2 * c.2.2 < a.2.2 * b.2.2 * c.2.2 then
          decide ((a.2.1, a.2.2, b.2.1, b.2.2, c.2.1, c.2.2) ∈ hit)
        else true)
  else true

private theorem passOK (i j : Fin 407) (h : pass i j = true) : test i j := by
  unfold test; dsimp only; intro ab lim l hl eq gd sig; unfold pass at h; dsimp only at h
  simp only [ab, lim, and_self, ite_true, List.all_eq_true] at h; have z := h l hl;
  simpa [eq, gd, sig] using z

private def scan (t : ℕ) : Prop :=
  ∀ j : Fin 407, pass (Fin.ofNat 407 t) j = true

private theorem doneC0 : ∀ t : Fin 8, scan (0 + t.val) := by unfold scan; decide +kernel

private theorem doneC1 : ∀ t : Fin 8, scan (8 + t.val) := by unfold scan; decide +kernel

private theorem doneC2 : ∀ t : Fin 8, scan (16 + t.val) := by unfold scan; decide +kernel

private theorem doneC3 : ∀ t : Fin 8, scan (24 + t.val) := by unfold scan; decide +kernel

private theorem doneC4 : ∀ t : Fin 8, scan (32 + t.val) := by unfold scan; decide +kernel

private theorem doneC5 : ∀ t : Fin 8, scan (40 + t.val) := by unfold scan; decide +kernel

private theorem doneC6 : ∀ t : Fin 8, scan (48 + t.val) := by unfold scan; decide +kernel

private theorem doneC7 : ∀ t : Fin 8, scan (56 + t.val) := by unfold scan; decide +kernel

private theorem doneC8 : ∀ t : Fin 8, scan (64 + t.val) := by unfold scan; decide +kernel

private theorem doneC9 : ∀ t : Fin 8, scan (72 + t.val) := by unfold scan; decide +kernel

private theorem doneC10 : ∀ t : Fin 8, scan (80 + t.val) := by unfold scan; decide +kernel

private theorem doneC11 : ∀ t : Fin 8, scan (88 + t.val) := by unfold scan; decide +kernel

private theorem doneC12 : ∀ t : Fin 8, scan (96 + t.val) := by unfold scan; decide +kernel

private theorem doneC13 : ∀ t : Fin 8, scan (104 + t.val) := by unfold scan; decide +kernel

private theorem doneC14 : ∀ t : Fin 8, scan (112 + t.val) := by unfold scan; decide +kernel

private theorem doneC15 : ∀ t : Fin 8, scan (120 + t.val) := by unfold scan; decide +kernel

private theorem doneC16 : ∀ t : Fin 8, scan (128 + t.val) := by unfold scan; decide +kernel

private theorem doneC17 : ∀ t : Fin 8, scan (136 + t.val) := by unfold scan; decide +kernel

private theorem doneC18 : ∀ t : Fin 8, scan (144 + t.val) := by unfold scan; decide +kernel

private theorem doneC19 : ∀ t : Fin 8, scan (152 + t.val) := by unfold scan; decide +kernel

private theorem doneC20 : ∀ t : Fin 8, scan (160 + t.val) := by unfold scan; decide +kernel

private theorem doneC21 : ∀ t : Fin 8, scan (168 + t.val) := by unfold scan; decide +kernel

private theorem doneC22 : ∀ t : Fin 8, scan (176 + t.val) := by unfold scan; decide +kernel

private theorem doneC23 : ∀ t : Fin 8, scan (184 + t.val) := by unfold scan; decide +kernel

private theorem doneC24 : ∀ t : Fin 8, scan (192 + t.val) := by unfold scan; decide +kernel

private theorem doneC25 : ∀ t : Fin 8, scan (200 + t.val) := by unfold scan; decide +kernel

private theorem doneC26 : ∀ t : Fin 8, scan (208 + t.val) := by unfold scan; decide +kernel

private theorem doneC27 : ∀ t : Fin 8, scan (216 + t.val) := by unfold scan; decide +kernel

private theorem doneC28 : ∀ t : Fin 8, scan (224 + t.val) := by unfold scan; decide +kernel

private theorem doneC29 : ∀ t : Fin 8, scan (232 + t.val) := by unfold scan; decide +kernel

private theorem doneC30 : ∀ t : Fin 8, scan (240 + t.val) := by unfold scan; decide +kernel

private theorem doneC31 : ∀ t : Fin 8, scan (248 + t.val) := by unfold scan; decide +kernel

private theorem doneC32 : ∀ t : Fin 8, scan (256 + t.val) := by unfold scan; decide +kernel

private theorem doneC33 : ∀ t : Fin 8, scan (264 + t.val) := by unfold scan; decide +kernel

private theorem doneC34 : ∀ t : Fin 8, scan (272 + t.val) := by unfold scan; decide +kernel

private theorem doneC35 : ∀ t : Fin 8, scan (280 + t.val) := by unfold scan; decide +kernel

private theorem doneC36 : ∀ t : Fin 8, scan (288 + t.val) := by unfold scan; decide +kernel

private theorem doneC37 : ∀ t : Fin 8, scan (296 + t.val) := by unfold scan; decide +kernel

private theorem doneC38 : ∀ t : Fin 8, scan (304 + t.val) := by unfold scan; decide +kernel

private theorem doneC39 : ∀ t : Fin 8, scan (312 + t.val) := by unfold scan; decide +kernel

private theorem doneC40 : ∀ t : Fin 8, scan (320 + t.val) := by unfold scan; decide +kernel

private theorem doneC41 : ∀ t : Fin 8, scan (328 + t.val) := by unfold scan; decide +kernel

private theorem doneC42 : ∀ t : Fin 8, scan (336 + t.val) := by unfold scan; decide +kernel

private theorem doneC43 : ∀ t : Fin 8, scan (344 + t.val) := by unfold scan; decide +kernel

private theorem doneC44 : ∀ t : Fin 8, scan (352 + t.val) := by unfold scan; decide +kernel

private theorem doneC45 : ∀ t : Fin 8, scan (360 + t.val) := by unfold scan; decide +kernel

private theorem doneC46 : ∀ t : Fin 8, scan (368 + t.val) := by unfold scan; decide +kernel

private theorem doneC47 : ∀ t : Fin 8, scan (376 + t.val) := by unfold scan; decide +kernel

private theorem doneC48 : ∀ t : Fin 8, scan (384 + t.val) := by unfold scan; decide +kernel

private theorem doneC49 : ∀ t : Fin 8, scan (392 + t.val) := by unfold scan; decide +kernel

private theorem doneC50 : ∀ t : Fin 7, scan (400 + t.val) := by unfold scan; decide +kernel

private theorem done (n : ℕ) (hn : n ≤ 406) : scan n := by
  by_cases high : 400 ≤ n
  · let t : Fin 7 := ⟨n - 400, by omega⟩; have e : 400 + t.val = n := by dsimp [t]; omega
    exact e ▸ doneC50 t
  let b : Fin 50 := ⟨n / 8, by omega⟩; let t : Fin 8 := Fin.ofNat 8 n;
  have h : ∀ b : Fin 50, scan (8 * b.val + t.val) := by
    intro b; fin_cases b
    · exact doneC0 t
    · exact doneC1 t
    · exact doneC2 t
    · exact doneC3 t
    · exact doneC4 t
    · exact doneC5 t
    · exact doneC6 t
    · exact doneC7 t
    · exact doneC8 t
    · exact doneC9 t
    · exact doneC10 t
    · exact doneC11 t
    · exact doneC12 t
    · exact doneC13 t
    · exact doneC14 t
    · exact doneC15 t
    · exact doneC16 t
    · exact doneC17 t
    · exact doneC18 t
    · exact doneC19 t
    · exact doneC20 t
    · exact doneC21 t
    · exact doneC22 t
    · exact doneC23 t
    · exact doneC24 t
    · exact doneC25 t
    · exact doneC26 t
    · exact doneC27 t
    · exact doneC28 t
    · exact doneC29 t
    · exact doneC30 t
    · exact doneC31 t
    · exact doneC32 t
    · exact doneC33 t
    · exact doneC34 t
    · exact doneC35 t
    · exact doneC36 t
    · exact doneC37 t
    · exact doneC38 t
    · exact doneC39 t
    · exact doneC40 t
    · exact doneC41 t
    · exact doneC42 t
    · exact doneC43 t
    · exact doneC44 t
    · exact doneC45 t
    · exact doneC46 t
    · exact doneC47 t
    · exact doneC48 t
    · exact doneC49 t
  have e : 8 * b.val + t.val = n := by change 8 * (n / 8) + n % 8 = n; omega
  exact e ▸ h b

private theorem allG (x p y q z r : ℕ) : good x p y q z r ↔ (x, p, y, q, z, r) ∈ hit := by
  constructor
  · rintro ⟨hx, hy, hz, hp, hq, hr, ord, eq, lim, gd, sig⟩
    obtain ⟨i, _, a⟩ :=
      mem_image.mp ((present _).mpr (show rep (x ^ p, x, p) from ⟨hx, hp, rfl, by omega⟩))
    obtain ⟨j, _, b⟩ :=
      mem_image.mp ((present _).mpr (show rep (y ^ q, y, q) from ⟨hy, hq, rfl, by omega⟩))
    obtain ⟨l, _, c⟩ :=
      mem_image.mp ((present _).mpr (show rep (z ^ r, z, r) from ⟨hz, hr, rfl, lim⟩))
    have t := done i.val (by
    omega); unfold scan at t; have t := t j
    have ei : Fin.ofNat 407 i.val = i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
    rw [ei] at t
    have t := passOK i j t; unfold test at t; rw [a, b] at t; dsimp only at t;
    have inc := member l; rw [c] at inc; dsimp only at inc; rw [← eq] at inc;
    have v := t ord (by omega) l inc; rw [c] at v; exact v eq.symm gd sig
  · intro h;
    have d : ∀ v ∈ hit, good v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 := by
      unfold good; decide +kernel
    exact d _ h

private theorem rangeEq : (Icc 1 100000).filter (fun a ↦ a ∈ value) = value := by
  ext a; simp only [mem_filter]; constructor
  · exact And.right
  · intro h; obtain ⟨v, hv, rfl⟩ := mem_image.mp h;
    obtain ⟨xb, eb, eq, le⟩ := (present _).mp hv;
    exact ⟨mem_Icc.mpr ⟨by rw [eq]; exact Nat.one_le_pow _ _ (by omega), le⟩, h⟩

open Classical in
/-- **All hyperbolic coprime power sums through one hundred thousand**

Require $X^p\le Y^q$, $X^p+Y^q=Z^r\le100000$, $\gcd(X,Y)=1$, all three bases and
exponents at least two, and $1/p+1/q+1/r < 1$. The only possibilities, including the
exponents, are $2^5+7^2=3^4$, $2^7+17^3=71^2$, $13^2+7^3=2^9$, and $3^5+11^4=122^2$.
There are 366 distinct eligible power values up to the bound before imposing the sum
condition. Different representations of one value are not identified in the classification.

Source: Andrew Granville, [The latest on Catalan’s conjecture](https://dms.umontreal.ca/~andrew/PDF/catalan.pdf#page=4),
undated preprint on the author's Université de Montréal page (no date stated), equation (3)
on p. 3 and the examples at the top of p. 4. The identities occur in the preprint; the
exhaustive classification at the stated height is derived here. -/
public theorem all_hyperbolic_coprime_power_sums_through_one_hundred_thousand :
    let hit : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      {(2, 5, 7, 2, 3, 4), (2, 7, 17, 3, 71, 2), (13, 2, 7, 3, 2, 9), (3, 5, 11, 4, 122, 2)}
    let good (x p y q z r : ℕ) : Prop :=
      2 ≤ x ∧
        2 ≤ y ∧
          2 ≤ z ∧
            2 ≤ p ∧
              2 ≤ q ∧
                2 ≤ r ∧
                  x ^ p ≤ y ^ q ∧
                    x ^ p + y ^ q = z ^ r ∧
                      z ^ r ≤ 100000 ∧ Nat.gcd x y = 1 ∧ p * q + p * r + q * r < p * q * r
    (∀ x p y q z r : ℕ, good x p y q z r ↔ (x, p, y, q, z, r) ∈ hit) ∧
      ((Icc 1 100000).filter (fun a ↦ ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ a = b ^ e)).card = 366 := by
  intro hit good
  refine ⟨allG, ?_⟩
  have eq : ((Icc 1 100000).filter (fun a ↦ ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ a = b ^ e)) = value := by
    rw [← rangeEq]; ext a; simp only [mem_filter, mem_Icc]; apply and_congr_right; intro ha;
    constructor
    · rintro ⟨b, e, hb, he, eq⟩;
      exact mem_image.mpr ⟨(a, b, e), (present _).mpr ⟨hb, he, eq, ha.2⟩, rfl⟩
    · intro h; obtain ⟨v, hv, rfl⟩ := mem_image.mp h;
      obtain ⟨hb, he, eq, _⟩ := (present _).mp hv; exact ⟨_, _, hb, he, eq⟩
  rw [eq]; exact (by decide +kernel : value.card = 366)

end MetaMathlibExt
