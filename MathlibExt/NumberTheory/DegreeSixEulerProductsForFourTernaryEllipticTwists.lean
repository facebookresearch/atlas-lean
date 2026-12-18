/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Four incomplete local Euler products of elliptic curves
-/
namespace FiniteTernaryEulerProducts
open Finset Polynomial
private abbrev K :=
  ZMod 3

private instance inst3 : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

private abbrev I :=
  Fin 5

private def e (i : I) : ℕ :=
  i.val + 2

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
  #[0, 1, 3, 7, 8, 2, 6, 5, 4]

private def digLens0 : Array (Array ℕ) :=
  #[dig0x0]

private def dig1x0 : Array ℕ :=
  #[0, 1, 3, 9, 11, 17, 8, 24, 10, 14, 26, 16, 5, 15, 2, 6, 18, 19, 22, 4, 12, 20, 25, 13,
    23, 7, 21]

private def digLens1 : Array (Array ℕ) :=
  #[dig1x0]

private def dig2x0 : Array ℕ :=
  #[0, 1, 3, 9, 27, 7, 21, 63, 32, 13, 39, 43, 46, 55, 8, 24, 72, 59, 11, 33, 25, 75, 68,
    38, 31, 10, 30, 16, 48, 70, 53, 76]

private def dig2x32 : Array ℕ :=
  #[71, 47, 58, 17, 51, 79, 80, 74, 56, 2, 6, 18, 54, 5, 15, 45, 61, 26, 78, 77, 65, 29,
    4, 12, 36, 34, 19, 57, 14, 42, 52, 73]

private def dig2x64 : Array ℕ :=
  #[62, 20, 60, 23, 69, 50, 67, 44, 49, 64, 35, 22, 66, 41, 40, 37, 28]

private def digLens2 : Array (Array ℕ) :=
  #[dig2x0, dig2x32, dig2x64]

private def dig3x0 : Array ℕ :=
  #[0, 1, 3, 9, 27, 81, 83, 89, 107, 161, 80, 240, 154, 59, 177, 208, 58, 174, 199, 31,
    93, 119, 197, 25, 75, 225, 109, 167, 178, 211, 67, 201]

private def dig3x32 : Array ℕ :=
  #[37, 111, 173, 196, 22, 66, 198, 28, 84, 92, 116, 188, 241, 157, 68, 204, 46, 138, 11,
    33, 99, 137, 8, 24, 72, 216, 82, 86, 98, 134, 242, 160]

private def dig3x64 : Array ℕ :=
  #[77, 231, 127, 221, 97, 131, 233, 133, 239, 151, 50, 150, 47, 141, 20, 60, 180, 217,
    85, 95, 125, 215, 79, 237, 145, 32, 96, 128, 224, 106, 158, 71]

private def dig3x96 : Array ℕ :=
  #[213, 73, 219, 91, 113, 179, 214, 76, 228, 118, 194, 16, 48, 144, 29, 87, 101, 143, 26,
    78, 234, 136, 5, 15, 45, 135, 2, 6, 18, 54, 162, 163]

private def dig3x128 : Array ℕ :=
  #[166, 175, 202, 40, 120, 200, 34, 102, 146, 35, 105, 155, 62, 186, 235, 139, 14, 42,
    126, 218, 88, 104, 152, 53, 159, 74, 222, 100, 140, 17, 51, 153]

private def dig3x160 : Array ℕ :=
  #[56, 168, 181, 220, 94, 122, 206, 52, 156, 65, 195, 19, 57, 171, 190, 4, 12, 36, 108,
    164, 169, 184, 229, 121, 203, 43, 129, 227, 115, 185, 232, 130]

private def dig3x192 : Array ℕ :=
  #[230, 124, 212, 70, 210, 64, 192, 10, 30, 90, 110, 170, 187, 238, 148, 41, 123, 209,
    61, 183, 226, 112, 176, 205, 49, 147, 38, 114, 182, 223, 103, 149]

private def dig3x224 : Array ℕ :=
  #[44, 132, 236, 142, 23, 69, 207, 55, 165, 172, 193, 13, 39, 117, 191, 7, 21, 63, 189]

private def digLens3 : Array (Array ℕ) :=
  #[dig3x0, dig3x32, dig3x64, dig3x96, dig3x128, dig3x160, dig3x192, dig3x224]

private def dig4x0 : Array ℕ :=
  #[0, 1, 3, 9, 27, 81, 243, 637, 638, 632, 641, 587, 668, 182, 546, 365, 184, 552, 383,
    76, 228, 684, 77, 231, 693, 23, 69, 207, 621, 617, 488, 452]

private def dig4x32 : Array ℕ :=
  #[445, 424, 361, 172, 516, 275, 724, 89, 267, 601, 530, 308, 499, 467, 301, 559, 350,
    112, 336, 106, 318, 538, 260, 571, 683, 38, 114, 342, 124, 372, 214, 642]

private def dig4x64 : Array ℕ :=
  #[572, 677, 47, 141, 423, 367, 163, 489, 437, 481, 289, 685, 80, 240, 720, 104, 312,
    493, 449, 409, 397, 37, 111, 333, 97, 291, 700, 17, 51, 153, 459, 313]

private def dig4x96 : Array ℕ :=
  #[487, 458, 436, 478, 280, 658, 242, 726, 95, 285, 655, 206, 618, 500, 461, 310, 505,
    431, 355, 235, 705, 113, 339, 88, 264, 619, 503, 470, 256, 586, 674, 173]

private def dig4x128 : Array ℕ :=
  #[519, 284, 670, 170, 510, 419, 346, 127, 381, 79, 237, 711, 158, 474, 250, 622, 620,
    497, 479, 283, 667, 188, 564, 338, 103, 309, 511, 422, 328, 154, 462, 322]

private def dig4x160 : Array ℕ :=
  #[514, 296, 679, 35, 105, 315, 529, 314, 490, 440, 463, 316, 523, 323, 517, 278, 706,
    116, 348, 115, 345, 133, 399, 52, 156, 468, 259, 568, 701, 11, 33, 99]

private def dig4x192 : Array ℕ :=
  #[297, 556, 395, 4, 12, 36, 108, 324, 151, 453, 457, 433, 469, 253, 577, 728, 92, 276,
    709, 125, 375, 196, 588, 653, 191, 573, 689, 56, 168, 504, 428, 373]

private def dig4x224 : Array ℕ :=
  #[208, 624, 599, 515, 290, 688, 62, 186, 558, 347, 130, 390, 25, 75, 225, 675, 50, 150,
    450, 448, 406, 388, 10, 30, 90, 270, 718, 152, 456, 439, 460, 307]

private def dig4x256 : Array ℕ :=
  #[496, 485, 274, 721, 107, 321, 520, 287, 652, 197, 591, 662, 218, 654, 203, 609, 554,
    380, 67, 201, 603, 563, 326, 148, 444, 430, 352, 226, 678, 32, 96, 288]

private def dig4x288 : Array ℕ :=
  #[691, 71, 213, 639, 590, 650, 209, 627, 608, 542, 371, 202, 606, 545, 353, 229, 687,
    59, 177, 531, 266, 616, 494, 443, 418, 343, 118, 354, 241, 723, 86, 258]

private def dig4x320 : Array ℕ :=
  #[574, 692, 65, 195, 585, 671, 164, 492, 446, 427, 370, 199, 597, 518, 272, 715, 143,
    429, 358, 217, 651, 194, 582, 716, 137, 411, 385, 55, 165, 495, 482, 292]

private def dig4x352 : Array ℕ :=
  #[694, 26, 78, 234, 702, 131, 393, 7, 21, 63, 189, 567, 698, 2, 6, 18, 54, 162, 486,
    455, 454, 451, 442, 415, 334, 91, 273, 727, 98, 294, 682, 44]

private def dig4x384 : Array ℕ :=
  #[132, 396, 43, 129, 387, 16, 48, 144, 432, 475, 244, 631, 647, 578, 722, 101, 303, 547,
    368, 166, 498, 464, 319, 532, 269, 598, 521, 281, 661, 224, 672, 176]

private def dig4x416 : Array ℕ :=
  #[528, 311, 508, 413, 382, 73, 219, 657, 239, 717, 149, 447, 412, 379, 64, 192, 576,
    725, 83, 249, 628, 611, 551, 398, 40, 120, 360, 178, 534, 248, 643, 575]

private def dig4x448 : Array ℕ :=
  #[686, 74, 222, 666, 185, 555, 392, 22, 66, 198, 594, 536, 245, 634, 629, 605, 560, 344,
    121, 363, 187, 561, 329, 157, 471, 268, 595, 539, 254, 580, 710, 119]

private def dig4x480 : Array ℕ :=
  #[357, 223, 669, 167, 501, 473, 265, 613, 512, 416, 337, 100, 300, 565, 341, 85, 255,
    592, 665, 227, 681, 41, 123, 369, 205, 615, 491, 434, 472, 262, 604, 566]

private def dig4x512 : Array ℕ :=
  #[335, 94, 282, 673, 179, 537, 257, 589, 656, 200, 600, 527, 299, 553, 386, 58, 174,
    522, 320, 535, 251, 625, 602, 524, 317, 526, 305, 544, 359, 220, 660, 221]

private def dig4x544 : Array ℕ :=
  #[663, 230, 690, 68, 204, 612, 509, 407, 391, 19, 57, 171, 513, 293, 697, 8, 24, 72,
    216, 648, 212, 636, 635, 623, 614, 506, 425, 364, 181, 543, 356, 238]

private def dig4x576 : Array ℕ :=
  #[714, 140, 420, 331, 136, 408, 403, 28, 84, 252, 583, 719, 146, 438, 466, 298, 550,
    404, 31, 93, 279, 664, 233, 699, 14, 42, 126, 378, 70, 210, 630, 644]

private def dig4x608 : Array ℕ :=
  #[569, 695, 20, 60, 180, 540, 374, 211, 633, 626, 596, 533, 263, 607, 548, 362, 175,
    525, 302, 562, 332, 139, 417, 349, 109, 327, 160, 480, 295, 676, 53, 159]

private def dig4x640 : Array ℕ :=
  #[477, 286, 649, 215, 645, 581, 704, 128, 384, 61, 183, 549, 401, 49, 147, 441, 421,
    325, 145, 435, 484, 271, 712, 161, 483, 277, 703, 134, 402, 34, 102, 306]

private def dig4x672 : Array ℕ :=
  #[502, 476, 247, 640, 593, 659, 236, 708, 122, 366, 169, 507, 410, 400, 46, 138, 414,
    340, 82, 246, 646, 584, 713, 155, 465, 304, 541, 377, 193, 579, 707, 110]

private def dig4x704 : Array ℕ :=
  #[330, 142, 426, 376, 190, 570, 680, 29, 87, 261, 610, 557, 389, 13, 39, 117, 351, 232,
    696, 5, 15, 45, 135, 405, 394]

private def digLens4 : Array (Array ℕ) :=
  #[dig4x0, dig4x32, dig4x64, dig4x96, dig4x128, dig4x160, dig4x192, dig4x224, dig4x256,
    dig4x288, dig4x320, dig4x352, dig4x384, dig4x416, dig4x448, dig4x480, dig4x512,
    dig4x544, dig4x576, dig4x608, dig4x640, dig4x672, dig4x704]

private def digT (i : I) (v : ℕ) : ℕ :=
  grid (![digLens0, digLens1, digLens2, digLens3, digLens4] i) v

private def log0x0 : Array ℕ :=
  #[0, 1, 5, 2, 8, 7, 6, 3, 4]

private def logLens0 : Array (Array ℕ) :=
  #[log0x0]

private def log1x0 : Array ℕ :=
  #[0, 1, 14, 2, 19, 12, 15, 25, 6, 3, 8, 4, 20, 23, 9, 13, 11, 5, 16, 17, 21, 26, 18, 24,
    7, 22, 10]

private def logLens1 : Array (Array ℕ) :=
  #[log1x0]

private def log2x0 : Array ℕ :=
  #[0, 1, 41, 2, 54, 45, 42, 5, 14, 3, 25, 18, 55, 9, 60, 46, 27, 35, 43, 58, 65, 6, 75,
    67, 15, 20, 49, 4, 80, 53, 26, 24]

private def log2x32 : Array ℕ :=
  #[8, 19, 57, 74, 56, 79, 23, 10, 78, 77, 61, 11, 71, 47, 12, 33, 28, 72, 69, 36, 62, 30,
    44, 13, 40, 59, 34, 17, 66, 48, 64, 7]

private def log2x64 : Array ℕ :=
  #[73, 52, 76, 70, 22, 68, 29, 32, 16, 63, 39, 21, 31, 51, 50, 37, 38]

private def logLens2 : Array (Array ℕ) :=
  #[log2x0, log2x32, log2x64]

private def log3x0 : Array ℕ :=
  #[0, 1, 122, 2, 175, 118, 123, 239, 54, 3, 199, 50, 176, 235, 144, 119, 107, 157, 124,
    171, 78, 240, 36, 228, 55, 23, 114, 4, 39, 110, 200, 19]

private def log3x32 : Array ℕ :=
  #[89, 51, 134, 137, 177, 32, 218, 236, 131, 207, 145, 185, 224, 120, 48, 76, 108, 216,
    74, 158, 167, 151, 125, 231, 160, 172, 16, 13, 79, 210, 140, 241]

private def log3x64 : Array ℕ :=
  #[197, 169, 37, 30, 46, 229, 195, 95, 56, 97, 153, 24, 103, 64, 115, 86, 10, 5, 58, 6,
    40, 82, 59, 111, 148, 7, 201, 99, 41, 20, 164, 83]

private def log3x96 : Array ℕ :=
  #[90, 68, 60, 52, 155, 112, 135, 222, 149, 138, 93, 8, 178, 26, 202, 33, 213, 100, 219,
    188, 42, 237, 105, 21, 132, 183, 165, 208, 193, 84, 146, 66]

private def log3x128 : Array ℕ :=
  #[91, 186, 191, 69, 225, 71, 61, 121, 117, 53, 49, 143, 156, 77, 227, 113, 109, 88, 136,
    217, 206, 223, 75, 73, 150, 159, 12, 139, 168, 45, 94, 152]

private def log3x160 : Array ℕ :=
  #[63, 9, 126, 127, 179, 232, 128, 27, 161, 180, 203, 173, 233, 34, 17, 129, 214, 14, 28,
    101, 80, 162, 220, 211, 181, 189, 141, 204, 43, 242, 174, 238]

private def log3x192 : Array ℕ :=
  #[198, 234, 106, 170, 35, 22, 38, 18, 133, 31, 130, 184, 47, 215, 166, 230, 15, 209,
    196, 29, 194, 96, 102, 85, 57, 81, 147, 98, 163, 67, 154, 221]

private def log3x224 : Array ℕ :=
  #[92, 25, 212, 187, 104, 182, 192, 65, 190, 70, 116, 142, 226, 87, 205, 72, 11, 44, 62]

private def logLens3 : Array (Array ℕ) :=
  #[log3x0, log3x32, log3x64, log3x96, log3x128, log3x160, log3x192, log3x224]

private def log4x0 : Array ℕ :=
  #[0, 1, 365, 2, 195, 723, 366, 359, 559, 3, 246, 189, 196, 717, 600, 724, 389, 91, 367,
    553, 610, 360, 455, 25, 560, 236, 353, 4, 583, 711, 247, 594]

private def log4x32 : Array ℕ :=
  #[285, 190, 669, 163, 197, 85, 57, 718, 440, 501, 601, 386, 383, 725, 686, 66, 390, 653,
    240, 92, 183, 638, 368, 347, 219, 554, 527, 305, 611, 649, 230, 361]

private def log4x64 : Array ℕ :=
  #[430, 322, 456, 274, 547, 26, 604, 289, 561, 421, 449, 237, 19, 22, 354, 137, 76, 5,
    690, 434, 584, 495, 318, 712, 119, 39, 248, 377, 208, 595, 513, 104]

private def log4x96 : Array ℕ :=
  #[286, 88, 380, 191, 491, 399, 670, 152, 79, 164, 51, 260, 198, 632, 703, 86, 49, 117,
    58, 179, 177, 719, 314, 479, 441, 466, 680, 502, 60, 211, 602, 135]

private def log4x128 : Array ℕ :=
  #[647, 387, 234, 357, 384, 181, 667, 726, 580, 344, 687, 629, 577, 67, 705, 336, 391,
    658, 588, 654, 279, 426, 241, 200, 251, 93, 157, 695, 184, 471, 140, 639]

private def log4x160 : Array ℕ :=
  #[634, 663, 369, 70, 326, 348, 403, 483, 220, 682, 131, 555, 35, 127, 528, 624, 415,
    306, 443, 516, 612, 572, 13, 650, 16, 452, 231, 468, 149, 362, 708, 216]

private def log4x192 : Array ℕ :=
  #[431, 700, 341, 323, 213, 265, 457, 331, 521, 275, 299, 270, 548, 504, 107, 27, 224,
    294, 605, 615, 564, 290, 62, 643, 562, 339, 268, 422, 541, 543, 450, 481]

private def log4x224 : Array ℕ :=
  #[413, 238, 283, 499, 20, 303, 545, 23, 721, 598, 355, 115, 678, 138, 575, 424, 77, 316,
    102, 6, 394, 460, 691, 674, 445, 435, 142, 532, 585, 205, 476, 496]

private def log4x256 : Array ℕ :=
  #[124, 518, 319, 186, 54, 713, 509, 620, 120, 486, 308, 40, 473, 408, 249, 661, 334,
    378, 258, 37, 209, 665, 175, 596, 100, 411, 514, 147, 129, 105, 641, 263]

private def log4x288 : Array ℕ :=
  #[287, 74, 228, 89, 351, 557, 381, 636, 161, 192, 591, 524, 492, 46, 626, 400, 697, 538,
    671, 255, 43, 153, 111, 417, 80, 95, 167, 165, 171, 536, 52, 406]

private def log4x320 : Array ℕ :=
  #[530, 261, 159, 173, 199, 657, 278, 633, 156, 470, 704, 579, 628, 87, 376, 512, 50,
    490, 151, 118, 689, 494, 59, 313, 465, 180, 134, 233, 178, 631, 48, 720]

private def log4x352 : Array ℕ :=
  #[282, 302, 315, 114, 574, 480, 338, 540, 442, 34, 623, 467, 571, 15, 681, 69, 402, 503,
    330, 298, 61, 223, 614, 212, 707, 699, 603, 429, 273, 136, 420, 18]

private def log4x384 : Array ℕ :=
  #[648, 346, 526, 388, 245, 716, 235, 552, 454, 358, 728, 194, 385, 84, 439, 182, 685,
    652, 668, 582, 593, 727, 244, 551, 581, 83, 684, 345, 428, 419, 688, 375]

private def log4x416 : Array ℕ :=
  #[489, 630, 312, 133, 578, 656, 155, 68, 33, 570, 706, 329, 222, 337, 281, 113, 392,
    203, 507, 659, 98, 72, 589, 253, 169, 655, 374, 311, 280, 32, 328, 427]

private def log4x448 : Array ℕ :=
  #[243, 82, 242, 373, 31, 201, 372, 371, 252, 202, 97, 94, 254, 110, 158, 170, 405, 696,
    590, 45, 185, 204, 123, 472, 508, 485, 141, 393, 673, 640, 99, 146]

private def log4x480 : Array ℕ :=
  #[635, 73, 350, 664, 660, 257, 370, 96, 30, 71, 168, 506, 327, 81, 310, 349, 256, 145,
    404, 44, 109, 484, 672, 122, 221, 112, 569, 683, 418, 550, 132, 154]

private def log4x512 : Array ℕ :=
  #[488, 556, 160, 227, 36, 174, 333, 128, 262, 410, 529, 172, 535, 625, 537, 523, 416,
    166, 42, 307, 407, 619, 444, 531, 459, 517, 53, 475, 613, 698, 297, 573]

private def log4x544 : Array ℕ :=
  #[539, 301, 14, 401, 622, 651, 592, 438, 17, 525, 272, 453, 193, 715, 232, 47, 464, 469,
    627, 277, 150, 493, 511, 363, 187, 608, 709, 55, 64, 217, 320, 447]

private def log4x576 : Array ℕ :=
  #[432, 206, 397, 701, 477, 645, 342, 586, 693, 324, 125, 11, 214, 519, 292, 266, 497,
    676, 458, 474, 618, 332, 409, 226, 522, 41, 534, 276, 510, 463, 300, 621]

private def log4x608 : Array ℕ :=
  #[296, 271, 714, 437, 549, 487, 568, 505, 309, 29, 108, 121, 144, 28, 143, 567, 225,
    533, 617, 295, 436, 462, 606, 395, 9, 616, 461, 566, 565, 7, 8, 291]

private def log4x640 : Array ℕ :=
  #[675, 10, 63, 446, 607, 644, 692, 396, 563, 642, 293, 340, 264, 215, 269, 106, 520,
    423, 101, 677, 542, 412, 267, 544, 597, 498, 451, 148, 12, 482, 130, 325]

private def log4x672 : Array ℕ :=
  #[414, 515, 126, 239, 637, 65, 284, 162, 710, 500, 382, 56, 21, 75, 448, 304, 229, 218,
    546, 288, 321, 24, 352, 609, 722, 558, 364, 599, 90, 188, 356, 666]

private def log4x704 : Array ℕ :=
  #[646, 116, 176, 702, 679, 210, 478, 139, 662, 694, 576, 335, 343, 425, 250, 587, 78,
    259, 398, 317, 38, 433, 103, 379, 207]

private def logLens4 : Array (Array ℕ) :=
  #[log4x0, log4x32, log4x64, log4x96, log4x128, log4x160, log4x192, log4x224, log4x256,
    log4x288, log4x320, log4x352, log4x384, log4x416, log4x448, log4x480, log4x512,
    log4x544, log4x576, log4x608, log4x640, log4x672, log4x704]

private def logT (i : I) (v : ℕ) : ℕ :=
  grid (![logLens0, logLens1, logLens2, logLens3, logLens4] i) v

private def zech0x0 : Array ℕ :=
  #[5, 8, 4, 6, 0, 3, 2, 7]

private def zechLens0 : Array (Array ℕ) :=
  #[zech0x0]

private def zech1x0 : Array ℕ :=
  #[14, 19, 8, 3, 13, 15, 22, 4, 20, 7, 5, 2, 11, 0, 25, 17, 21, 24, 12, 23, 16, 10, 9,
    26, 6, 18]

private def zechLens1 : Array (Array ℕ) :=
  #[zech1x0]

private def zech2x0 : Array ℕ :=
  #[41, 54, 25, 80, 14, 75, 73, 26, 60, 78, 71, 33, 40, 42, 20, 63, 59, 3, 57, 49, 31, 76,
    56, 8, 18, 24, 35, 72, 32, 36, 51, 68]

private def zech2x32 : Array ℕ :=
  #[47, 17, 46, 62, 38, 50, 16, 44, 0, 5, 58, 13, 2, 27, 12, 64, 15, 37, 21, 7, 4, 45, 9,
    79, 74, 65, 34, 55, 11, 30, 39, 66]

private def zech2x64 : Array ℕ :=
  #[43, 48, 6, 29, 28, 22, 61, 69, 52, 19, 67, 70, 10, 77, 23, 53]

private def zechLens2 : Array (Array ℕ) :=
  #[zech2x0, zech2x32, zech2x64]

private def zech3x0 : Array ℕ :=
  #[122, 175, 199, 39, 58, 5, 111, 138, 152, 115, 44, 139, 172, 28, 209, 13, 129, 133, 89,
    164, 237, 170, 114, 103, 212, 202, 232, 101, 194, 46, 130, 218]

private def zech3x32 : Array ℕ :=
  #[213, 173, 22, 228, 30, 18, 110, 82, 201, 219, 141, 62, 94, 37, 215, 76, 143, 3, 134,
    155, 121, 123, 23, 97, 81, 6, 40, 90, 225, 11, 9, 24]

private def zech3x64 : Array ℕ :=
  #[190, 91, 98, 60, 186, 65, 61, 87, 150, 108, 73, 120, 227, 124, 210, 162, 147, 59, 20,
    208, 96, 10, 205, 136, 200, 68, 146, 154, 8, 168, 229, 102]

private def zech3x96 : Array ℕ :=
  #[153, 163, 41, 33, 14, 85, 64, 182, 21, 198, 157, 216, 88, 4, 148, 52, 77, 55, 86, 142,
    53, 2, 107, 48, 117, 0, 239, 171, 231, 127, 179, 27]

private def zech3x128 : Array ℕ :=
  #[214, 184, 207, 183, 38, 137, 222, 109, 51, 93, 159, 79, 204, 226, 156, 176, 185, 66,
    57, 7, 135, 75, 158, 63, 56, 221, 112, 49, 119, 167, 12, 125]

private def zech3x160 : Array ℕ :=
  #[180, 220, 67, 83, 132, 47, 151, 45, 241, 35, 78, 16, 233, 238, 118, 235, 32, 26, 126,
    203, 189, 192, 165, 31, 224, 191, 25, 42, 211, 70, 69, 104]

private def zech3x192 : Array ℕ :=
  #[84, 196, 95, 29, 169, 234, 50, 19, 99, 178, 161, 43, 72, 223, 236, 193, 230, 140, 181,
    187, 100, 17, 166, 74, 206, 177, 188, 80, 92, 149, 217, 145]

private def zech3x224 : Array ℕ :=
  #[71, 116, 113, 240, 195, 15, 160, 128, 34, 106, 144, 131, 105, 242, 54, 36, 197, 174]

private def zechLens3 : Array (Array ℕ) :=
  #[zech3x0, zech3x32, zech3x64, zech3x96, zech3x128, zech3x160, zech3x192, zech3x224]

private def zech4x0 : Array ℕ :=
  #[365, 195, 246, 583, 690, 394, 8, 565, 606, 291, 324, 451, 612, 401, 467, 452, 525,
    136, 22, 303, 75, 237, 721, 352, 360, 604, 224, 143, 505, 370, 242, 328]

private def zech4x32 : Array ℕ :=
  #[570, 623, 127, 174, 378, 433, 712, 473, 534, 416, 671, 109, 696, 626, 464, 178, 117,
    490, 260, 406, 475, 319, 64, 500, 197, 179, 313, 211, 223, 643, 446, 709]

private def zech4x64 : Array ℕ :=
  #[239, 725, 705, 33, 402, 326, 168, 659, 350, 228, 448, 354, 316, 259, 670, 95, 310,
    427, 684, 439, 57, 49, 376, 380, 351, 188, 724, 183, 157, 254, 167, 30]

private def zech4x96 : Array ℕ :=
  #[252, 72, 146, 411, 677, 77, 379, 595, 641, 520, 548, 121, 404, 94, 417, 569, 337, 574,
    678, 176, 86, 689, 39, 486, 144, 484, 185, 518, 11, 414, 555, 262]

private def zech4x128 : Array ℕ :=
  #[514, 325, 220, 154, 630, 233, 647, 420, 76, 575, 662, 184, 393, 532, 567, 108, 349,
    640, 129, 12, 231, 493, 50, 79, 111, 488, 578, 470, 695, 170, 173, 227]

private def zech4x160 : Array ℕ :=
  #[381, 710, 190, 51, 171, 42, 80, 506, 589, 405, 536, 535, 261, 333, 209, 702, 58, 631,
    177, 134, 667, 685, 638, 471, 204, 54, 608, 599, 3, 669, 491, 591]

private def zech4x192 : Array ℕ :=
  #[715, 358, 723, 717, 85, 632, 657, 251, 372, 97, 507, 123, 476, 397, 103, 248, 665,
    478, 502, 707, 265, 519, 340, 362, 320, 304, 368, 682, 112, 706, 614, 294]

private def zech4x224 : Array ℕ :=
  #[533, 332, 556, 287, 218, 611, 468, 47, 180, 357, 552, 353, 19, 283, 637, 390, 200,
    373, 82, 551, 716, 189, 594, 377, 661, 587, 241, 202, 169, 110, 43, 145]

private def zech4x256 : Array ℕ :=
  #[664, 37, 398, 164, 159, 410, 105, 215, 323, 497, 542, 562, 106, 275, 714, 17, 603,
    547, 299, 510, 469, 199, 426, 32, 113, 302, 499, 162, 247, 88, 74, 321]

private def zech4x288 : Array ℕ :=
  #[26, 62, 675, 214, 563, 27, 436, 300, 613, 503, 270, 621, 573, 720, 545, 229, 554, 443,
    407, 120, 29, 327, 655, 133, 465, 479, 114, 102, 38, 584, 186, 447]

private def zech4x320 : Array ℕ :=
  #[546, 361, 213, 125, 482, 369, 81, 280, 222, 298, 521, 409, 36, 249, 343, 67, 281, 540,
    268, 264, 431, 586, 576, 726, 428, 526, 219, 403, 256, 635, 557, 609]

private def zech4x352 : Array ℕ :=
  #[560, 137, 115, 666, 387, 728, 559, 455, 430, 708, 187, 722, 0, 359, 553, 347, 70, 96,
    201, 371, 31, 311, 489, 512, 208, 258, 207, 286, 636, 56, 601, 181]

private def zech4x384 : Array ℕ :=
  #[84, 383, 234, 245, 91, 653, 658, 203, 673, 460, 9, 644, 432, 78, 191, 697, 622, 681,
    483, 44, 158, 530, 619, 40, 226, 128, 596, 267, 450, 515, 528, 166]

private def zech4x416 : Array ℕ :=
  #[153, 550, 345, 18, 449, 541, 101, 138, 250, 654, 243, 419, 273, 322, 700, 206, 317, 5,
    142, 462, 271, 651, 385, 501, 466, 34, 516, 531, 691, 607, 217, 21]

private def zech4x448 : Array ℕ :=
  #[561, 481, 148, 650, 193, 235, 25, 274, 331, 474, 444, 6, 566, 295, 276, 232, 59, 680,
    571, 149, 627, 633, 140, 508, 408, 618, 517, 585, 645, 679, 719, 338]

private def zech4x480 : Array ℕ :=
  #[413, 130, 348, 672, 472, 308, 568, 132, 688, 151, 399, 46, 511, 118, 318, 124, 676,
    544, 238, 382, 718, 60, 330, 107, 309, 71, 392, 485, 620, 463, 150, 87]

private def zech4x512 : Array ℕ :=
  #[104, 147, 126, 306, 53, 496, 292, 269, 457, 41, 625, 192, 272, 648, 305, 624, 172, 52,
    459, 435, 617, 522, 529, 165, 523, 400, 301, 480, 543, 412, 422, 597]

private def zech4x544 : Array ℕ :=
  #[20, 288, 456, 504, 487, 683, 727, 454, 610, 527, 35, 160, 89, 364, 366, 236, 421, 339,
    642, 605, 7, 616, 28, 549, 221, 68, 15, 13, 539, 315, 424, 335]

private def zech4x576 : Array ℕ :=
  #[687, 656, 628, 344, 83, 593, 711, 495, 205, 693, 425, 391, 253, 45, 524, 438, 668,
    285, 513, 100, 498, 23, 90, 196, 386, 135, 429, 289, 615, 395, 63, 363]

private def zech4x608 : Array ℕ :=
  #[24, 367, 649, 572, 698, 61, 564, 461, 225, 458, 307, 713, 296, 14, 442, 415, 537, 492,
    277, 704, 577, 312, 48, 703, 156, 663, 73, 161, 65, 92, 634, 99]

private def zech4x640 : Array ℕ :=
  #[263, 293, 290, 692, 701, 356, 602, 346, 230, 16, 592, 182, 240, 279, 374, 155, 278,
    588, 98, 257, 334, 694, 639, 660, 175, 646, 384, 582, 163, 152, 255, 122]

private def zech4x672 : Array ℕ :=
  #[141, 445, 10, 266, 423, 355, 210, 441, 69, 131, 418, 581, 652, 66, 629, 375, 494, 434,
    674, 396, 342, 139, 93, 590, 538, 297, 212, 341, 477, 116, 198, 579]

private def zech4x704 : Array ℕ :=
  #[336, 329, 699, 216, 55, 284, 4, 119, 509, 437, 453, 388, 600, 440, 314, 282, 598, 558,
    2, 389, 686, 580, 244, 194]

private def zechLens4 : Array (Array ℕ) :=
  #[zech4x0, zech4x32, zech4x64, zech4x96, zech4x128, zech4x160, zech4x192, zech4x224,
    zech4x256, zech4x288, zech4x320, zech4x352, zech4x384, zech4x416, zech4x448,
    zech4x480, zech4x512, zech4x544, zech4x576, zech4x608, zech4x640, zech4x672,
    zech4x704]

private def zechT (i : I) (v : ℕ) : ℕ :=
  grid (![zechLens0, zechLens1, zechLens2, zechLens3, zechLens4] i) v

private def cover0x0 : Array ℕ :=
  #[0, 1, 2, 3, 2, 4, 5, 3, 5]

private def coverLens0 : Array (Array ℕ) :=
  #[cover0x0]

private def cover1x0 : Array ℕ :=
  #[0, 1, 2, 3, 2, 4, 5, 3, 6, 7, 2, 4, 6, 4, 8, 9, 5, 9, 10, 3, 5, 7, 6, 9, 10, 7, 10]

private def coverLens1 : Array (Array ℕ) :=
  #[cover1x0]

private def cover2x0 : Array ℕ :=
  #[0, 1, 2, 3, 2, 4, 5, 3, 6, 7, 2, 8, 9, 4, 10, 11, 5, 12, 13, 3, 9, 14, 6, 15, 16, 7,
    17, 18, 2, 4, 6, 8]

private def cover2x32 : Array ℕ :=
  #[10, 12, 9, 15, 17, 4, 10, 15, 10, 19, 20, 11, 20, 21, 5, 11, 16, 12, 20, 22, 13, 21,
    23, 3, 5, 7, 9, 11, 13, 14, 16, 18]

private def cover2x64 : Array ℕ :=
  #[6, 12, 17, 15, 20, 21, 16, 22, 23, 7, 13, 18, 17, 21, 23, 18, 23]

private def coverLens2 : Array (Array ℕ) :=
  #[cover2x0, cover2x32, cover2x64]

private def cover3x0 : Array ℕ :=
  #[0, 1, 2, 3, 2, 4, 5, 3, 6, 7, 2, 8, 9, 4, 10, 11, 5, 12, 13, 3, 14, 15, 6, 16, 17, 7,
    18, 19, 2, 8, 14, 8]

private def cover3x32 : Array ℕ :=
  #[20, 21, 9, 22, 23, 4, 20, 24, 10, 25, 26, 11, 27, 28, 5, 21, 29, 12, 30, 31, 13, 32,
    33, 3, 9, 15, 14, 24, 29, 15, 34, 35]

private def cover3x64 : Array ℕ :=
  #[6, 22, 34, 16, 36, 37, 17, 38, 39, 7, 23, 35, 18, 40, 41, 19, 42, 43, 2, 4, 6, 8, 10,
    12, 14, 16, 18, 8, 20, 22, 20, 25]

private def cover3x96 : Array ℕ :=
  #[27, 21, 30, 32, 9, 24, 34, 22, 36, 38, 23, 40, 42, 4, 10, 16, 20, 25, 30, 24, 36, 40,
    10, 25, 36, 25, 44, 45, 26, 45, 46, 11]

private def cover3x128 : Array ℕ :=
  #[26, 37, 27, 45, 47, 28, 46, 48, 5, 11, 17, 21, 26, 31, 29, 37, 41, 12, 27, 38, 30, 45,
    47, 31, 47, 49, 13, 28, 39, 32, 46, 49]

private def cover3x160 : Array ℕ :=
  #[33, 48, 50, 3, 5, 7, 9, 11, 13, 15, 17, 19, 14, 21, 23, 24, 26, 28, 29, 31, 33, 15,
    29, 35, 34, 37, 39, 35, 41, 43, 6, 12]

private def cover3x192 : Array ℕ :=
  #[18, 22, 27, 32, 34, 38, 42, 16, 30, 40, 36, 45, 46, 37, 47, 48, 17, 31, 41, 38, 47,
    49, 39, 49, 50, 7, 13, 19, 23, 28, 33, 35]

private def cover3x224 : Array ℕ :=
  #[39, 43, 18, 32, 42, 40, 46, 48, 41, 49, 50, 19, 33, 43, 42, 48, 50, 43, 50]

private def coverLens3 : Array (Array ℕ) :=
  #[cover3x0, cover3x32, cover3x64, cover3x96, cover3x128, cover3x160, cover3x192,
    cover3x224]

private def cover4x0 : Array ℕ :=
  #[0, 1, 2, 3, 2, 4, 5, 3, 6, 7, 2, 8, 9, 4, 10, 11, 5, 12, 13, 3, 14, 15, 6, 16, 17, 7,
    18, 19, 2, 20, 21, 8]

private def cover4x32 : Array ℕ :=
  #[22, 23, 9, 24, 25, 4, 26, 27, 10, 28, 29, 11, 30, 31, 5, 32, 33, 12, 34, 35, 13, 36,
    37, 3, 21, 38, 14, 39, 40, 15, 41, 42]

private def cover4x64 : Array ℕ :=
  #[6, 43, 44, 16, 45, 46, 17, 47, 48, 7, 49, 50, 18, 51, 52, 19, 53, 54, 2, 8, 14, 20,
    26, 32, 21, 43, 49, 8, 55, 56, 22, 57]

private def cover4x96 : Array ℕ :=
  #[58, 23, 59, 60, 9, 56, 61, 24, 62, 63, 25, 64, 65, 4, 22, 39, 26, 66, 67, 27, 68, 69,
    10, 57, 70, 28, 71, 72, 29, 73, 74, 11]

private def cover4x128 : Array ℕ :=
  #[58, 75, 30, 76, 77, 31, 78, 79, 5, 23, 40, 32, 67, 80, 33, 81, 82, 12, 59, 83, 34, 84,
    85, 35, 86, 87, 13, 60, 88, 36, 89, 90]

private def cover4x160 : Array ℕ :=
  #[37, 91, 92, 3, 9, 15, 21, 27, 33, 38, 44, 50, 14, 56, 61, 39, 70, 75, 40, 83, 88, 15,
    61, 93, 41, 94, 95, 42, 96, 97, 6, 24]

private def cover4x192 : Array ℕ :=
  #[41, 43, 68, 81, 44, 98, 99, 16, 62, 94, 45, 100, 101, 46, 102, 103, 17, 63, 95, 47,
    104, 105, 48, 106, 107, 7, 25, 42, 49, 69, 82, 50]

private def cover4x224 : Array ℕ :=
  #[99, 108, 18, 64, 96, 51, 109, 110, 52, 111, 112, 19, 65, 97, 53, 113, 114, 54, 115,
    116, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24]

private def cover4x256 : Array ℕ :=
  #[26, 28, 30, 32, 34, 36, 21, 39, 41, 43, 45, 47, 49, 51, 53, 8, 26, 43, 55, 57, 59, 56,
    62, 64, 22, 66, 68, 57, 71, 73, 58, 76]

private def cover4x288 : Array ℕ :=
  #[78, 23, 67, 81, 59, 84, 86, 60, 89, 91, 9, 27, 44, 56, 70, 83, 61, 94, 96, 24, 68, 98,
    62, 100, 102, 63, 104, 106, 25, 69, 99, 64]

private def cover4x320 : Array ℕ :=
  #[109, 111, 65, 113, 115, 4, 10, 16, 22, 28, 34, 39, 45, 51, 26, 57, 62, 66, 71, 76, 67,
    84, 89, 27, 70, 94, 68, 100, 104, 69, 109, 113]

private def cover4x352 : Array ℕ :=
  #[10, 28, 45, 57, 71, 84, 70, 100, 109, 28, 71, 100, 71, 117, 118, 72, 118, 119, 29, 72,
    101, 73, 118, 120, 74, 119, 121, 11, 29, 46, 58, 72]

private def cover4x384 : Array ℕ :=
  #[85, 75, 101, 110, 30, 73, 102, 76, 118, 122, 77, 120, 123, 31, 74, 103, 78, 119, 124,
    79, 121, 125, 5, 11, 17, 23, 29, 35, 40, 46, 52, 32]

private def cover4x416 : Array ℕ :=
  #[58, 63, 67, 72, 77, 80, 85, 90, 33, 75, 95, 81, 101, 105, 82, 110, 114, 12, 30, 47,
    59, 73, 86, 83, 102, 111, 34, 76, 104, 84, 118, 120]

private def cover4x448 : Array ℕ :=
  #[85, 122, 124, 35, 77, 105, 86, 120, 126, 87, 123, 127, 13, 31, 48, 60, 74, 87, 88,
    103, 112, 36, 78, 106, 89, 119, 123, 90, 124, 128, 37, 79]

private def cover4x480 : Array ℕ :=
  #[107, 91, 121, 127, 92, 125, 129, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29,
    31, 33, 35, 37, 38, 40, 42, 44, 46, 48, 50]

private def cover4x512 : Array ℕ :=
  #[52, 54, 14, 32, 49, 56, 58, 60, 61, 63, 65, 39, 67, 69, 70, 72, 74, 75, 77, 79, 40,
    80, 82, 83, 85, 87, 88, 90, 92, 15, 33, 50]

private def cover4x544 : Array ℕ :=
  #[61, 75, 88, 93, 95, 97, 41, 81, 99, 94, 101, 103, 95, 105, 107, 42, 82, 108, 96, 110,
    112, 97, 114, 116, 6, 12, 18, 24, 30, 36, 41, 47]

private def cover4x576 : Array ℕ :=
  #[53, 43, 59, 64, 68, 73, 78, 81, 86, 91, 44, 83, 96, 98, 102, 106, 99, 111, 115, 16,
    34, 51, 62, 76, 89, 94, 104, 113, 45, 84, 109, 100]

private def cover4x608 : Array ℕ :=
  #[118, 119, 101, 120, 121, 46, 85, 110, 102, 122, 123, 103, 124, 125, 17, 35, 52, 63,
    77, 90, 95, 105, 114, 47, 86, 111, 104, 120, 124, 105, 126, 127]

private def cover4x640 : Array ℕ :=
  #[48, 87, 112, 106, 123, 128, 107, 127, 129, 7, 13, 19, 25, 31, 37, 42, 48, 54, 49, 60,
    65, 69, 74, 79, 82, 87, 92, 50, 88, 97, 99, 103]

private def cover4x672 : Array ℕ :=
  #[107, 108, 112, 116, 18, 36, 53, 64, 78, 91, 96, 106, 115, 51, 89, 113, 109, 119, 121,
    110, 123, 125, 52, 90, 114, 111, 124, 127, 112, 128, 129, 19]

private def cover4x704 : Array ℕ :=
  #[37, 54, 65, 79, 92, 97, 107, 116, 53, 91, 115, 113, 121, 125, 114, 127, 129, 54, 92,
    116, 115, 125, 129, 116, 129]

private def coverLens4 : Array (Array ℕ) :=
  #[cover4x0, cover4x32, cover4x64, cover4x96, cover4x128, cover4x160, cover4x192,
    cover4x224, cover4x256, cover4x288, cover4x320, cover4x352, cover4x384, cover4x416,
    cover4x448, cover4x480, cover4x512, cover4x544, cover4x576, cover4x608, cover4x640,
    cover4x672, cover4x704]

private def coverT (i : I) (v : ℕ) : ℕ :=
  grid (![coverLens0, coverLens1, coverLens2, coverLens3, coverLens4] i) v

private def digit (i : I) (x : Pt i) (j : J i) : K :=
  (((digT i (ix x)) / 3 ^ j.val) % 3 : ℕ)

private def rule (i : I) (j : J i) : K :=
  ((![#[1, 2], #[2, 0, 1], #[1, 2, 0, 0], #[2, 0, 0, 0, 1], #[1, 2, 1, 2, 1, 2]] i).getD
      j.val 0 :
    ℕ)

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

private lemma checks2 : ∀ k : Ex 2, good 2 k := by decide +kernel

private lemma checks3 : ∀ k : Ex 3, good 3 k := by decide +kernel

private lemma checks4 : ∀ k : Ex 4, good 4 k := by decide +kernel

private lemma check (i : I) : ∀ k : Ex i, good i k := by
  fin_cases i
  · exact checks0
  · exact checks1
  · exact checks2
  · exact checks3
  · exact checks4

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

private noncomputable def monPoly : List K → K[X]
  | [] => 1
  | c :: l => C c + X * monPoly l

private noncomputable def lowPoly : List K → K[X]
  | [] => 0
  | c :: l => C c + X * lowPoly l

private lemma monP (l : List K) : (monPoly l).Monic ∧ (monPoly l).natDegree = l.length := by
  induction l with
  | nil => simp [monPoly]
  | cons c l ih =>
    rw [monPoly]; have m := monic_X.mul ih.1
    have d : (X * monPoly l).natDegree = l.length + 1 := by
      rw [natDegree_mul X_ne_zero ih.1.ne_zero, natDegree_X, ih.2, add_comm]
    have h : (C c).natDegree < (X * monPoly l).natDegree := by rw [natDegree_C, d]; omega
    exact
      ⟨m.add_of_right (degree_lt_degree h),
        (natDegree_add_eq_right_of_natDegree_lt h).trans d⟩

private lemma monInj : Function.Injective monPoly := by
  intro l
  induction l with
  | nil =>
    intro r h; have eq := (monP r).2.symm.trans (congrArg natDegree h.symm); symm
    exact List.length_eq_zero_iff.mp (by simpa [monPoly] using eq)
  | cons c l ih =>
    intro r h
    cases r with
    | nil =>
      have eq := (monP (c :: l)).2.symm.trans (congrArg natDegree h)
      simp [monPoly] at eq
    | cons b r =>
      have c0 := congrArg (fun p : K[X] => p.coeff 0) h
      have cc : c = b := by simpa [monPoly] using c0
      subst b; apply congrArg (List.cons c); apply ih
      change C c + X * monPoly l = C c + X * monPoly r at h
      exact mul_left_cancel₀ X_ne_zero (add_left_cancel h)

private def twoK (i : I) : Pt i :=
  add (some 0) (some 0)

private def base (i : I) (c : K) : Pt i :=
  if c = 0 then none else if c = 1 then some 0 else twoK i

private lemma vBase (i : I) (c : K) : val i (base i c) = algebraMap K (Q i) c := by
  have z : ∀ c : K, c = 0 ∨ c = 1 ∨ c = 1 + 1 := by decide +kernel
  rcases z c with rfl | rfl | rfl
  · simp [base, vzero]
  · simp [base, vone]
  · rw [base, ite_eq_right (by decide), ite_eq_right (by decide), twoK, vAdd, vone,
      map_add, map_one]

private def horner (i : I) (x a : Pt i) : List K → Pt i
  | [] => a
  | c :: l => add (base i c) (mult x (horner i x a l))

private lemma vHorner (i : I) (x a : Pt i) (l : List K) :
    val i (horner i x a l) =
      (l.foldr (fun c z => algebraMap K (Q i) c + val i x * z) (val i a)) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [horner, vAdd, vMul, vBase, ih, List.foldr_cons]

private lemma evalMon (i : I) (x : Pt i) (l : List K) :
    aeval (val i x) (monPoly l) = val i (horner i x (some 0) l) := by
  induction l with
  | nil => simp [monPoly, horner, vone]
  | cons c l ih => simp [monPoly, horner, vAdd, vMul, vBase, ih]

private lemma evalLow (i : I) (x : Pt i) (l : List K) :
    aeval (val i x) (lowPoly l) = val i (horner i x none l) := by
  induction l with
  | nil => simp [lowPoly, horner, vzero]
  | cons c l ih => simp [lowPoly, horner, vAdd, vMul, vBase, ih]

private def count (i : I) : ℕ :=
  ![3, 8, 18, 48, 116] i

private instance instCount (i : I) : NeZero (count i) :=
  ⟨(by decide +kernel : ∀ i : I, count i ≠ 0) i⟩

private abbrev Pid (i : I) :=
  Fin (count i)

private def psa0 : Array (List K) :=
  #[[2, 1], [1, 0], [2, 2]]

private def psa1 : Array (List K) :=
  #[[1, 0, 2], [2, 2, 2], [2, 2, 0], [1, 2, 1], [1, 1, 2], [2, 1, 1], [2, 0, 1],
    [1, 2, 0]]

private def psa2 : Array (List K) :=
  #[[2, 1, 0, 0], [1, 2, 1, 0], [1, 1, 0, 2], [2, 0, 1, 0], [2, 2, 2, 1], [1, 2, 1, 2],
    [2, 1, 1, 2], [2, 0, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1], [2, 2, 1, 1], [1, 0, 1, 1],
    [2, 1, 2, 2], [2, 0, 2, 0], [1, 0, 1, 2], [2, 2, 0, 0], [1, 2, 0, 1], [2, 0, 0, 2]]

private def psa3 : Array (List K) :=
  #[[1, 0, 0, 0, 2], [2, 0, 2, 0, 2], [2, 1, 0, 1, 2], [1, 2, 1, 1, 1], [1, 0, 2, 1, 0],
    [2, 1, 0, 0, 1], [2, 2, 1, 0, 1], [1, 0, 2, 2, 2], [1, 1, 1, 0, 1], [2, 2, 2, 1, 2],
    [2, 1, 2, 2, 2], [1, 2, 2, 1, 0], [1, 1, 2, 0, 0], [2, 0, 1, 2, 2], [2, 2, 1, 2, 0],
    [1, 1, 1, 2, 1], [1, 0, 1, 2, 2], [2, 2, 0, 0, 2], [1, 2, 0, 2, 2], [2, 2, 1, 1, 0],
    [2, 0, 0, 2, 2], [1, 1, 2, 1, 1], [2, 0, 2, 2, 0], [2, 2, 0, 0, 0], [1, 0, 1, 0, 1],
    [1, 1, 0, 0, 2], [2, 0, 1, 2, 1], [1, 0, 2, 2, 1], [1, 2, 0, 0, 1], [2, 1, 1, 0, 0],
    [2, 1, 1, 1, 2], [1, 0, 1, 2, 0], [1, 1, 2, 2, 0], [2, 1, 1, 2, 0], [1, 1, 0, 1, 0],
    [2, 0, 1, 1, 0], [2, 0, 2, 2, 1], [1, 0, 0, 2, 1], [2, 1, 2, 1, 1], [1, 2, 2, 2, 0],
    [1, 1, 1, 1, 2], [2, 1, 0, 1, 0], [2, 0, 0, 0, 1], [1, 1, 0, 1, 1], [1, 2, 2, 0, 2],
    [2, 1, 2, 0, 2], [2, 2, 0, 2, 1], [1, 2, 0, 0, 0]]

private def psa4 : Array (List K) :=
  #[[2, 1, 2, 1, 2, 1], [1, 1, 1, 0, 0, 0], [1, 1, 1, 2, 2, 0], [2, 1, 2, 1, 0, 1],
    [2, 2, 1, 1, 0, 0], [1, 1, 1, 2, 0, 1], [1, 1, 2, 1, 2, 2], [2, 1, 2, 2, 1, 2],
    [2, 0, 1, 2, 2, 0], [1, 0, 0, 0, 2, 0], [1, 1, 0, 2, 1, 2], [2, 1, 0, 1, 2, 1],
    [2, 2, 0, 1, 1, 0], [1, 0, 0, 2, 1, 0], [1, 1, 1, 0, 0, 1], [2, 1, 1, 0, 2, 0],
    [2, 0, 0, 0, 0, 1], [1, 1, 0, 1, 0, 1], [2, 1, 1, 0, 1, 2], [2, 2, 1, 1, 1, 0],
    [1, 2, 1, 0, 2, 1], [1, 2, 0, 1, 2, 0], [2, 2, 1, 1, 2, 1], [2, 0, 2, 1, 2, 2],
    [1, 2, 0, 0, 1, 2], [1, 0, 2, 1, 1, 2], [2, 2, 2, 2, 0, 2], [2, 2, 1, 0, 2, 0],
    [1, 1, 1, 0, 2, 2], [1, 0, 0, 2, 0, 1], [2, 1, 2, 0, 1, 0], [2, 1, 1, 1, 2, 2],
    [1, 0, 0, 1, 0, 2], [1, 2, 1, 2, 1, 2], [2, 2, 0, 0, 0, 0], [1, 0, 2, 2, 0, 1],
    [2, 2, 2, 0, 1, 0], [2, 1, 0, 1, 0, 0], [1, 0, 1, 2, 0, 2], [1, 1, 2, 2, 0, 0],
    [2, 1, 0, 0, 0, 1], [2, 2, 2, 2, 1, 1], [1, 2, 0, 1, 1, 1], [1, 0, 2, 0, 1, 0],
    [2, 1, 1, 1, 2, 0], [2, 0, 1, 2, 2, 2], [1, 2, 0, 2, 1, 0], [1, 2, 2, 0, 1, 1],
    [2, 2, 1, 2, 2, 1], [2, 2, 1, 2, 0, 2], [1, 1, 0, 2, 1, 1], [1, 0, 0, 1, 2, 2],
    [1, 1, 2, 2, 2, 2], [2, 2, 0, 2, 2, 2], [2, 2, 1, 2, 2, 0], [1, 0, 1, 0, 2, 0],
    [2, 0, 0, 1, 0, 1], [2, 2, 2, 0, 2, 1], [1, 1, 1, 1, 1, 1], [1, 2, 0, 1, 0, 0],
    [2, 0, 1, 0, 2, 2], [2, 1, 0, 0, 0, 0], [2, 0, 2, 1, 0, 2], [1, 1, 1, 1, 0, 2],
    [2, 0, 0, 1, 2, 2], [2, 1, 1, 1, 1, 1], [1, 2, 1, 0, 0, 0], [1, 2, 1, 1, 0, 2],
    [2, 2, 2, 1, 1, 1], [1, 0, 0, 1, 1, 0], [1, 2, 0, 2, 0, 2], [2, 2, 1, 0, 1, 1],
    [2, 1, 1, 2, 2, 2], [1, 1, 0, 0, 1, 1], [1, 0, 1, 1, 0, 1], [2, 2, 0, 0, 0, 2],
    [1, 1, 0, 1, 1, 0], [1, 2, 0, 1, 1, 2], [2, 1, 0, 2, 1, 0], [2, 0, 1, 1, 2, 1],
    [1, 0, 0, 2, 2, 1], [2, 0, 0, 2, 0, 2], [2, 0, 1, 0, 2, 1], [1, 0, 2, 1, 0, 2],
    [1, 2, 1, 2, 0, 1], [2, 0, 0, 2, 2, 1], [1, 0, 1, 1, 0, 0], [2, 2, 0, 2, 0, 0],
    [2, 0, 2, 0, 1, 2], [1, 0, 1, 2, 0, 0], [2, 0, 2, 0, 1, 1], [1, 0, 0, 0, 1, 2],
    [2, 1, 1, 2, 0, 0], [2, 0, 0, 0, 0, 2], [1, 1, 0, 2, 2, 0], [2, 1, 1, 1, 0, 1],
    [1, 2, 2, 1, 0, 0], [1, 1, 0, 2, 0, 0], [2, 0, 2, 2, 0, 1], [2, 1, 0, 1, 1, 1],
    [1, 2, 1, 0, 0, 2], [1, 1, 2, 0, 1, 2], [2, 1, 2, 0, 2, 2], [1, 0, 2, 0, 0, 0],
    [2, 1, 2, 1, 1, 2], [2, 2, 0, 2, 1, 2], [1, 0, 0, 0, 1, 1], [2, 2, 2, 2, 2, 2],
    [1, 2, 1, 1, 2, 0], [1, 2, 2, 2, 2, 1], [2, 0, 1, 1, 2, 0], [2, 1, 1, 2, 1, 0],
    [2, 0, 2, 2, 2, 1], [1, 0, 2, 2, 1, 1], [1, 2, 2, 1, 2, 1], [2, 2, 1, 2, 1, 2]]

private def psD (i : I) (j : ℕ) : List K :=
  (![psa0, psa1, psa2, psa3, psa4] i).getD j []

private def betaa0 : Array (List K) :=
  #[[0, 1], [1, 2], [0, 2]]

private def betaa1 : Array (List K) :=
  #[[0, 1, 0], [2, 1, 2], [0, 1, 2], [2, 2, 0], [0, 0, 2], [0, 1, 1], [0, 2, 0],
    [0, 2, 2]]

private def betaa2 : Array (List K) :=
  #[[0, 1, 0, 0], [1, 0, 2, 0], [1, 2, 0, 0], [1, 0, 2, 2], [2, 1, 1, 1], [0, 1, 0, 2],
    [2, 2, 2, 1], [2, 2, 0, 0], [0, 2, 0, 1], [2, 2, 2, 1], [0, 1, 2, 0], [1, 0, 1, 0],
    [2, 0, 1, 1], [1, 2, 1, 1], [2, 2, 2, 1], [0, 2, 0, 0], [1, 1, 0, 0], [2, 1, 0, 0]]

private def betaa3 : Array (List K) :=
  #[[0, 1, 0, 0, 0], [2, 0, 1, 2, 0], [0, 0, 2, 1, 2], [2, 0, 2, 0, 2], [0, 0, 2, 0, 1],
    [1, 1, 2, 2, 0], [2, 2, 2, 0, 0], [0, 2, 0, 0, 1], [2, 0, 2, 2, 0], [0, 2, 1, 0, 0],
    [0, 2, 2, 1, 1], [2, 2, 0, 1, 1], [0, 0, 2, 1, 2], [0, 2, 0, 2, 1], [0, 1, 2, 2, 1],
    [1, 0, 2, 2, 1], [1, 1, 1, 1, 1], [1, 2, 2, 1, 0], [1, 0, 1, 2, 0], [2, 2, 0, 2, 2],
    [2, 2, 2, 1, 0], [2, 0, 2, 1, 1], [1, 0, 0, 2, 1], [1, 0, 2, 1, 2], [0, 1, 0, 2, 2],
    [2, 1, 2, 0, 0], [0, 1, 0, 1, 0], [0, 2, 2, 0, 0], [2, 2, 1, 2, 0], [0, 2, 2, 1, 2],
    [0, 2, 0, 2, 2], [2, 2, 0, 0, 0], [0, 0, 2, 0, 0], [0, 2, 2, 2, 0], [2, 2, 2, 0, 1],
    [2, 1, 1, 0, 1], [0, 0, 1, 2, 0], [0, 1, 2, 1, 0], [0, 2, 1, 2, 1], [1, 2, 1, 1, 0],
    [1, 0, 2, 1, 2], [1, 2, 1, 0, 1], [0, 2, 0, 0, 0], [0, 0, 2, 2, 2], [2, 1, 2, 0, 0],
    [2, 0, 2, 1, 0], [1, 0, 1, 1, 0], [1, 0, 2, 2, 2]]

private def betaa4 : Array (List K) :=
  #[[0, 1, 0, 0, 0, 0], [2, 0, 0, 2, 1, 0], [2, 1, 2, 0, 1, 0], [1, 1, 0, 2, 1, 1],
    [2, 0, 1, 2, 2, 2], [0, 1, 0, 2, 2, 1], [1, 2, 0, 1, 2, 0], [2, 0, 1, 2, 1, 0],
    [1, 2, 0, 1, 2, 0], [1, 1, 2, 2, 2, 1], [2, 2, 2, 2, 0, 0], [0, 2, 0, 2, 2, 2],
    [0, 1, 0, 2, 1, 0], [1, 2, 0, 1, 0, 2], [2, 1, 1, 2, 0, 2], [2, 2, 0, 1, 1, 1],
    [2, 2, 0, 1, 1, 2], [1, 2, 2, 1, 2, 2], [1, 1, 2, 1, 2, 2], [1, 2, 2, 0, 0, 0],
    [2, 1, 2, 0, 1, 0], [2, 0, 1, 1, 0, 0], [0, 2, 1, 1, 0, 2], [2, 0, 0, 2, 0, 2],
    [2, 0, 2, 1, 0, 0], [2, 0, 1, 1, 1, 1], [2, 2, 0, 0, 2, 0], [2, 0, 1, 1, 0, 0],
    [0, 2, 2, 1, 0, 2], [1, 2, 0, 1, 0, 2], [0, 0, 0, 0, 2, 2], [2, 1, 0, 1, 0, 0],
    [1, 2, 2, 0, 2, 2], [2, 1, 2, 0, 1, 1], [2, 0, 1, 2, 0, 1], [1, 2, 0, 0, 1, 0],
    [0, 1, 2, 0, 1, 0], [0, 1, 2, 1, 1, 2], [1, 1, 0, 0, 0, 1], [0, 1, 2, 2, 0, 2],
    [0, 0, 2, 0, 0, 1], [0, 0, 2, 1, 1, 0], [1, 2, 1, 2, 2, 1], [1, 2, 2, 1, 2, 1],
    [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 2], [2, 0, 1, 0, 2, 2], [0, 2, 1, 1, 1, 0],
    [2, 1, 1, 1, 2, 0], [2, 2, 2, 1, 0, 1], [2, 2, 2, 1, 1, 2], [0, 1, 1, 2, 2, 2],
    [0, 0, 1, 2, 1, 1], [0, 2, 1, 2, 0, 2], [2, 0, 1, 0, 0, 0], [2, 0, 2, 1, 1, 0],
    [2, 2, 1, 2, 1, 0], [0, 2, 1, 2, 2, 2], [0, 0, 2, 1, 0, 1], [2, 2, 2, 0, 2, 1],
    [0, 2, 0, 0, 1, 1], [1, 2, 1, 1, 1, 2], [2, 1, 2, 0, 1, 1], [0, 0, 1, 0, 2, 0],
    [2, 0, 1, 0, 1, 2], [2, 2, 2, 2, 0, 1], [0, 1, 0, 0, 2, 2], [0, 1, 0, 0, 2, 0],
    [0, 2, 0, 2, 0, 0], [1, 2, 0, 0, 0, 1], [2, 1, 1, 2, 1, 1], [1, 2, 1, 2, 1, 0],
    [0, 2, 2, 0, 0, 0], [1, 2, 2, 0, 0, 2], [0, 0, 1, 0, 0, 2], [1, 2, 1, 2, 0, 1],
    [1, 1, 1, 1, 2, 1], [0, 2, 0, 0, 0, 1], [1, 2, 2, 2, 1, 2], [1, 2, 1, 1, 0, 1],
    [1, 1, 0, 1, 0, 2], [0, 2, 1, 2, 0, 0], [0, 1, 2, 0, 0, 2], [1, 2, 0, 0, 2, 1],
    [0, 2, 2, 1, 0, 0], [1, 1, 0, 2, 2, 1], [2, 0, 1, 0, 1, 2], [0, 1, 2, 0, 2, 1],
    [0, 2, 2, 2, 0, 0], [2, 1, 0, 0, 1, 0], [2, 0, 2, 2, 1, 0], [2, 1, 2, 1, 2, 1],
    [2, 1, 2, 1, 0, 2], [1, 1, 2, 1, 1, 0], [0, 0, 0, 1, 1, 2], [2, 1, 2, 2, 0, 1],
    [1, 1, 2, 2, 2, 0], [2, 1, 1, 1, 2, 2], [2, 2, 1, 0, 0, 0], [0, 2, 2, 0, 0, 1],
    [0, 1, 2, 1, 1, 1], [0, 1, 2, 0, 0, 0], [2, 2, 0, 2, 1, 1], [0, 1, 0, 1, 2, 2],
    [1, 1, 1, 1, 0, 1], [1, 2, 2, 2, 0, 2], [0, 0, 1, 2, 2, 2], [0, 2, 0, 0, 0, 0],
    [2, 2, 2, 0, 1, 0], [1, 1, 0, 2, 2, 0], [1, 1, 0, 2, 2, 0], [1, 1, 2, 0, 0, 0],
    [2, 0, 0, 1, 0, 1], [2, 0, 1, 2, 1, 2], [0, 0, 1, 1, 1, 2], [2, 1, 2, 1, 0, 2]]

private def betaD (i : I) (j : ℕ) : List K :=
  (![betaa0, betaa1, betaa2, betaa3, betaa4] i).getD j []

private def alla0 : Array (List K) :=
  #[[0], [2], [2, 1], [1, 0], [1], [2, 2]]

private def alla1 : Array (List K) :=
  #[[0], [2], [1, 0, 2], [2, 2, 2], [2, 2, 0], [1, 2, 1], [1, 1, 2], [2, 1, 1], [1],
    [2, 0, 1], [1, 2, 0]]

private def alla2 : Array (List K) :=
  #[[0], [2], [2, 1, 0, 0], [1, 2, 1, 0], [1, 1, 0, 2], [2, 0, 1, 0], [2, 2, 2, 1],
    [1, 2, 1, 2], [2, 1], [2, 1, 1, 2], [2, 0, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1],
    [2, 2, 1, 1], [1, 0], [1, 0, 1, 1], [2, 1, 2, 2], [2, 0, 2, 0], [1, 0, 1, 2], [1],
    [2, 2, 0, 0], [1, 2, 0, 1], [2, 2], [2, 0, 0, 2]]

private def alla3 : Array (List K) :=
  #[[0], [2], [1, 0, 0, 0, 2], [2, 0, 2, 0, 2], [2, 1, 0, 1, 2], [1, 2, 1, 1, 1],
    [1, 0, 2, 1, 0], [2, 1, 0, 0, 1], [2, 2, 1, 0, 1], [1, 0, 2, 2, 2], [1, 1, 1, 0, 1],
    [2, 2, 2, 1, 2], [2, 1, 2, 2, 2], [1, 2, 2, 1, 0], [1, 1, 2, 0, 0], [2, 0, 1, 2, 2],
    [2, 2, 1, 2, 0], [1, 1, 1, 2, 1], [1, 0, 1, 2, 2], [2, 2, 0, 0, 2], [1, 2, 0, 2, 2],
    [2, 2, 1, 1, 0], [2, 0, 0, 2, 2], [1, 1, 2, 1, 1], [2, 0, 2, 2, 0], [2, 2, 0, 0, 0],
    [1, 0, 1, 0, 1], [1, 1, 0, 0, 2], [2, 0, 1, 2, 1], [1, 0, 2, 2, 1], [1, 2, 0, 0, 1],
    [2, 1, 1, 0, 0], [2, 1, 1, 1, 2], [1, 0, 1, 2, 0], [1, 1, 2, 2, 0], [2, 1, 1, 2, 0],
    [1, 1, 0, 1, 0], [2, 0, 1, 1, 0], [2, 0, 2, 2, 1], [1, 0, 0, 2, 1], [2, 1, 2, 1, 1],
    [1, 2, 2, 2, 0], [1, 1, 1, 1, 2], [2, 1, 0, 1, 0], [1], [2, 0, 0, 0, 1],
    [1, 1, 0, 1, 1], [1, 2, 2, 0, 2], [2, 1, 2, 0, 2], [2, 2, 0, 2, 1], [1, 2, 0, 0, 0]]

private def alla4 : Array (List K) :=
  #[[0], [2], [2, 1, 2, 1, 2, 1], [1, 1, 1, 0, 0, 0], [1, 1, 1, 2, 2, 0],
    [2, 1, 2, 1, 0, 1], [2, 2, 1, 1, 0, 0], [1, 1, 1, 2, 0, 1], [1, 1, 2, 1, 2, 2],
    [2, 1, 2, 2, 1, 2], [2, 0, 1, 2, 2, 0], [1, 0, 0, 0, 2, 0], [1, 1, 0, 2, 1, 2],
    [2, 1, 0, 1, 2, 1], [2, 2, 0, 1, 1, 0], [1, 0, 0, 2, 1, 0], [1, 1, 1, 0, 0, 1],
    [2, 1, 1, 0, 2, 0], [2, 0, 0, 0, 0, 1], [1, 1, 0, 1, 0, 1], [1, 0, 2],
    [2, 1, 1, 0, 1, 2], [2, 2, 1, 1, 1, 0], [1, 2, 1, 0, 2, 1], [1, 2, 0, 1, 2, 0],
    [2, 2, 1, 1, 2, 1], [2, 0, 2, 1, 2, 2], [1, 2, 0, 0, 1, 2], [1, 0, 2, 1, 1, 2],
    [2, 2, 2, 2, 0, 2], [2, 2, 1, 0, 2, 0], [1, 1, 1, 0, 2, 2], [1, 0, 0, 2, 0, 1],
    [2, 1, 2, 0, 1, 0], [2, 1, 1, 1, 2, 2], [1, 0, 0, 1, 0, 2], [1, 2, 1, 2, 1, 2],
    [2, 2, 0, 0, 0, 0], [2, 2, 2], [1, 0, 2, 2, 0, 1], [2, 2, 2, 0, 1, 0],
    [2, 1, 0, 1, 0, 0], [1, 0, 1, 2, 0, 2], [1, 1, 2, 2, 0, 0], [2, 1, 0, 0, 0, 1],
    [2, 2, 2, 2, 1, 1], [1, 2, 0, 1, 1, 1], [1, 0, 2, 0, 1, 0], [2, 1, 1, 1, 2, 0],
    [2, 0, 1, 2, 2, 2], [1, 2, 0, 2, 1, 0], [1, 2, 2, 0, 1, 1], [2, 2, 1, 2, 2, 1],
    [2, 2, 1, 2, 0, 2], [1, 1, 0, 2, 1, 1], [2, 2], [1, 0, 0, 1, 2, 2],
    [1, 1, 2, 2, 2, 2], [2, 2, 0, 2, 2, 2], [2, 2, 1, 2, 2, 0], [1, 0, 1, 0, 2, 0],
    [2, 0, 0, 1, 0, 1], [2, 2, 2, 0, 2, 1], [1, 1, 1, 1, 1, 1], [1, 2, 0, 1, 0, 0],
    [2, 0, 1, 0, 2, 2], [2, 2, 0], [2, 1, 0, 0, 0, 0], [2, 0, 2, 1, 0, 2],
    [1, 1, 1, 1, 0, 2], [2, 0, 0, 1, 2, 2], [2, 1, 1, 1, 1, 1], [1, 2, 1, 0, 0, 0],
    [1, 2, 1, 1, 0, 2], [2, 2, 2, 1, 1, 1], [1, 0, 0, 1, 1, 0], [1, 2, 0, 2, 0, 2],
    [2, 2, 1, 0, 1, 1], [2, 1, 1, 2, 2, 2], [1, 1, 0, 0, 1, 1], [1, 2, 1],
    [1, 0, 1, 1, 0, 1], [2, 2, 0, 0, 0, 2], [1, 1, 0, 1, 1, 0], [1, 2, 0, 1, 1, 2],
    [2, 1, 0, 2, 1, 0], [2, 0, 1, 1, 2, 1], [1, 0, 0, 2, 2, 1], [2, 0, 0, 2, 0, 2],
    [2, 0, 1, 0, 2, 1], [1, 0, 2, 1, 0, 2], [1, 2, 1, 2, 0, 1], [2, 0, 0, 2, 2, 1],
    [1, 0], [1, 0, 1, 1, 0, 0], [2, 2, 0, 2, 0, 0], [2, 0, 2, 0, 1, 2],
    [1, 0, 1, 2, 0, 0], [1, 1, 2], [2, 0, 2, 0, 1, 1], [1, 0, 0, 0, 1, 2],
    [2, 1, 1, 2, 0, 0], [2, 0, 0, 0, 0, 2], [1, 1, 0, 2, 2, 0], [2, 1, 1, 1, 0, 1],
    [1, 2, 2, 1, 0, 0], [1, 1, 0, 2, 0, 0], [2, 0, 2, 2, 0, 1], [2, 1, 1],
    [2, 1, 0, 1, 1, 1], [1, 2, 1, 0, 0, 2], [1, 1, 2, 0, 1, 2], [2, 1, 2, 0, 2, 2],
    [1, 0, 2, 0, 0, 0], [2, 1, 2, 1, 1, 2], [2, 2, 0, 2, 1, 2], [1, 0, 0, 0, 1, 1], [1],
    [2, 2, 2, 2, 2, 2], [1, 2, 1, 1, 2, 0], [1, 2, 2, 2, 2, 1], [2, 0, 1, 1, 2, 0],
    [2, 0, 1], [2, 1, 1, 2, 1, 0], [2, 0, 2, 2, 2, 1], [1, 0, 2, 2, 1, 1], [2, 1],
    [1, 2, 2, 1, 2, 1], [1, 2, 0], [2, 2, 1, 2, 1, 2]]

private def allD (i : I) (j : ℕ) : List K :=
  (![alla0, alla1, alla2, alla3, alla4] i).getD j []

private def ta0 : Array (ℕ) :=
  #[2, 3, 6]

private def ta1 : Array (ℕ) :=
  #[2, 3, 5, 6, 8, 9, 15, 18]

private def ta2 : Array (ℕ) :=
  #[2, 3, 5, 6, 8, 9, 12, 14, 15, 17, 18, 23, 24, 26, 27, 42, 45, 54]

private def ta3 : Array (ℕ) :=
  #[2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 32, 33, 35, 36, 39,
    41, 42, 44, 45, 48, 50, 51, 53, 54, 62, 63, 68, 69, 71, 72, 77, 78, 80, 81, 123, 126,
    132, 135, 153, 162]

private def ta4 : Array (ℕ) :=
  #[2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 30, 32, 33, 35, 36,
    38, 39, 41, 42, 44, 45, 47, 48, 50, 51, 53, 54, 59, 60, 62, 63, 65, 66, 68, 69, 71,
    72, 74, 75, 77, 78, 80, 81, 93, 95, 96, 98, 99, 102, 104, 105, 107, 108, 114, 116,
    117, 120, 122, 123, 125, 126, 129, 131, 132, 134, 135, 143, 144, 147, 149, 150, 152,
    153, 156, 158, 159, 161, 162, 185, 186, 188, 189, 198, 203, 204, 206, 207, 212, 213,
    215, 216, 230, 231, 233, 234, 239, 240, 242, 243, 366, 369, 375, 378, 396, 402, 405,
    459, 486]

private def tD (i : I) (j : ℕ) : ℕ :=
  (![ta0, ta1, ta2, ta3, ta4] i).getD j 0

private def axa0 : Array (ℤ) :=
  #[4, 1, -2]

private def axa1 : Array (ℤ) :=
  #[1, -2, -2, 4, 7, 4, -8, -5]

private def axa2 : Array (ℤ) :=
  #[4, 13, -2, 10, -2, -5, -14, 10, -11, 7, -2, 10, 4, -8, 1, 16, -5, -8]

private def axa3 : Array (ℤ) :=
  #[1, -8, -14, 4, 28, 4, 16, 19, -11, -2, 4, 13, 16, -26, -20, 25, 1, 16, 13, -2, -8, 7,
    10, 16, -8, -11, 28, 19, -23, 22, 4, 1, -29, -14, 7, -8, 10, -17, 22, 4, -20, -14,
    -26, -20, -5, -14, -20, 4]

private def axa4 : Array (ℤ) :=
  #[-32, -11, -2, 22, -2, -2, 34, 4, -26, 1, -29, -14, -2, -17, -38, 22, 28, -47, 22, 52,
    -41, 49, -2, -26, -23, -26, -20, 16, 43, 10, -14, 4, -35, -5, 16, -35, 16, 40, 1, -29,
    4, -20, -5, 37, -50, -26, -14, -5, 34, -20, -29, 19, 25, 34, -20, -35, -44, -38, 7,
    22, 10, -50, -26, 7, -44, 4, 13, 31, -2, 19, -14, -38, -14, -11, 37, 16, 34, 22, 22,
    -8, 10, 46, 10, 1, 22, -8, -17, 34, 46, -26, -8, 1, 40, 28, 25, 4, -41, 25, 10, 40,
    13, 43, 40, 10, -32, 34, -26, -20, 31, -23, -8, -14, 10, 46, 13, -20]

private def axD (i : I) (j : ℕ) : ℤ :=
  (![axa0, axa1, axa2, axa3, axa4] i).getD j 0

private def whoa0 : Array (ℕ) :=
  #[0, 0, 0, 1, 0, 2]

private def whoa1 : Array (ℕ) :=
  #[0, 0, 0, 1, 2, 3, 4, 5, 0, 6, 7]

private def whoa2 : Array (ℕ) :=
  #[0, 0, 0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 0, 15, 16, 0, 17]

private def whoa3 : Array (ℕ) :=
  #[0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 0, 42,
    43, 44, 45, 46, 47]

private def whoa4 : Array (ℕ) :=
  #[0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 0, 35, 36, 37, 38, 39, 40, 41, 42,
    43, 44, 45, 46, 47, 48, 49, 50, 0, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 0, 61, 62,
    63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 0, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83,
    84, 85, 0, 86, 87, 88, 89, 0, 90, 91, 92, 93, 94, 95, 96, 97, 98, 0, 99, 100, 101,
    102, 103, 104, 105, 106, 0, 107, 108, 109, 110, 0, 111, 112, 113, 0, 114, 0, 115]

private def whoD (i : I) (j : ℕ) : ℕ :=
  (![whoa0, whoa1, whoa2, whoa3, whoa4] i).getD j 0

private def root (i : I) (p : Pid i) : Pt i :=
  el i (tD i p.val)

private noncomputable def prime (i : I) (p : Pid i) : K[X] :=
  monPoly (psD i p.val)

private def cover (i : I) (x : Pt i) : List K :=
  allD i (coverT i (ix x))

private def coverIdx (i : I) (x : Pt i) : Pid i :=
  ⟨whoD i (coverT i (ix x)) % count i,
    Nat.mod_lt _ ((by decide +kernel : ∀ i : I, count i > 0) i)⟩

private lemma rootFacts :
    ∀ i : I,
      ∀ p : Pid i,
        (psD i p.val).length = e i ∧
          horner i (root i p) (some 0) (psD i p.val) = none ∧
            horner i (root i p) none (betaD i p.val) = some 1 :=
  by decide +kernel

private def coverOK (i : I) (x : Pt i) : Prop :=
  (cover i x).length ≤ e i ∧
    horner i x (some 0) (cover i x) = none ∧
      ((cover i x).length = e i → cover i x = psD i (coverIdx i x).val)

private instance instCover (i : I) (x : Pt i) : Decidable (coverOK i x) := by
  unfold coverOK; infer_instance

private lemma cov0x0 : ∀ k : Fin 9, coverOK 0 (el 0 (0 + k.val)) := by decide +kernel

private lemma cov1x0 : ∀ k : Fin 27, coverOK 1 (el 1 (0 + k.val)) := by decide +kernel

private lemma cov2x0 : ∀ k : Fin 32, coverOK 2 (el 2 (0 + k.val)) := by decide +kernel

private lemma cov2x32 : ∀ k : Fin 32, coverOK 2 (el 2 (32 + k.val)) := by decide +kernel

private lemma cov2x64 : ∀ k : Fin 17, coverOK 2 (el 2 (64 + k.val)) := by decide +kernel

private lemma cov3x0 : ∀ k : Fin 32, coverOK 3 (el 3 (0 + k.val)) := by decide +kernel

private lemma cov3x32 : ∀ k : Fin 32, coverOK 3 (el 3 (32 + k.val)) := by decide +kernel

private lemma cov3x64 : ∀ k : Fin 32, coverOK 3 (el 3 (64 + k.val)) := by decide +kernel

private lemma cov3x96 : ∀ k : Fin 32, coverOK 3 (el 3 (96 + k.val)) := by decide +kernel

private lemma cov3x128 : ∀ k : Fin 32, coverOK 3 (el 3 (128 + k.val)) := by decide +kernel

private lemma cov3x160 : ∀ k : Fin 32, coverOK 3 (el 3 (160 + k.val)) := by decide +kernel

private lemma cov3x192 : ∀ k : Fin 32, coverOK 3 (el 3 (192 + k.val)) := by decide +kernel

private lemma cov3x224 : ∀ k : Fin 19, coverOK 3 (el 3 (224 + k.val)) := by decide +kernel

private lemma cov4x0 : ∀ k : Fin 32, coverOK 4 (el 4 (0 + k.val)) := by decide +kernel

private lemma cov4x32 : ∀ k : Fin 32, coverOK 4 (el 4 (32 + k.val)) := by decide +kernel

private lemma cov4x64 : ∀ k : Fin 32, coverOK 4 (el 4 (64 + k.val)) := by decide +kernel

private lemma cov4x96 : ∀ k : Fin 32, coverOK 4 (el 4 (96 + k.val)) := by decide +kernel

private lemma cov4x128 : ∀ k : Fin 32, coverOK 4 (el 4 (128 + k.val)) := by decide +kernel

private lemma cov4x160 : ∀ k : Fin 32, coverOK 4 (el 4 (160 + k.val)) := by decide +kernel

private lemma cov4x192 : ∀ k : Fin 32, coverOK 4 (el 4 (192 + k.val)) := by decide +kernel

private lemma cov4x224 : ∀ k : Fin 32, coverOK 4 (el 4 (224 + k.val)) := by decide +kernel

private lemma cov4x256 : ∀ k : Fin 32, coverOK 4 (el 4 (256 + k.val)) := by decide +kernel

private lemma cov4x288 : ∀ k : Fin 32, coverOK 4 (el 4 (288 + k.val)) := by decide +kernel

private lemma cov4x320 : ∀ k : Fin 32, coverOK 4 (el 4 (320 + k.val)) := by decide +kernel

private lemma cov4x352 : ∀ k : Fin 32, coverOK 4 (el 4 (352 + k.val)) := by decide +kernel

private lemma cov4x384 : ∀ k : Fin 32, coverOK 4 (el 4 (384 + k.val)) := by decide +kernel

private lemma cov4x416 : ∀ k : Fin 32, coverOK 4 (el 4 (416 + k.val)) := by decide +kernel

private lemma cov4x448 : ∀ k : Fin 32, coverOK 4 (el 4 (448 + k.val)) := by decide +kernel

private lemma cov4x480 : ∀ k : Fin 32, coverOK 4 (el 4 (480 + k.val)) := by decide +kernel

private lemma cov4x512 : ∀ k : Fin 32, coverOK 4 (el 4 (512 + k.val)) := by decide +kernel

private lemma cov4x544 : ∀ k : Fin 32, coverOK 4 (el 4 (544 + k.val)) := by decide +kernel

private lemma cov4x576 : ∀ k : Fin 32, coverOK 4 (el 4 (576 + k.val)) := by decide +kernel

private lemma cov4x608 : ∀ k : Fin 32, coverOK 4 (el 4 (608 + k.val)) := by decide +kernel

private lemma cov4x640 : ∀ k : Fin 32, coverOK 4 (el 4 (640 + k.val)) := by decide +kernel

private lemma cov4x672 : ∀ k : Fin 32, coverOK 4 (el 4 (672 + k.val)) := by decide +kernel

private lemma cov4x704 : ∀ k : Fin 25, coverOK 4 (el 4 (704 + k.val)) := by decide +kernel

private lemma cv0 (k : Fin 9) : coverOK 0 (el 0 k.val) := by
  by_cases h0 : k.val < 9
  · have eq : k.val = 0 + (k.val - 0) := by omega
    rw [eq]; exact cov0x0 ⟨k.val - 0, by omega⟩
  have v := k.isLt; omega

private lemma cv1 (k : Fin 27) : coverOK 1 (el 1 k.val) := by
  by_cases h0 : k.val < 27
  · have eq : k.val = 0 + (k.val - 0) := by omega
    rw [eq]; exact cov1x0 ⟨k.val - 0, by omega⟩
  have v := k.isLt; omega

private lemma cv2 (k : Fin 81) : coverOK 2 (el 2 k.val) := by
  by_cases h0 : k.val < 32
  · have eq : k.val = 0 + (k.val - 0) := by omega
    rw [eq]; exact cov2x0 ⟨k.val - 0, by omega⟩
  by_cases h32 : k.val < 64
  · have eq : k.val = 32 + (k.val - 32) := by omega
    rw [eq]; exact cov2x32 ⟨k.val - 32, by omega⟩
  by_cases h64 : k.val < 81
  · have eq : k.val = 64 + (k.val - 64) := by omega
    rw [eq]; exact cov2x64 ⟨k.val - 64, by omega⟩
  have v := k.isLt; omega

private lemma cv3 (k : Fin 243) : coverOK 3 (el 3 k.val) := by
  by_cases h0 : k.val < 32
  · have eq : k.val = 0 + (k.val - 0) := by omega
    rw [eq]; exact cov3x0 ⟨k.val - 0, by omega⟩
  by_cases h32 : k.val < 64
  · have eq : k.val = 32 + (k.val - 32) := by omega
    rw [eq]; exact cov3x32 ⟨k.val - 32, by omega⟩
  by_cases h64 : k.val < 96
  · have eq : k.val = 64 + (k.val - 64) := by omega
    rw [eq]; exact cov3x64 ⟨k.val - 64, by omega⟩
  by_cases h96 : k.val < 128
  · have eq : k.val = 96 + (k.val - 96) := by omega
    rw [eq]; exact cov3x96 ⟨k.val - 96, by omega⟩
  by_cases h128 : k.val < 160
  · have eq : k.val = 128 + (k.val - 128) := by omega
    rw [eq]; exact cov3x128 ⟨k.val - 128, by omega⟩
  by_cases h160 : k.val < 192
  · have eq : k.val = 160 + (k.val - 160) := by omega
    rw [eq]; exact cov3x160 ⟨k.val - 160, by omega⟩
  by_cases h192 : k.val < 224
  · have eq : k.val = 192 + (k.val - 192) := by omega
    rw [eq]; exact cov3x192 ⟨k.val - 192, by omega⟩
  by_cases h224 : k.val < 243
  · have eq : k.val = 224 + (k.val - 224) := by omega
    rw [eq]; exact cov3x224 ⟨k.val - 224, by omega⟩
  have v := k.isLt; omega

private lemma cv4 (k : Fin 729) : coverOK 4 (el 4 k.val) := by
  by_cases h0 : k.val < 32
  · have eq : k.val = 0 + (k.val - 0) := by omega
    rw [eq]; exact cov4x0 ⟨k.val - 0, by omega⟩
  by_cases h32 : k.val < 64
  · have eq : k.val = 32 + (k.val - 32) := by omega
    rw [eq]; exact cov4x32 ⟨k.val - 32, by omega⟩
  by_cases h64 : k.val < 96
  · have eq : k.val = 64 + (k.val - 64) := by omega
    rw [eq]; exact cov4x64 ⟨k.val - 64, by omega⟩
  by_cases h96 : k.val < 128
  · have eq : k.val = 96 + (k.val - 96) := by omega
    rw [eq]; exact cov4x96 ⟨k.val - 96, by omega⟩
  by_cases h128 : k.val < 160
  · have eq : k.val = 128 + (k.val - 128) := by omega
    rw [eq]; exact cov4x128 ⟨k.val - 128, by omega⟩
  by_cases h160 : k.val < 192
  · have eq : k.val = 160 + (k.val - 160) := by omega
    rw [eq]; exact cov4x160 ⟨k.val - 160, by omega⟩
  by_cases h192 : k.val < 224
  · have eq : k.val = 192 + (k.val - 192) := by omega
    rw [eq]; exact cov4x192 ⟨k.val - 192, by omega⟩
  by_cases h224 : k.val < 256
  · have eq : k.val = 224 + (k.val - 224) := by omega
    rw [eq]; exact cov4x224 ⟨k.val - 224, by omega⟩
  by_cases h256 : k.val < 288
  · have eq : k.val = 256 + (k.val - 256) := by omega
    rw [eq]; exact cov4x256 ⟨k.val - 256, by omega⟩
  by_cases h288 : k.val < 320
  · have eq : k.val = 288 + (k.val - 288) := by omega
    rw [eq]; exact cov4x288 ⟨k.val - 288, by omega⟩
  by_cases h320 : k.val < 352
  · have eq : k.val = 320 + (k.val - 320) := by omega
    rw [eq]; exact cov4x320 ⟨k.val - 320, by omega⟩
  by_cases h352 : k.val < 384
  · have eq : k.val = 352 + (k.val - 352) := by omega
    rw [eq]; exact cov4x352 ⟨k.val - 352, by omega⟩
  by_cases h384 : k.val < 416
  · have eq : k.val = 384 + (k.val - 384) := by omega
    rw [eq]; exact cov4x384 ⟨k.val - 384, by omega⟩
  by_cases h416 : k.val < 448
  · have eq : k.val = 416 + (k.val - 416) := by omega
    rw [eq]; exact cov4x416 ⟨k.val - 416, by omega⟩
  by_cases h448 : k.val < 480
  · have eq : k.val = 448 + (k.val - 448) := by omega
    rw [eq]; exact cov4x448 ⟨k.val - 448, by omega⟩
  by_cases h480 : k.val < 512
  · have eq : k.val = 480 + (k.val - 480) := by omega
    rw [eq]; exact cov4x480 ⟨k.val - 480, by omega⟩
  by_cases h512 : k.val < 544
  · have eq : k.val = 512 + (k.val - 512) := by omega
    rw [eq]; exact cov4x512 ⟨k.val - 512, by omega⟩
  by_cases h544 : k.val < 576
  · have eq : k.val = 544 + (k.val - 544) := by omega
    rw [eq]; exact cov4x544 ⟨k.val - 544, by omega⟩
  by_cases h576 : k.val < 608
  · have eq : k.val = 576 + (k.val - 576) := by omega
    rw [eq]; exact cov4x576 ⟨k.val - 576, by omega⟩
  by_cases h608 : k.val < 640
  · have eq : k.val = 608 + (k.val - 608) := by omega
    rw [eq]; exact cov4x608 ⟨k.val - 608, by omega⟩
  by_cases h640 : k.val < 672
  · have eq : k.val = 640 + (k.val - 640) := by omega
    rw [eq]; exact cov4x640 ⟨k.val - 640, by omega⟩
  by_cases h672 : k.val < 704
  · have eq : k.val = 672 + (k.val - 672) := by omega
    rw [eq]; exact cov4x672 ⟨k.val - 672, by omega⟩
  by_cases h704 : k.val < 729
  · have eq : k.val = 704 + (k.val - 704) := by omega
    rw [eq]; exact cov4x704 ⟨k.val - 704, by omega⟩
  have v := k.isLt; omega

private lemma coverFacts (i : I) (x : Pt i) : coverOK i x := by
  have ok : ∀ i : I, ∀ x : Pt i, el i (ix x) = x ∧ ix x < 3 ^ e i := by decide +kernel
  obtain ⟨h, hb⟩ := ok i x; rw [← h]; let k : Fin (3 ^ e i) := ⟨ix x, hb⟩
  change coverOK i (el i k.val); fin_cases i
  · exact cv0 k
  · exact cv1 k
  · exact cv2 k
  · exact cv3 k
  · exact cv4 k

private lemma distinct : ∀ i : I, Function.Injective (fun p : Pid i => psD i p.val) := by
  decide +kernel

private lemma pDeg (i : I) (p : Pid i) : (prime i p).natDegree = e i :=
  ((monP _).2).trans (rootFacts i p).1

private noncomputable def localIso (i : I) (p : Pid i) : AdjoinRoot (prime i p) ≃+* Q i := by
  let t := val i (root i p)
  have zero : aeval t (prime i p) = 0 := by
    rw [prime, evalMon, (rootFacts i p).2.1, vzero]
  let f := AdjoinRoot.lift (algebraMap K (Q i)) t zero
  have mapP (l : K[X]) : f (AdjoinRoot.mk _ l) = aeval t l := AdjoinRoot.lift_mk zero _
  have hv : f (AdjoinRoot.mk _ (lowPoly (betaD i p.val))) = g i := by
    rw [mapP, evalLow, (rootFacts i p).2.2]
    simpa only [pow_one, show Fin.ofNat (m i) 1 = (1 : Ex i) by rfl] using power i 1
  have surj : Function.Surjective f := by
    intro y; obtain ⟨v, rfl⟩ := onto i y
    cases v with
    | none => exact ⟨0, (map_zero f).trans (vzero i).symm⟩
    | some k =>
      refine ⟨(AdjoinRoot.mk _ (lowPoly (betaD i p.val))) ^ k.val, ?_⟩
      rw [map_pow, hv, ← power]; simp
  let B := (AdjoinRoot.powerBasis' (monP (psD i p.val)).1).basis
  have finiteA : Finite (AdjoinRoot (prime i p)) :=
    Finite.of_equiv _ B.equivFun.toEquiv.symm
  apply RingEquiv.ofBijective f; apply (Nat.bijective_iff_surjective_and_card _).2
  refine ⟨surj, ?_⟩; have eq := Nat.card_congr B.equivFun.toEquiv
  change
    Nat.card (AdjoinRoot (prime i p)) = Nat.card (Fin ((prime i p).natDegree) → K) at eq
  rw [eq, Nat.card_fun, Nat.card_fin, Nat.card_zmod, pDeg, Nat.card_eq_fintype_card,
    cardQ]

private lemma isoMk (i : I) (p : Pid i) (v : K[X]) :
    localIso i p (AdjoinRoot.mk _ v) = aeval (val i (root i p)) v := by
  have zero : aeval (val i (root i p)) (prime i p) = 0 := by
    rw [prime, evalMon, (rootFacts i p).2.1, vzero]
  exact AdjoinRoot.lift_mk zero _

private lemma irred (i : I) (p : Pid i) : Irreducible (prime i p) := by
  let E := localIso i p
  have test (f : K[X]) : prime i p ∣ f ↔ E (AdjoinRoot.mk _ f) = 0 := by
    rw [← AdjoinRoot.mk_eq_zero, ← map_zero E, E.injective.eq_iff]
  apply Prime.irreducible; refine ⟨(monP _).1.ne_zero, ?_, ?_⟩
  · intro h; have v := natDegree_eq_zero_of_isUnit h; rw [pDeg] at v; unfold e at v; omega
  · intro a b h; rw [test, map_mul, map_mul, mul_eq_zero] at h
    exact h.imp (test _).2 (test _).2

private lemma exhaust (i : I) (p : K[X]) (d : p.natDegree = e i) (mp : p.Monic)
    (ip : Irreducible p) : ∃ j : Pid i, prime i j = p := by
  let _ : Fact (Irreducible p) := ⟨ip⟩; let B := (AdjoinRoot.powerBasis' mp).basis
  let _ : Fintype (AdjoinRoot p) := Fintype.ofEquiv _ B.equivFun.toEquiv.symm
  have h : Fintype.card (AdjoinRoot p) = Fintype.card (Q i) := by
    rw [Fintype.card_congr B.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, cardQ]
    change 3 ^ p.natDegree = _; rw [d]
  let φ := FiniteField.algEquivOfCardEq (K := AdjoinRoot p) (K' := Q i) 3 h
  obtain ⟨x, hx⟩ := onto i (φ (AdjoinRoot.root p)); let f := monPoly (cover i x)
  have v : aeval (val i x) f = 0 := by rw [evalMon, (coverFacts i x).2.1, vzero]
  have dv : p ∣ f := by
    apply AdjoinRoot.mk_eq_zero.mp; apply φ.injective
    rw [map_zero, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, ← hx]; exact v
  have le : f.natDegree ≤ p.natDegree := by rw [d, (monP _).2]; exact (coverFacts i x).1
  have eq : f = p := eq_of_monic_of_dvd_of_natDegree_le mp (monP _).1 dv le
  have deg : (cover i x).length = e i := by
    rw [← (monP _).2, ← d]
    exact congrArg natDegree eq
  exact ⟨coverIdx i x, by change monPoly _ = p; rw [← (coverFacts i x).2.2 deg]; exact eq⟩

private abbrev T :=
  Fin 4

private def dcode (i : I) (p : Pid i) (j : T) : Pt i :=
  let t := root i p
  let u := some (0 : Ex i)
  let neg := base i 2
  (![u, add u t, add u (mult neg t), add u (mult neg (mult t t))] : T → Pt i) j

private def cubic {i : I} (t x : Pt i) : Pt i :=
  let t2 := mult t t
  let x2 := mult x x
  add (add (mult x2 x) (mult t2 x2)) (mult t2 t)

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

private def sumSign (i : I) (p : Pid i) : ℤ :=
  (List.finRange (m i)).foldl (fun a x => a + sign (cubic (root i p) (some x)))
    (sign (cubic (root i p) none))

private def shiftr0x0 : Array ℕ :=
  #[4, 1, 7, 3, 8, 4, 5, 4]

private def shiftr0 : Array (Array ℕ) :=
  #[shiftr0x0]

private def shiftr1x0 : Array ℕ :=
  #[13, 20, 11, 8, 20, 24, 7, 17, 9, 24, 24, 23, 8, 26, 0, 20, 0, 5, 21, 8, 3, 25, 0, 19,
    1, 15]

private def shiftr1 : Array (Array ℕ) :=
  #[shiftr1x0]

private def shiftr2x0 : Array ℕ :=
  #[40, 55, 28, 5, 21, 4, 4, 39, 75, 15, 10, 54, 63, 67, 47, 12, 10, 36, 12, 6, 70, 37,
    19, 53, 65, 73, 6, 45, 7, 13, 30, 49]

private def shiftr2x32 : Array ℕ :=
  #[30, 2, 33, 51, 29, 43, 11, 41, 80, 6, 61, 18, 9, 36, 23, 77, 30, 54, 40, 28, 27, 70,
    36, 28, 25, 18, 69, 12, 50, 71, 2, 31]

private def shiftr2x64 : Array ℕ :=
  #[10, 17, 57, 2, 3, 79, 40, 50, 35, 4, 54, 59, 1, 70, 18, 50]

private def shiftr2 : Array (Array ℕ) :=
  #[shiftr2x0, shiftr2x32, shiftr2x64]

private def shiftr3x0 : Array ℕ :=
  #[121, 176, 202, 44, 65, 14, 122, 151, 167, 132, 63, 160, 195, 53, 236, 42, 160, 166,
    124, 201, 34, 211, 157, 148, 17, 9, 41, 154, 7, 103, 189, 37]

private def shiftr3x32 : Array ℕ :=
  #[34, 238, 89, 55, 101, 91, 185, 159, 38, 58, 224, 147, 181, 126, 64, 169, 238, 100,
    233, 14, 224, 228, 130, 206, 192, 119, 155, 207, 102, 132, 132, 149]

private def shiftr3x64 : Array ℕ :=
  #[75, 220, 229, 193, 79, 202, 200, 228, 51, 11, 220, 27, 136, 35, 123, 77, 64, 220, 183,
    131, 21, 179, 134, 67, 133, 3, 83, 93, 191, 111, 174, 49]

private def shiftr3x96 : Array ℕ :=
  #[102, 114, 236, 230, 213, 44, 25, 145, 228, 165, 126, 187, 61, 221, 125, 31, 58, 38,
    71, 129, 42, 235, 100, 43, 114, 242, 240, 174, 236, 134, 188, 38]

private def shiftr3x128 : Array ℕ :=
  #[227, 199, 224, 202, 59, 160, 5, 136, 80, 124, 192, 114, 241, 23, 197, 219, 230, 113,
    106, 58, 188, 130, 215, 122, 117, 42, 177, 116, 188, 238, 85, 200]

private def shiftr3x160 : Array ℕ :=
  #[15, 57, 148, 166, 217, 134, 240, 136, 92, 130, 175, 115, 92, 99, 223, 100, 141, 137,
    239, 76, 64, 69, 44, 154, 107, 76, 154, 173, 102, 205, 206, 1]

private def shiftr3x192 : Array ℕ :=
  #[225, 97, 240, 176, 76, 143, 203, 174, 14, 95, 80, 206, 237, 148, 163, 122, 161, 73,
    116, 124, 39, 200, 109, 19, 153, 126, 139, 33, 47, 106, 176, 106]

private def shiftr3x224 : Array ℕ :=
  #[34, 81, 80, 209, 166, 230, 135, 105, 13, 87, 127, 116, 92, 231, 45, 29, 192, 171]

private def shiftr3 : Array (Array ℕ) :=
  #[shiftr3x0, shiftr3x32, shiftr3x64, shiftr3x96, shiftr3x128, shiftr3x160, shiftr3x192,
    shiftr3x224]

private def shiftr4x0 : Array ℕ :=
  #[364, 196, 249, 588, 697, 403, 19, 578, 621, 308, 343, 472, 635, 426, 494, 481, 556,
    169, 57, 340, 114, 278, 36, 397, 407, 653, 275, 196, 560, 427, 301, 389]

private def shiftr4x32 : Array ℕ :=
  #[633, 688, 194, 243, 449, 506, 59, 550, 613, 497, 26, 194, 55, 715, 555, 271, 212, 587,
    359, 507, 578, 424, 171, 609, 308, 292, 428, 328, 342, 36, 569, 106]

private def shiftr4x64 : Array ℕ :=
  #[366, 126, 108, 166, 537, 463, 307, 72, 493, 373, 595, 503, 467, 412, 97, 252, 469,
    588, 119, 604, 224, 218, 547, 553, 526, 365, 175, 364, 340, 439, 354, 219]

private def shiftr4x96 : Array ℕ :=
  #[443, 265, 341, 608, 148, 278, 582, 72, 120, 1, 31, 334, 619, 311, 636, 62, 560, 71,
    177, 405, 317, 194, 274, 723, 383, 725, 428, 35, 258, 663, 78, 515]

private def shiftr4x128 : Array ℕ :=
  #[41, 582, 479, 415, 165, 498, 186, 689, 347, 120, 209, 461, 672, 85, 122, 393, 636,
    201, 420, 305, 526, 62, 349, 380, 414, 65, 157, 51, 278, 483, 488, 544]

private def shiftr4x160 : Array ℕ :=
  #[700, 303, 513, 376, 498, 371, 411, 111, 196, 14, 147, 148, 604, 678, 556, 323, 409,
    256, 532, 491, 298, 318, 273, 108, 571, 423, 251, 244, 378, 318, 142, 244]

private def shiftr4x192 : Array ℕ :=
  #[370, 15, 382, 378, 476, 297, 324, 648, 43, 498, 182, 528, 155, 78, 514, 661, 352, 167,
    193, 400, 688, 216, 39, 63, 23, 9, 75, 391, 551, 419, 329, 11]

private def shiftr4x224 : Array ℕ :=
  #[252, 53, 279, 12, 673, 340, 199, 508, 643, 94, 291, 94, 490, 28, 384, 139, 679, 126,
    565, 308, 475, 678, 357, 142, 428, 356, 12, 703, 672, 615, 550, 654]

private def shiftr4x256 : Array ℕ :=
  #[447, 550, 185, 681, 678, 203, 628, 12, 122, 298, 345, 367, 641, 84, 525, 558, 418,
    364, 118, 331, 292, 24, 253, 589, 672, 135, 334, 727, 86, 657, 645, 166]

private def shiftr4x288 : Array ℕ :=
  #[601, 639, 526, 67, 418, 612, 295, 161, 476, 368, 137, 490, 444, 593, 420, 106, 433,
    324, 290, 5, 644, 216, 546, 26, 360, 376, 13, 3, 669, 489, 93, 356]

private def shiftr4x320 : Array ℕ :=
  #[457, 274, 128, 42, 401, 290, 4, 205, 149, 227, 452, 342, 699, 186, 282, 8, 224, 485,
    215, 213, 382, 539, 531, 683, 387, 487, 182, 368, 223, 604, 528, 582]

private def shiftr4x352 : Array ℕ :=
  #[535, 114, 94, 647, 370, 713, 546, 444, 421, 701, 182, 719, 728, 360, 556, 352, 77,
    105, 212, 384, 46, 328, 508, 533, 231, 283, 234, 315, 667, 89, 636, 218]

private def shiftr4x384 : Array ℕ :=
  #[123, 424, 277, 290, 138, 702, 709, 256, 0, 517, 68, 705, 495, 143, 258, 38, 693, 26,
    558, 121, 237, 611, 702, 125, 313, 217, 687, 360, 545, 612, 627, 267]

private def shiftr4x416 : Array ℕ :=
  #[256, 655, 452, 127, 560, 654, 216, 255, 369, 47, 366, 544, 400, 451, 103, 339, 452,
    142, 281, 603, 414, 68, 532, 650, 617, 187, 671, 688, 122, 40, 380, 186]

private def shiftr4x448 : Array ℕ :=
  #[0, 650, 319, 95, 368, 412, 204, 455, 514, 659, 631, 195, 29, 488, 471, 429, 258, 153,
    46, 354, 106, 114, 351, 721, 623, 107, 8, 78, 140, 176, 218, 567]

private def shiftr4x480 : Array ℕ :=
  #[644, 363, 583, 181, 711, 549, 83, 377, 207, 400, 650, 299, 38, 375, 577, 385, 211, 81,
    505, 651, 261, 333, 605, 384, 588, 352, 675, 42, 179, 24, 441, 380]

private def shiftr4x512 : Array ℕ :=
  #[399, 444, 425, 607, 356, 73, 599, 578, 40, 354, 212, 509, 591, 241, 628, 221, 499,
    381, 62, 40, 224, 131, 140, 506, 138, 17, 648, 101, 166, 37, 49, 226]

private def shiftr4x544 : Array ℕ :=
  #[379, 649, 91, 141, 126, 324, 370, 99, 257, 176, 414, 541, 472, 21, 25, 625, 84, 4,
    309, 274, 406, 289, 431, 226, 628, 477, 426, 426, 226, 4, 115, 28]

private def shiftr4x576 : Array ℕ :=
  #[382, 353, 327, 45, 514, 298, 418, 204, 644, 406, 140, 108, 700, 494, 247, 163, 395,
    14, 244, 561, 233, 488, 557, 665, 129, 608, 176, 38, 366, 148, 546, 120]

private def shiftr4x608 : Array ℕ :=
  #[511, 128, 412, 337, 465, 558, 335, 234, 0, 235, 86, 494, 79, 527, 229, 204, 328, 285,
    72, 501, 376, 113, 579, 508, 691, 472, 612, 702, 608, 637, 453, 648]

private def shiftr4x640 : Array ℕ :=
  #[86, 118, 117, 521, 532, 189, 437, 183, 69, 585, 435, 27, 87, 128, 225, 8, 133, 445,
    685, 118, 197, 559, 506, 529, 46, 519, 259, 459, 42, 33, 138, 7]

private def shiftr4x672 : Array ℕ :=
  #[28, 334, 629, 159, 318, 252, 109, 342, 700, 36, 325, 490, 563, 707, 544, 292, 413,
    355, 597, 321, 269, 68, 24, 523, 473, 234, 151, 282, 420, 61, 145, 528]

private def shiftr4x704 : Array ℕ :=
  #[287, 282, 654, 173, 14, 245, 695, 84, 476, 406, 424, 361, 575, 417, 293, 263, 581,
    543, 717, 378, 677, 573, 239, 191]

private def shiftr4 : Array (Array ℕ) :=
  #[shiftr4x0, shiftr4x32, shiftr4x64, shiftr4x96, shiftr4x128, shiftr4x160, shiftr4x192,
    shiftr4x224, shiftr4x256, shiftr4x288, shiftr4x320, shiftr4x352, shiftr4x384,
    shiftr4x416, shiftr4x448, shiftr4x480, shiftr4x512, shiftr4x544, shiftr4x576,
    shiftr4x608, shiftr4x640, shiftr4x672, shiftr4x704]

private def shiftVal (i : I) (n : ℕ) : ℕ :=
  ((![shiftr0, shiftr1, shiftr2, shiftr3, shiftr4] i).getD (n / 32) #[]).getD (n % 32) 0

private def sgnr0x0 : Array ℤ :=
  #[1, -1, -1, -1, 0, 1, -1, 1]

private def sgnr0 : Array (Array ℤ) :=
  #[sgnr0x0]

private def sgnr1x0 : Array ℤ :=
  #[-1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 0, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1,
    -1]

private def sgnr1 : Array (Array ℤ) :=
  #[sgnr1x0]

private def sgnr2x0 : Array ℤ :=
  #[1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1,
    -1, -1, 1, -1, -1, -1, 1, -1]

private def sgnr2x32 : Array ℤ :=
  #[1, 1, -1, -1, -1, -1, -1, -1, 0, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1,
    1, -1, 1, 1, -1, 1, -1]

private def sgnr2x64 : Array ℤ :=
  #[1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1]

private def sgnr2 : Array (Array ℤ) :=
  #[sgnr2x0, sgnr2x32, sgnr2x64]

private def sgnr3x0 : Array ℤ :=
  #[-1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1,
    -1, -1, 1, -1, -1, -1, -1]

private def sgnr3x32 : Array ℤ :=
  #[1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1,
    -1, -1, -1, 1, 1, 1, -1]

private def sgnr3x64 : Array ℤ :=
  #[-1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1,
    -1, -1, -1, -1, -1, -1, 1, -1]

private def sgnr3x96 : Array ℤ :=
  #[1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1,
    1, 0, 1, 1, 1, 1, 1, 1]

private def sgnr3x128 : Array ℤ :=
  #[-1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1,
    1, -1, 1, 1, 1, -1, 1]

private def sgnr3x160 : Array ℤ :=
  #[-1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1,
    1, 1, -1, 1, -1, 1, -1]

private def sgnr3x192 : Array ℤ :=
  #[-1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1,
    -1, 1, -1, -1, -1, 1, 1, 1]

private def sgnr3x224 : Array ℤ :=
  #[1, -1, 1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1]

private def sgnr3 : Array (Array ℤ) :=
  #[sgnr3x0, sgnr3x32, sgnr3x64, sgnr3x96, sgnr3x128, sgnr3x160, sgnr3x192, sgnr3x224]

private def sgnr4x0 : Array ℤ :=
  #[1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1,
    -1, -1, 1, 1, -1, -1, -1]

private def sgnr4x32 : Array ℤ :=
  #[-1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1,
    1, 1, 1, 1, 1, 1, -1, 1]

private def sgnr4x64 : Array ℤ :=
  #[1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1,
    1, -1, -1, 1, 1, -1, 1, -1]

private def sgnr4x96 : Array ℤ :=
  #[-1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1,
    -1, -1, 1, -1, 1, -1, 1, -1]

private def sgnr4x128 : Array ℤ :=
  #[-1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1,
    1, -1, -1, -1, 1, -1, 1, 1]

private def sgnr4x160 : Array ℤ :=
  #[1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1,
    -1, -1, 1, 1, 1, 1, 1]

private def sgnr4x192 : Array ℤ :=
  #[1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1]

private def sgnr4x224 : Array ℤ :=
  #[1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1,
    1, 1, -1, 1, -1, 1, 1]

private def sgnr4x256 : Array ℤ :=
  #[-1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1,
    -1, 1, -1, 1, -1, -1, 1]

private def sgnr4x288 : Array ℤ :=
  #[-1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1,
    -1, -1, -1, -1, -1, 1]

private def sgnr4x320 : Array ℤ :=
  #[-1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1,
    -1, -1, 1, 1, -1, 1, 1, 1]

private def sgnr4x352 : Array ℤ :=
  #[-1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 0, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1,
    -1, 1, -1, -1, -1, 1, 1]

private def sgnr4x384 : Array ℤ :=
  #[-1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1,
    -1, -1, -1, 1, -1, 1, -1, -1]

private def sgnr4x416 : Array ℤ :=
  #[1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1,
    -1, -1, 1, 1, 1, 1, 1]

private def sgnr4x448 : Array ℤ :=
  #[1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1,
    -1, -1, 1, 1, 1, 1, 1, -1]

private def sgnr4x480 : Array ℤ :=
  #[1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, 1, 1, 1, -1, 1, -1, 1, -1, 1]

private def sgnr4x512 : Array ℤ :=
  #[-1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1,
    -1, 1, -1, 1, -1, -1, 1]

private def sgnr4x544 : Array ℤ :=
  #[-1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1,
    1, -1, 1, 1, 1, 1, -1, 1]

private def sgnr4x576 : Array ℤ :=
  #[1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1, -1,
    1, 1, 1, 1, 1, 1, 1]

private def sgnr4x608 : Array ℤ :=
  #[-1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1,
    -1, 1, 1, 1, 1, -1, -1, 1]

private def sgnr4x640 : Array ℤ :=
  #[1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1,
    -1, 1, -1, -1, -1, 1, -1, 1, -1]

private def sgnr4x672 : Array ℤ :=
  #[1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1,
    -1, 1, -1, 1, 1, -1, -1, 1]

private def sgnr4x704 : Array ℤ :=
  #[-1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1,
    -1]

private def sgnr4 : Array (Array ℤ) :=
  #[sgnr4x0, sgnr4x32, sgnr4x64, sgnr4x96, sgnr4x128, sgnr4x160, sgnr4x192, sgnr4x224,
    sgnr4x256, sgnr4x288, sgnr4x320, sgnr4x352, sgnr4x384, sgnr4x416, sgnr4x448,
    sgnr4x480, sgnr4x512, sgnr4x544, sgnr4x576, sgnr4x608, sgnr4x640, sgnr4x672,
    sgnr4x704]

private def sgnVal (i : I) (n : ℕ) : ℤ :=
  ((![sgnr0, sgnr1, sgnr2, sgnr3, sgnr4] i).getD (n / 32) #[]).getD (n % 32) 0

private def cubeExp (i : I) (p : Pid i) : ℕ :=
  (3 * (tD i p.val - 1)) % m i

private def cubSign (i : I) (p : Pid i) : ℤ :=
  if cubeExp i p % 2 = 0 then 1 else -1

private def shSign (i : I) (r u : ℕ) : ℤ :=
  let h := shiftVal i u
  if h = m i then 1 else sgnVal i ((r + h) % m i)

private def quick (i : I) (p : Pid i) : ℤ :=
  let r := cubeExp i p
  cubSign i p * ((List.range (m i)).foldl (fun acc u => acc + shSign i r u) 1)

private def H {i : I} (x : Pt i) : Pt i :=
  mult (mult x x) (add (some 0) x)

private lemma hc :
    ∀ i : I,
      ∀ k : Ex i,
        H (some k) =
            (if shiftVal i k.val = m i then none
            else some (Fin.ofNat (m i) (shiftVal i k.val))) ∧
          shiftVal i k.val ≤ m i ∧ sgnVal i k.val = sign (zech i k) :=
  by decide +kernel

private lemma tc :
    ∀ i : I,
      ∀ p : Pid i,
        let q := root i p
        q ≠ none ∧
          mult (mult q q) q = some (Fin.ofNat (m i) (cubeExp i p)) ∧ cubeExp i p < m i :=
  by decide +kernel

private lemma signMul (i : I) (x y : Pt i) : sign (mult x y) = sign x * sign y := by
  cases x with
  | none => simp [mult, sign]
  | some x =>
    cases y with
    | none => simp [mult, sign]
    | some y =>
      have even := (by decide +kernel : ∀ i : I, m i = 2 * (m i / 2)) i
      have hx := x.isLt; have hy := y.isLt
      change
        (if (x + y).val % 2 = 0 then (1 : ℤ) else -1) =
          (if x.val % 2 = 0 then 1 else -1) * (if y.val % 2 = 0 then 1 else -1)
      rw [Fin.val_add]; by_cases h : x.val + y.val < m i
      · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
      · rw [Nat.mod_eq_sub_mod (by omega : m i ≤ x.val + y.val),
          Nat.mod_eq_of_lt (by omega : x.val + y.val - m i < m i)]
        split_ifs <;> omega

private lemma cubicVal (i : I) (t x : Pt i) :
    val i (cubic t x) = val i x ^ 3 + val i t ^ 2 * val i x ^ 2 + val i t ^ 3 := by
  simp only [cubic, vAdd, vMul]; ring

private lemma translated (i : I) (p : Pid i) (u : Pt i) :
    let t := root i p
    let t2 := mult t t
    let t3 := mult t2 t
    cubic t (mult t2 u) = mult t3 (add (some 0) (mult t3 (H u))) := by
  intro t t2 t3; apply inj i; rw [cubicVal]; simp only [t2, t3, H, vMul, vAdd, vone]
  ring

private lemma sVal (i : I) (r : Ex i) (u : Ex i) :
    sign (add (some 0) (mult (some r) (H (some u)))) = shSign i r.val u.val := by
  change
    _ = if shiftVal i u.val = m i then 1 else sgnVal i ((r.val + shiftVal i u.val) % m i)
  have h := hc i u; rw [h.1]; split_ifs with z
  · rfl
  · let y : Ex i := Fin.ofNat (m i) (shiftVal i u.val)
    have yy : y.val = shiftVal i u.val := Nat.mod_eq_of_lt (lt_of_le_of_ne h.2.1 z)
    change sign (mult (some 0) (zech i ((r + y) - 0))) = _; rw [sub_zero]
    have unit (v : Pt i) : mult (some 0) v = v := by cases v <;> simp [mult]
    rw [unit, ← (hc i (r + y)).2.2, Fin.val_add, yy]

private lemma quickEq (i : I) (p : Pid i) : sumSign i p = quick i p := by
  have sumT : sumSign i p = ∑ x : Pt i, sign (cubic (root i p) x) := by
    let v := fun x : Ex i => sign (cubic (root i p) (some x))
    have eq (l : List (Ex i)) (a : ℤ) :
      l.foldl (fun a x => a + v x) a = a + (l.map v).sum := by
      induction l generalizing a with
      | nil => simp
      | cons j l ih => simp [ih, add_assoc]
    rw [Fintype.sum_option]; change (List.finRange _).foldl _ _ = _; rw [eq]; congr 1
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (tc i p).1
  let t2 := mult (root i p) (root i p); let f := mult t2
  have bij : Function.Bijective f := by
    have vv (u : Pt i) :
      mult (some (-(a + a))) (f u) = u ∧ f (mult (some (-(a + a))) u) = u := by
      cases u <;> simp [f, t2, ha, mult, ← add_assoc]
    exact
      ⟨fun x y h =>
        (vv x).1.symm.trans ((congrArg (mult (some (-(a + a)))) h).trans (vv y).1),
        fun y => ⟨_, (vv y).2⟩⟩
  let r : Ex i := Fin.ofNat (m i) (cubeExp i p)
  have rv : r.val = cubeExp i p := Nat.mod_eq_of_lt (tc i p).2.2
  have h (u : Pt i) :
    sign (cubic (root i p) (f u)) =
      cubSign i p * sign (add (some 0) (mult (some r) (H u))) := by
    rw [show cubic (root i p) (f u) = _ from translated i p u, (tc i p).2.1, signMul]
    change
      (if r.val % 2 = 0 then 1 else -1) * _ = (if cubeExp i p % 2 = 0 then 1 else -1) * _
    rw [rv]
  rw [sumT, ←
    Equiv.sum_comp (Equiv.ofBijective f bij) (fun x => sign (cubic (root i p) x))]
  change (∑ u : Pt i, sign (cubic (root i p) (f u))) = _; simp_rw [h]
  rw [← mul_sum, Fintype.sum_option]
  change
    cubSign i p * (1 + ∑ u : Ex i, sign (add (some 0) (mult (some r) (H (some u))))) = _
  simp_rw [sVal, rv]; unfold quick; congr 1
  have eq (l : List ℕ) (a : ℤ) :
    l.foldl (fun acc u => acc + shSign i (cubeExp i p) u) a =
      a + (l.map (shSign i (cubeExp i p))).sum := by
    induction l generalizing a with
    | nil => simp
    | cons b l ih => simp [ih, add_assoc]
  rw [eq, Fin.sum_univ_eq_sum_range]; congr 1

private def goodTrace (i : I) (p : Pid i) : Prop :=
  quick i p = -axD i p.val ∧ ∀ j : T, dcode i p j ≠ none

private instance instTr (i : I) (p : Pid i) : Decidable (goodTrace i p) := by
  unfold goodTrace; infer_instance

private lemma tr0x0 : goodTrace 0 0 := by decide +kernel

private lemma tr0x1 : goodTrace 0 1 := by decide +kernel

private lemma tr0x2 : goodTrace 0 2 := by decide +kernel

private lemma tr0 (p : Pid 0) : goodTrace 0 p := by
  fin_cases p
  · exact tr0x0
  · exact tr0x1
  · exact tr0x2

private lemma tr1x0 : goodTrace 1 0 := by decide +kernel

private lemma tr1x1 : goodTrace 1 1 := by decide +kernel

private lemma tr1x2 : goodTrace 1 2 := by decide +kernel

private lemma tr1x3 : goodTrace 1 3 := by decide +kernel

private lemma tr1x4 : goodTrace 1 4 := by decide +kernel

private lemma tr1x5 : goodTrace 1 5 := by decide +kernel

private lemma tr1x6 : goodTrace 1 6 := by decide +kernel

private lemma tr1x7 : goodTrace 1 7 := by decide +kernel

private lemma tr1 (p : Pid 1) : goodTrace 1 p := by
  fin_cases p
  · exact tr1x0
  · exact tr1x1
  · exact tr1x2
  · exact tr1x3
  · exact tr1x4
  · exact tr1x5
  · exact tr1x6
  · exact tr1x7

private lemma tr2x0 : goodTrace 2 0 := by decide +kernel

private lemma tr2x1 : goodTrace 2 1 := by decide +kernel

private lemma tr2x2 : goodTrace 2 2 := by decide +kernel

private lemma tr2x3 : goodTrace 2 3 := by decide +kernel

private lemma tr2x4 : goodTrace 2 4 := by decide +kernel

private lemma tr2x5 : goodTrace 2 5 := by decide +kernel

private lemma tr2x6 : goodTrace 2 6 := by decide +kernel

private lemma tr2x7 : goodTrace 2 7 := by decide +kernel

private lemma tr2x8 : goodTrace 2 8 := by decide +kernel

private lemma tr2x9 : goodTrace 2 9 := by decide +kernel

private lemma tr2x10 : goodTrace 2 10 := by decide +kernel

private lemma tr2x11 : goodTrace 2 11 := by decide +kernel

private lemma tr2x12 : goodTrace 2 12 := by decide +kernel

private lemma tr2x13 : goodTrace 2 13 := by decide +kernel

private lemma tr2x14 : goodTrace 2 14 := by decide +kernel

private lemma tr2x15 : goodTrace 2 15 := by decide +kernel

private lemma tr2x16 : goodTrace 2 16 := by decide +kernel

private lemma tr2x17 : goodTrace 2 17 := by decide +kernel

private lemma tr2 (p : Pid 2) : goodTrace 2 p := by
  fin_cases p
  · exact tr2x0
  · exact tr2x1
  · exact tr2x2
  · exact tr2x3
  · exact tr2x4
  · exact tr2x5
  · exact tr2x6
  · exact tr2x7
  · exact tr2x8
  · exact tr2x9
  · exact tr2x10
  · exact tr2x11
  · exact tr2x12
  · exact tr2x13
  · exact tr2x14
  · exact tr2x15
  · exact tr2x16
  · exact tr2x17

private lemma tr3x0 : goodTrace 3 0 := by decide +kernel

private lemma tr3x1 : goodTrace 3 1 := by decide +kernel

private lemma tr3x2 : goodTrace 3 2 := by decide +kernel

private lemma tr3x3 : goodTrace 3 3 := by decide +kernel

private lemma tr3x4 : goodTrace 3 4 := by decide +kernel

private lemma tr3x5 : goodTrace 3 5 := by decide +kernel

private lemma tr3x6 : goodTrace 3 6 := by decide +kernel

private lemma tr3x7 : goodTrace 3 7 := by decide +kernel

private lemma tr3x8 : goodTrace 3 8 := by decide +kernel

private lemma tr3x9 : goodTrace 3 9 := by decide +kernel

private lemma tr3x10 : goodTrace 3 10 := by decide +kernel

private lemma tr3x11 : goodTrace 3 11 := by decide +kernel

private lemma tr3x12 : goodTrace 3 12 := by decide +kernel

private lemma tr3x13 : goodTrace 3 13 := by decide +kernel

private lemma tr3x14 : goodTrace 3 14 := by decide +kernel

private lemma tr3x15 : goodTrace 3 15 := by decide +kernel

private lemma tr3x16 : goodTrace 3 16 := by decide +kernel

private lemma tr3x17 : goodTrace 3 17 := by decide +kernel

private lemma tr3x18 : goodTrace 3 18 := by decide +kernel

private lemma tr3x19 : goodTrace 3 19 := by decide +kernel

private lemma tr3x20 : goodTrace 3 20 := by decide +kernel

private lemma tr3x21 : goodTrace 3 21 := by decide +kernel

private lemma tr3x22 : goodTrace 3 22 := by decide +kernel

private lemma tr3x23 : goodTrace 3 23 := by decide +kernel

private lemma tr3x24 : goodTrace 3 24 := by decide +kernel

private lemma tr3x25 : goodTrace 3 25 := by decide +kernel

private lemma tr3x26 : goodTrace 3 26 := by decide +kernel

private lemma tr3x27 : goodTrace 3 27 := by decide +kernel

private lemma tr3x28 : goodTrace 3 28 := by decide +kernel

private lemma tr3x29 : goodTrace 3 29 := by decide +kernel

private lemma tr3x30 : goodTrace 3 30 := by decide +kernel

private lemma tr3x31 : goodTrace 3 31 := by decide +kernel

private lemma tr3x32 : goodTrace 3 32 := by decide +kernel

private lemma tr3x33 : goodTrace 3 33 := by decide +kernel

private lemma tr3x34 : goodTrace 3 34 := by decide +kernel

private lemma tr3x35 : goodTrace 3 35 := by decide +kernel

private lemma tr3x36 : goodTrace 3 36 := by decide +kernel

private lemma tr3x37 : goodTrace 3 37 := by decide +kernel

private lemma tr3x38 : goodTrace 3 38 := by decide +kernel

private lemma tr3x39 : goodTrace 3 39 := by decide +kernel

private lemma tr3x40 : goodTrace 3 40 := by decide +kernel

private lemma tr3x41 : goodTrace 3 41 := by decide +kernel

private lemma tr3x42 : goodTrace 3 42 := by decide +kernel

private lemma tr3x43 : goodTrace 3 43 := by decide +kernel

private lemma tr3x44 : goodTrace 3 44 := by decide +kernel

private lemma tr3x45 : goodTrace 3 45 := by decide +kernel

private lemma tr3x46 : goodTrace 3 46 := by decide +kernel

private lemma tr3x47 : goodTrace 3 47 := by decide +kernel

private lemma tr3 (p : Pid 3) : goodTrace 3 p := by
  fin_cases p
  · exact tr3x0
  · exact tr3x1
  · exact tr3x2
  · exact tr3x3
  · exact tr3x4
  · exact tr3x5
  · exact tr3x6
  · exact tr3x7
  · exact tr3x8
  · exact tr3x9
  · exact tr3x10
  · exact tr3x11
  · exact tr3x12
  · exact tr3x13
  · exact tr3x14
  · exact tr3x15
  · exact tr3x16
  · exact tr3x17
  · exact tr3x18
  · exact tr3x19
  · exact tr3x20
  · exact tr3x21
  · exact tr3x22
  · exact tr3x23
  · exact tr3x24
  · exact tr3x25
  · exact tr3x26
  · exact tr3x27
  · exact tr3x28
  · exact tr3x29
  · exact tr3x30
  · exact tr3x31
  · exact tr3x32
  · exact tr3x33
  · exact tr3x34
  · exact tr3x35
  · exact tr3x36
  · exact tr3x37
  · exact tr3x38
  · exact tr3x39
  · exact tr3x40
  · exact tr3x41
  · exact tr3x42
  · exact tr3x43
  · exact tr3x44
  · exact tr3x45
  · exact tr3x46
  · exact tr3x47

private lemma tr4x0 : goodTrace 4 0 := by decide +kernel

private lemma tr4x1 : goodTrace 4 1 := by decide +kernel

private lemma tr4x2 : goodTrace 4 2 := by decide +kernel

private lemma tr4x3 : goodTrace 4 3 := by decide +kernel

private lemma tr4x4 : goodTrace 4 4 := by decide +kernel

private lemma tr4x5 : goodTrace 4 5 := by decide +kernel

private lemma tr4x6 : goodTrace 4 6 := by decide +kernel

private lemma tr4x7 : goodTrace 4 7 := by decide +kernel

private lemma tr4x8 : goodTrace 4 8 := by decide +kernel

private lemma tr4x9 : goodTrace 4 9 := by decide +kernel

private lemma tr4x10 : goodTrace 4 10 := by decide +kernel

private lemma tr4x11 : goodTrace 4 11 := by decide +kernel

private lemma tr4x12 : goodTrace 4 12 := by decide +kernel

private lemma tr4x13 : goodTrace 4 13 := by decide +kernel

private lemma tr4x14 : goodTrace 4 14 := by decide +kernel

private lemma tr4x15 : goodTrace 4 15 := by decide +kernel

private lemma tr4x16 : goodTrace 4 16 := by decide +kernel

private lemma tr4x17 : goodTrace 4 17 := by decide +kernel

private lemma tr4x18 : goodTrace 4 18 := by decide +kernel

private lemma tr4x19 : goodTrace 4 19 := by decide +kernel

private lemma tr4x20 : goodTrace 4 20 := by decide +kernel

private lemma tr4x21 : goodTrace 4 21 := by decide +kernel

private lemma tr4x22 : goodTrace 4 22 := by decide +kernel

private lemma tr4x23 : goodTrace 4 23 := by decide +kernel

private lemma tr4x24 : goodTrace 4 24 := by decide +kernel

private lemma tr4x25 : goodTrace 4 25 := by decide +kernel

private lemma tr4x26 : goodTrace 4 26 := by decide +kernel

private lemma tr4x27 : goodTrace 4 27 := by decide +kernel

private lemma tr4x28 : goodTrace 4 28 := by decide +kernel

private lemma tr4x29 : goodTrace 4 29 := by decide +kernel

private lemma tr4x30 : goodTrace 4 30 := by decide +kernel

private lemma tr4x31 : goodTrace 4 31 := by decide +kernel

private lemma tr4x32 : goodTrace 4 32 := by decide +kernel

private lemma tr4x33 : goodTrace 4 33 := by decide +kernel

private lemma tr4x34 : goodTrace 4 34 := by decide +kernel

private lemma tr4x35 : goodTrace 4 35 := by decide +kernel

private lemma tr4x36 : goodTrace 4 36 := by decide +kernel

private lemma tr4x37 : goodTrace 4 37 := by decide +kernel

private lemma tr4x38 : goodTrace 4 38 := by decide +kernel

private lemma tr4x39 : goodTrace 4 39 := by decide +kernel

private lemma tr4x40 : goodTrace 4 40 := by decide +kernel

private lemma tr4x41 : goodTrace 4 41 := by decide +kernel

private lemma tr4x42 : goodTrace 4 42 := by decide +kernel

private lemma tr4x43 : goodTrace 4 43 := by decide +kernel

private lemma tr4x44 : goodTrace 4 44 := by decide +kernel

private lemma tr4x45 : goodTrace 4 45 := by decide +kernel

private lemma tr4x46 : goodTrace 4 46 := by decide +kernel

private lemma tr4x47 : goodTrace 4 47 := by decide +kernel

private lemma tr4x48 : goodTrace 4 48 := by decide +kernel

private lemma tr4x49 : goodTrace 4 49 := by decide +kernel

private lemma tr4x50 : goodTrace 4 50 := by decide +kernel

private lemma tr4x51 : goodTrace 4 51 := by decide +kernel

private lemma tr4x52 : goodTrace 4 52 := by decide +kernel

private lemma tr4x53 : goodTrace 4 53 := by decide +kernel

private lemma tr4x54 : goodTrace 4 54 := by decide +kernel

private lemma tr4x55 : goodTrace 4 55 := by decide +kernel

private lemma tr4x56 : goodTrace 4 56 := by decide +kernel

private lemma tr4x57 : goodTrace 4 57 := by decide +kernel

private lemma tr4x58 : goodTrace 4 58 := by decide +kernel

private lemma tr4x59 : goodTrace 4 59 := by decide +kernel

private lemma tr4x60 : goodTrace 4 60 := by decide +kernel

private lemma tr4x61 : goodTrace 4 61 := by decide +kernel

private lemma tr4x62 : goodTrace 4 62 := by decide +kernel

private lemma tr4x63 : goodTrace 4 63 := by decide +kernel

private lemma tr4x64 : goodTrace 4 64 := by decide +kernel

private lemma tr4x65 : goodTrace 4 65 := by decide +kernel

private lemma tr4x66 : goodTrace 4 66 := by decide +kernel

private lemma tr4x67 : goodTrace 4 67 := by decide +kernel

private lemma tr4x68 : goodTrace 4 68 := by decide +kernel

private lemma tr4x69 : goodTrace 4 69 := by decide +kernel

private lemma tr4x70 : goodTrace 4 70 := by decide +kernel

private lemma tr4x71 : goodTrace 4 71 := by decide +kernel

private lemma tr4x72 : goodTrace 4 72 := by decide +kernel

private lemma tr4x73 : goodTrace 4 73 := by decide +kernel

private lemma tr4x74 : goodTrace 4 74 := by decide +kernel

private lemma tr4x75 : goodTrace 4 75 := by decide +kernel

private lemma tr4x76 : goodTrace 4 76 := by decide +kernel

private lemma tr4x77 : goodTrace 4 77 := by decide +kernel

private lemma tr4x78 : goodTrace 4 78 := by decide +kernel

private lemma tr4x79 : goodTrace 4 79 := by decide +kernel

private lemma tr4x80 : goodTrace 4 80 := by decide +kernel

private lemma tr4x81 : goodTrace 4 81 := by decide +kernel

private lemma tr4x82 : goodTrace 4 82 := by decide +kernel

private lemma tr4x83 : goodTrace 4 83 := by decide +kernel

private lemma tr4x84 : goodTrace 4 84 := by decide +kernel

private lemma tr4x85 : goodTrace 4 85 := by decide +kernel

private lemma tr4x86 : goodTrace 4 86 := by decide +kernel

private lemma tr4x87 : goodTrace 4 87 := by decide +kernel

private lemma tr4x88 : goodTrace 4 88 := by decide +kernel

private lemma tr4x89 : goodTrace 4 89 := by decide +kernel

private lemma tr4x90 : goodTrace 4 90 := by decide +kernel

private lemma tr4x91 : goodTrace 4 91 := by decide +kernel

private lemma tr4x92 : goodTrace 4 92 := by decide +kernel

private lemma tr4x93 : goodTrace 4 93 := by decide +kernel

private lemma tr4x94 : goodTrace 4 94 := by decide +kernel

private lemma tr4x95 : goodTrace 4 95 := by decide +kernel

private lemma tr4x96 : goodTrace 4 96 := by decide +kernel

private lemma tr4x97 : goodTrace 4 97 := by decide +kernel

private lemma tr4x98 : goodTrace 4 98 := by decide +kernel

private lemma tr4x99 : goodTrace 4 99 := by decide +kernel

private lemma tr4x100 : goodTrace 4 100 := by decide +kernel

private lemma tr4x101 : goodTrace 4 101 := by decide +kernel

private lemma tr4x102 : goodTrace 4 102 := by decide +kernel

private lemma tr4x103 : goodTrace 4 103 := by decide +kernel

private lemma tr4x104 : goodTrace 4 104 := by decide +kernel

private lemma tr4x105 : goodTrace 4 105 := by decide +kernel

private lemma tr4x106 : goodTrace 4 106 := by decide +kernel

private lemma tr4x107 : goodTrace 4 107 := by decide +kernel

private lemma tr4x108 : goodTrace 4 108 := by decide +kernel

private lemma tr4x109 : goodTrace 4 109 := by decide +kernel

private lemma tr4x110 : goodTrace 4 110 := by decide +kernel

private lemma tr4x111 : goodTrace 4 111 := by decide +kernel

private lemma tr4x112 : goodTrace 4 112 := by decide +kernel

private lemma tr4x113 : goodTrace 4 113 := by decide +kernel

private lemma tr4x114 : goodTrace 4 114 := by decide +kernel

private lemma tr4x115 : goodTrace 4 115 := by decide +kernel

private lemma tr4 (p : Pid 4) : goodTrace 4 p := by
  fin_cases p
  · exact tr4x0
  · exact tr4x1
  · exact tr4x2
  · exact tr4x3
  · exact tr4x4
  · exact tr4x5
  · exact tr4x6
  · exact tr4x7
  · exact tr4x8
  · exact tr4x9
  · exact tr4x10
  · exact tr4x11
  · exact tr4x12
  · exact tr4x13
  · exact tr4x14
  · exact tr4x15
  · exact tr4x16
  · exact tr4x17
  · exact tr4x18
  · exact tr4x19
  · exact tr4x20
  · exact tr4x21
  · exact tr4x22
  · exact tr4x23
  · exact tr4x24
  · exact tr4x25
  · exact tr4x26
  · exact tr4x27
  · exact tr4x28
  · exact tr4x29
  · exact tr4x30
  · exact tr4x31
  · exact tr4x32
  · exact tr4x33
  · exact tr4x34
  · exact tr4x35
  · exact tr4x36
  · exact tr4x37
  · exact tr4x38
  · exact tr4x39
  · exact tr4x40
  · exact tr4x41
  · exact tr4x42
  · exact tr4x43
  · exact tr4x44
  · exact tr4x45
  · exact tr4x46
  · exact tr4x47
  · exact tr4x48
  · exact tr4x49
  · exact tr4x50
  · exact tr4x51
  · exact tr4x52
  · exact tr4x53
  · exact tr4x54
  · exact tr4x55
  · exact tr4x56
  · exact tr4x57
  · exact tr4x58
  · exact tr4x59
  · exact tr4x60
  · exact tr4x61
  · exact tr4x62
  · exact tr4x63
  · exact tr4x64
  · exact tr4x65
  · exact tr4x66
  · exact tr4x67
  · exact tr4x68
  · exact tr4x69
  · exact tr4x70
  · exact tr4x71
  · exact tr4x72
  · exact tr4x73
  · exact tr4x74
  · exact tr4x75
  · exact tr4x76
  · exact tr4x77
  · exact tr4x78
  · exact tr4x79
  · exact tr4x80
  · exact tr4x81
  · exact tr4x82
  · exact tr4x83
  · exact tr4x84
  · exact tr4x85
  · exact tr4x86
  · exact tr4x87
  · exact tr4x88
  · exact tr4x89
  · exact tr4x90
  · exact tr4x91
  · exact tr4x92
  · exact tr4x93
  · exact tr4x94
  · exact tr4x95
  · exact tr4x96
  · exact tr4x97
  · exact tr4x98
  · exact tr4x99
  · exact tr4x100
  · exact tr4x101
  · exact tr4x102
  · exact tr4x103
  · exact tr4x104
  · exact tr4x105
  · exact tr4x106
  · exact tr4x107
  · exact tr4x108
  · exact tr4x109
  · exact tr4x110
  · exact tr4x111
  · exact tr4x112
  · exact tr4x113
  · exact tr4x114
  · exact tr4x115

private lemma traceOK (i : I) : ∀ p : Pid i, goodTrace i p := by
  fin_cases i
  · exact tr0
  · exact tr1
  · exact tr2
  · exact tr3
  · exact tr4

private def trace (i : I) (p : Pid i) (j : T) : ℤ :=
  axD i p.val * sign (dcode i p j)

private def twist {R : Type*} [CommRing R] (z : R) (j : T) : R :=
  (![1, 1 + z, 1 - z, 1 - z ^ 2] : T → R) j

private lemma twistVal (i : I) (p : Pid i) (j : T) :
    val i (dcode i p j) = twist (val i (root i p)) j := by
  have neg : val i (base i 2) = -1 := by
    rw [vBase, show (2 : K) = -1 by decide, map_neg, map_one]
  fin_cases j <;> simp [twist, dcode, vone, vAdd, vMul, neg, pow_two, sub_eq_add_neg]

private lemma sumEq (i : I) (p : Pid i) :
    sumSign i p = ∑ x : Pt i, sign (cubic (root i p) x) := by
  let v := fun x : Ex i => sign (cubic (root i p) (some x))
  have eq (l : List (Ex i)) (a : ℤ) :
    l.foldl (fun a x => a + v x) a = a + (l.map v).sum := by
    induction l generalizing a with
    | nil => simp
    | cons j l ih => simp [ih, add_assoc]
  rw [Fintype.sum_option]; change (List.finRange _).foldl _ _ = _; rw [eq]; congr 1

private lemma pointCount (i : I) (p : Pid i) (j : T) :
    let t := AdjoinRoot.root (prime i p)
    trace i p j =
      3 ^ (e i) -
        (Nat.card
            { xy : AdjoinRoot (prime i p) × AdjoinRoot (prime i p) //
              twist t j * xy.2 ^ 2 = xy.1 ^ 3 + t ^ 2 * xy.1 ^ 2 + t ^ 3 } :
          ℤ) := by
  intro t
  classical
  let E := localIso i p; let E0 := Equiv.ofBijective (val i) ⟨inj i, onto i⟩
  let H : Pt i ≃ AdjoinRoot (prime i p) := E0.trans E.toEquiv.symm
  have rt : E t = val i (root i p) := by
    change localIso i p (AdjoinRoot.mk _ X) = _
    rw [isoMk, aeval_X]
  have prod (x y : Pt i) :
    (mult (dcode i p j) (mult y y) = cubic (root i p) x) ↔
      twist t j * (H y) ^ 2 = (H x) ^ 3 + t ^ 2 * (H x) ^ 2 + t ^ 3 := by
    have ep (x : Pt i) : E (H x) = val i x := E.apply_symm_apply _
    rw [← (inj i).eq_iff, ← E.injective.eq_iff]
    simp only [vMul, twistVal, cubicVal, map_mul, map_pow, map_add, rt, ep]
    have tw : E (twist t j) = twist (val i (root i p)) j := by
      fin_cases j <;> simp [twist, rt]
    rw [tw]; simp only [pow_two]
  let H2 := H.prodCongr H
  let good := fun xy : Pt i × Pt i =>
    mult (dcode i p j) (mult xy.2 xy.2) = cubic (root i p) xy.1
  have eq :=
    Nat.card_congr
      (Equiv.subtypeEquiv H2 (p := good) (q := fun xy =>
        twist t j * xy.2 ^ 2 = xy.1 ^ 3 + t ^ 2 * xy.1 ^ 2 + t ^ 3)
        (fun xy => prod xy.1 xy.2))
  rw [← eq]; let fs : Finset (Pt i × Pt i) := univ.filter good
  have cc : Nat.card { xy // good xy } = fs.card := by
    simp [fs, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [cc]
  have split :
    fs.card =
      ∑ x : Pt i,
        (univ.filter
            (fun y : Pt i => mult (dcode i p j) (mult y y) = cubic (root i p) x)).card := by
    rw [← card_sigma]; apply card_bij (fun xy _ => ⟨xy.1, xy.2⟩)
    · intro xy h; simpa [fs, good] using h
    · intro x _ y _ h; cases x; cases y; simpa using h
    · rintro ⟨x, y⟩ h; exact ⟨(x, y), by simpa [fs, good] using h, rfl⟩
  obtain ⟨d, ed⟩ := Option.ne_none_iff_exists'.mp ((traceOK i p).2 j)
  rw [split, Nat.cast_sum]
  simp_rw [ed, fibers, sum_add_distrib, ← mul_sum, ← sumEq, quickEq, (traceOK i p).1]
  have cq : Fintype.card (Pt i) = 3 ^ e i := by rw [Fintype.card_congr E0, cardQ]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, cq, Nat.cast_pow,
    Nat.cast_ofNat, trace, ed]
  ring

private def jet {R : Type*} [CommRing R] (z : R) : List ℤ → R
  | [] => 0
  | c :: l => (c : R) + z * jet z l

private def plus : List ℤ → List ℤ → List ℤ
  | [], r => r
  | a :: l, [] => a :: l
  | a :: l, b :: r => (a + b) :: plus l r

private lemma plusJet {R : Type*} [CommRing R] (z : R) (l r : List ℤ) :
    jet z (plus l r) = jet z l + jet z r := by
  induction l generalizing r with
  | nil => simp [jet, plus]
  | cons a l ih =>
    cases r with
    | nil => simp [plus, jet]
    | cons b r => simp only [plus, jet, Int.cast_add, ih]; ring

private lemma scaled {R : Type*} [CommRing R] (z : R) (c : ℤ) (l : List ℤ) :
    jet z (l.map (c * ·)) = (c : R) * jet z l := by
  induction l with
  | nil => simp [jet]
  | cons a l ih => simp only [List.map_cons, jet, Int.cast_mul, ih]; ring

private lemma pushZeros {R : Type*} [CommRing R] (z : R) (l : List ℤ) (n : ℕ) :
    jet z (List.replicate n 0 ++ l) = z ^ n * jet z l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, jet, Int.cast_zero, zero_add, ih,
      pow_succ']
    ring

private lemma cutJet {R : Type*} [CommRing R] (z : R) (l : List ℤ) (hz : z ^ 7 = 0) :
    jet z (l.take 7) = jet z l := by
  have cut (n : ℕ) (l : List ℤ) : jet z l = jet z (l.take n) + z ^ n * jet z (l.drop n) := by
    induction n generalizing l with
    | zero => simp [jet]
    | succ n ih =>
      cases l with
      | nil => simp [jet]
      | cons c l =>
        simp only [jet, List.take_succ_cons, List.drop_succ_cons, pow_succ']
        linear_combination z * (ih l)
  simpa only [hz, zero_mul, add_zero] using (cut 7 l).symm

private abbrev Place :=
  Sigma Pid

private def factor (v : Place) (j : T) (l : List ℤ) : List ℤ :=
  (plus l
        (plus (List.replicate (e v.1) 0 ++ l.map (-trace v.1 v.2 j * ·))
          (List.replicate (2 * e v.1) 0 ++ l.map ((3 ^ (e v.1) : ℤ) * ·)))).take
    7

private def den {R : Type*} [CommRing R] (z : R) (v : Place) (j : T) : R :=
  1 - (trace v.1 v.2 j : R) * z ^ e v.1 + 3 ^ e v.1 * z ^ (2 * e v.1)

private lemma factorV {R : Type*} [CommRing R] (z : R) (h : z ^ 7 = 0) (v : Place) (j : T)
    (l : List ℤ) : jet z (factor v j l) = den z v j * jet z l := by
  rw [factor, cutJet z _ h, plusJet, plusJet, pushZeros, pushZeros, scaled, scaled, den]
  push_cast; ring

private def places : List Place :=
  (List.finRange 5).flatMap (fun i => (List.finRange (count i)).map (Sigma.mk i))

private lemma placeSet : places.toFinset = univ := by
  ext v; obtain ⟨i, p⟩ := v
  simp [places]

private lemma noDup : places.Nodup := by decide +kernel

private def expected (j : T) : List ℤ :=
  (![[1, 0, 3, -1, 6, -9, 0], [1, 0, -7, -9, 36, -81, 0], [1, 0, 5, -27, -18, -81, 0],
        [1, 0, -1, 9, -72, -81, 0]] :
      T → List ℤ)
    j

private lemma complete :
    ∀ j : T,
      places.foldl (fun a v => factor v j a) (expected j) = [1, 0, 0, 0, 0, 0, 0] :=
  by decide +kernel

private def fact {R : Type*} [CommRing R] (z : R) (j : T) : R :=
  (![(1 - z) * (1 - z + 3 * z ^ 2) * (1 + 2 * z + 3 * z ^ 2),
        (1 - 3 * z) * (1 - 2 * z + 3 * z ^ 2) * (1 + 5 * z + 9 * z ^ 2),
        (1 - 3 * z) * (1 + z + 3 * z ^ 2) * (1 + 2 * z + 9 * z ^ 2),
        (1 + z) * (1 - 3 * z) * (1 + 3 * z) * (1 - z + 9 * z ^ 2)] :
      T → R)
    j

private lemma polynomial {R : Type*} [CommRing R] (z : R) (h : z ^ 7 = 0) (j : T) :
    (∏ i : I, ∏ p : Pid i, den z ⟨i, p⟩ j) * fact z j = 1 := by
  have eval : jet z (expected j) = fact z j := by
    fin_cases j <;> simp [jet, expected, fact] <;> ring
  have fold (l : List Place) (a : List ℤ) :
    jet z (l.foldl (fun a v => factor v j a) a) =
      (l.map (fun v => den z v j)).prod * jet z a := by
    induction l generalizing a with
    | nil => simp
    | cons v l ih =>
      simp only [List.foldl_cons, ih, factorV z h, List.map_cons, List.prod_cons]; ring
  have key := congrArg (jet z) (complete j)
  rw [fold, eval, ← List.prod_toFinset _ noDup, placeSet, Fintype.prod_sigma] at key
  simpa [jet] using key

/-- **Four local Euler products through degree six.** Over $\mathbf F_3[t]$ take $E_d:d
y^2=x^3+t^2x^2+t^3$ for $d=1,1+t,1-t,1-t^2$. Omit $t=0,1,-1$ and infinity. For each
remaining monic irreducible $P$ of degree $e\le6$, let $a_P(d)=3^e+1-\#E_d(\mathbf
F_3[t]/P)$, including the point at infinity. There are $3, 8, 18, 48$ and $116$ such $P$ of
degrees $2, 3, 4, 5$ and $6$. In every commutative ring in which $Z^7=0$ (for instance
$\mathbf Z[Z]/(Z^7)$) form the product of $(1-a_P(d) Z^e+3^e Z^{2e})^{-1}$ over these $P$.

For $d=1$ the result is $(1-Z)(1-Z+3Z^2)(1+2Z+3Z^2)$. For $d=1+t$ it is
$(1-3Z)(1-2Z+3Z^2)(1+5Z+9Z^2)$. For $d=1-t$ it is $(1-3Z)(1+Z+3Z^2)(1+2Z+9Z^2)$. For
$d=1-t^2$ it is $(1+Z)(1-3Z)(1+3Z)(1-Z+9Z^2)$. All four coefficients at degree six vanish.
These are finite incomplete Euler products; no continuation to a full $L$-function or rank
prediction is asserted.

Source: Douglas Ulmer, [Explicit calculations with elliptic curves over function fields](https://swc-math.github.io/aws/2000/00UlmerPD.pdf#page=3), §2.2, p. 3. The curve and two twisting fields are from the source. Including the complementary twist by $1-t$ gives a four-member family; the incomplete Euler products are derived here.
-/
public theorem degree_six_euler_products_for_four_ternary_elliptic_twists :
    ∃ (P :
      (i : Fin 5) →
        Fin ((![(3 : ℕ), 8, 18, 48, 116] : Fin 5 → ℕ) i) → Polynomial (ZMod 3)),
      (∀ i : Fin 5,
          Function.Injective (P i) ∧
            (∀ p, (P i p).Monic ∧ Irreducible (P i p) ∧ (P i p).natDegree = i.val + 2) ∧
              ∀ f : Polynomial (ZMod 3),
                f.Monic → Irreducible f → f.natDegree = i.val + 2 → ∃ p, P i p = f) ∧
        ∃ a : (i : Fin 5) → Fin ((![(3 : ℕ), 8, 18, 48, 116] : Fin 5 → ℕ) i) → Fin 4 → ℤ,
          (∀ i p j,
              let t := AdjoinRoot.root (P i p)
              let d := (![1, 1 + t, 1 - t, 1 - t ^ 2] : Fin 4 → AdjoinRoot (P i p)) j
              a i p j =
                3 ^ (i.val + 2) -
                  (Nat.card
                      { xy : AdjoinRoot (P i p) × AdjoinRoot (P i p) //
                        d * xy.2 ^ 2 = xy.1 ^ 3 + t ^ 2 * xy.1 ^ 2 + t ^ 3 } :
                    ℤ)) ∧
            ∀ (R : Type) [CommRing R] (z : R),
              z ^ 7 = 0 →
                ∀ j : Fin 4,
                  (∏ i : Fin 5,
                        ∏ p : Fin ((![(3 : ℕ), 8, 18, 48, 116] : Fin 5 → ℕ) i),
                          (1 - (a i p j : R) * z ^ (i.val + 2) +
                            3 ^ (i.val + 2) * z ^ (2 * (i.val + 2)))) *
                      ((![(1 - z) * (1 - z + 3 * z ^ 2) * (1 + 2 * z + 3 * z ^ 2),
                            (1 - 3 * z) * (1 - 2 * z + 3 * z ^ 2) *
                              (1 + 5 * z + 9 * z ^ 2),
                            (1 - 3 * z) * (1 + z + 3 * z ^ 2) * (1 + 2 * z + 9 * z ^ 2),
                            (1 + z) * (1 - 3 * z) * (1 + 3 * z) * (1 - z + 9 * z ^ 2)] :
                          Fin 4 → R)
                        j) =
                    1 := by
  refine ⟨prime, ?_, trace, pointCount, ?_⟩
  · intro i
    refine
      ⟨fun _ _ h => distinct i (monInj h), fun p => ⟨(monP _).1, irred i p, pDeg i p⟩,
        fun f hm hi hd => exhaust i f hd hm hi⟩
  · intro R _ z hz j; exact polynomial z hz j


end FiniteTernaryEulerProducts
