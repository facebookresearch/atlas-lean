/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Exceptional six-element orbits of a local Fermat congruence
-/
namespace LocalFermatSixOrbits
open Finset
private abbrev I :=
  Fin 93

private def primes : Array ℕ :=
  #[5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
    181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
    277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
    383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
    487, 491, 499]

private def p (i : I) : ℕ :=
  primes.getD i.val 5

private def book : Array (List ℕ) :=
  #[[], [2, 4], [], [3, 9], [], [7, 11], [], [], [5, 25], [10, 26], [], [6, 36], [], [],
    [3, 4, 11, 14, 15, 20, 38, 43, 44, 47, 54, 55], [13, 47], [29, 37], [], [8, 64],
    [11, 23, 32, 36, 42, 46, 55, 67], [8, 30, 36, 46, 52, 74], [], [35, 61], [], [46, 56],
    [], [45, 63], [], [19, 107], [], [], [42, 96], [], [32, 118], [12, 144], [58, 104],
    [], [], [2, 59, 88, 90, 119, 176], [48, 132], [],
    [70, 84, 86, 91, 101, 106, 108, 122], [], [92, 106], [14, 196], [39, 183],
    [36, 82, 92, 134, 144, 190], [94, 134], [], [], [15, 225], [], [], [], [], [28, 242],
    [116, 160], [], [44, 238], [], [17, 289], [], [98, 214], [], [31, 299],
    [9, 75, 101, 128, 208, 235, 261, 327], [], [122, 226], [], [], [83, 283], [88, 284],
    [51, 327], [], [], [34, 362], [], [53, 355], [80, 110, 150, 268, 308, 338],
    [20, 33, 50, 160, 260, 370, 387, 400], [], [198, 234], [171, 267],
    [108, 125, 201, 241, 317, 334], [], [40, 78, 80, 133, 323, 376, 378, 416], [],
    [21, 441], [], [], [232, 254], [], [139, 359]]

private def cb : Array (List ℕ) :=
  #[[], [2, 4], [], [3, 9], [], [7, 11], [], [], [5, 25], [10, 26], [], [6, 36], [], [],
    [], [13, 47], [29, 37], [], [8, 64], [23, 55], [], [], [35, 61], [], [46, 56], [],
    [45, 63], [], [19, 107], [], [], [42, 96], [], [32, 118], [12, 144], [58, 104], [],
    [], [], [48, 132], [], [84, 108], [], [92, 106], [14, 196], [39, 183], [], [94, 134],
    [], [], [15, 225], [], [], [], [], [28, 242], [116, 160], [], [44, 238], [],
    [17, 289], [], [98, 214], [], [31, 299], [128, 208], [], [122, 226], [], [],
    [83, 283], [88, 284], [51, 327], [], [], [34, 362], [], [53, 355], [], [20, 400], [],
    [198, 234], [171, 267], [], [], [133, 323], [], [21, 441], [], [], [232, 254], [],
    [139, 359]]

private def roots (i : I) : Finset ℕ :=
  (book.getD i.val []).toFinset

private def cub (i : I) : Finset ℕ :=
  (cb.getD i.val []).toFinset

private def reps : Finset (ℕ × ℕ) :=
  ([(59, 3), (59, 4), (79, 11), (83, 8), (179, 2), (193, 70), (227, 36), (337, 9),
        (419, 80), (421, 33), (443, 108), (457, 40)] :
      List (ℕ × ℕ)).toFinset

private def seeds (n : ℕ) : Finset ℕ :=
  (((reps.filter fun t => t.1 = n).image Prod.snd))

private def passes (n a d : ℕ) : Prop :=
  (a + 1) ^ n % n ^ d = (a ^ n + 1) % n ^ d

private instance instFermatPassTest (n a d : ℕ) : Decidable (passes n a d) := by
  unfold passes; infer_instance

private def inv (n a : ℕ) : ℕ :=
  a ^ (n - 2) % n

private def step (n : ℕ) (a : ℕ) (b : Bool) : ℕ :=
  if b then inv n a else n - 1 - a

private def grow (n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s ∪ s.image (fun a => step n a false) ∪ s.image (fun a => step n a true)

private def orb (n a : ℕ) : Finset ℕ :=
  grow n (grow n (grow n { a }))

private def lowTest (i : I) (a : ℕ) : Prop :=
  let n := p i
  ((0 < a ∧ a + 1 < n ∧ passes n a 2) ↔ a ∈ roots i) ∧
    ((0 < a ∧ a + 1 < n ∧ passes n a 3) ↔ a ∈ cub i) ∧
      ((a ^ 3 % n = 1 ∧ a ≠ 1) ↔ a ∈ cub i)

private instance instFermatBothTests (i : I) (a : ℕ) : Decidable (lowTest i a) := by
  unfold lowTest; infer_instance

private def shape (i : I) : Prop :=
  let n := p i
  let C := cub i
  let S := seeds n
  (p i).Prime ∧
    5 ≤ n ∧
      n < 500 ∧
        (∀ a ∈ roots i, a < n) ∧
          ((C.card = 0 ∨ C.card = 2) ∧ ∀ a ∈ C, orb n a = C) ∧
            roots i = C ∪ S.biUnion (orb n) ∧
              (∀ a ∈ S,
                  (orb n a).card = 6 ∧
                    a ∈ orb n a ∧
                      (∀ z ∈ orb n a, a ≤ z ∧ orb n z = orb n a) ∧ Disjoint C (orb n a)) ∧
                ∀ a ∈ roots i, grow n (orb n a) = orb n a

private instance instFermatShapeTest (i : I) : Decidable (shape i) := by
  unfold shape
  infer_instance

private lemma lo0 : ∀ a : Fin 5, lowTest 0 a.val := by decide +kernel

private lemma sh0 : shape 0 := by decide +kernel

private lemma lo1 : ∀ a : Fin 7, lowTest 1 a.val := by decide +kernel

private lemma sh1 : shape 1 := by decide +kernel

private lemma lo2 : ∀ a : Fin 11, lowTest 2 a.val := by decide +kernel

private lemma sh2 : shape 2 := by decide +kernel

private lemma lo3 : ∀ a : Fin 13, lowTest 3 a.val := by decide +kernel

private lemma sh3 : shape 3 := by decide +kernel

private lemma lo4 : ∀ a : Fin 17, lowTest 4 a.val := by decide +kernel

private lemma sh4 : shape 4 := by decide +kernel

private lemma lo5 : ∀ a : Fin 19, lowTest 5 a.val := by decide +kernel

private lemma sh5 : shape 5 := by decide +kernel

private lemma lo6 : ∀ a : Fin 23, lowTest 6 a.val := by decide +kernel

private lemma sh6 : shape 6 := by decide +kernel

private lemma lo7 : ∀ a : Fin 29, lowTest 7 a.val := by decide +kernel

private lemma sh7 : shape 7 := by decide +kernel

private lemma lo8 : ∀ a : Fin 31, lowTest 8 a.val := by decide +kernel

private lemma sh8 : shape 8 := by decide +kernel

private lemma lo9 : ∀ a : Fin 37, lowTest 9 a.val := by decide +kernel

private lemma sh9 : shape 9 := by decide +kernel

private lemma lo10 : ∀ a : Fin 41, lowTest 10 a.val := by decide +kernel

private lemma sh10 : shape 10 := by decide +kernel

private lemma lo11 : ∀ a : Fin 43, lowTest 11 a.val := by decide +kernel

private lemma sh11 : shape 11 := by decide +kernel

private lemma lo12 : ∀ a : Fin 47, lowTest 12 a.val := by decide +kernel

private lemma sh12 : shape 12 := by decide +kernel

private lemma lo13 : ∀ a : Fin 53, lowTest 13 a.val := by decide +kernel

private lemma sh13 : shape 13 := by decide +kernel

private lemma lo14 : ∀ a : Fin 59, lowTest 14 a.val := by decide +kernel

private lemma sh14 : shape 14 := by decide +kernel

private lemma lo15 : ∀ a : Fin 61, lowTest 15 a.val := by decide +kernel

private lemma sh15 : shape 15 := by decide +kernel

private lemma lo16 : ∀ a : Fin 67, lowTest 16 a.val := by decide +kernel

private lemma sh16 : shape 16 := by decide +kernel

private lemma lo17 : ∀ a : Fin 71, lowTest 17 a.val := by decide +kernel

private lemma sh17 : shape 17 := by decide +kernel

private lemma lo18 : ∀ a : Fin 73, lowTest 18 a.val := by decide +kernel

private lemma sh18 : shape 18 := by decide +kernel

private lemma lo19 : ∀ a : Fin 79, lowTest 19 a.val := by decide +kernel

private lemma sh19 : shape 19 := by decide +kernel

private lemma lo20 : ∀ a : Fin 83, lowTest 20 a.val := by decide +kernel

private lemma sh20 : shape 20 := by decide +kernel

private lemma lo21 : ∀ a : Fin 89, lowTest 21 a.val := by decide +kernel

private lemma sh21 : shape 21 := by decide +kernel

private lemma lo22 : ∀ a : Fin 97, lowTest 22 a.val := by decide +kernel

private lemma sh22 : shape 22 := by decide +kernel

private lemma lo23 : ∀ a : Fin 101, lowTest 23 a.val := by decide +kernel

private lemma sh23 : shape 23 := by decide +kernel

private lemma lo24 : ∀ a : Fin 103, lowTest 24 a.val := by decide +kernel

private lemma sh24 : shape 24 := by decide +kernel

private lemma lo25 : ∀ a : Fin 107, lowTest 25 a.val := by decide +kernel

private lemma sh25 : shape 25 := by decide +kernel

private lemma lo26 : ∀ a : Fin 109, lowTest 26 a.val := by decide +kernel

private lemma sh26 : shape 26 := by decide +kernel

private lemma lo27 : ∀ a : Fin 113, lowTest 27 a.val := by decide +kernel

private lemma sh27 : shape 27 := by decide +kernel

private lemma lo28 : ∀ a : Fin 127, lowTest 28 a.val := by decide +kernel

private lemma sh28 : shape 28 := by decide +kernel

private lemma lo29 : ∀ a : Fin 131, lowTest 29 a.val := by decide +kernel

private lemma sh29 : shape 29 := by decide +kernel

private lemma lo30 : ∀ a : Fin 137, lowTest 30 a.val := by decide +kernel

private lemma sh30 : shape 30 := by decide +kernel

private lemma lo31 : ∀ a : Fin 139, lowTest 31 a.val := by decide +kernel

private lemma sh31 : shape 31 := by decide +kernel

private lemma lo32 : ∀ a : Fin 149, lowTest 32 a.val := by decide +kernel

private lemma sh32 : shape 32 := by decide +kernel

private lemma lo33 : ∀ a : Fin 151, lowTest 33 a.val := by decide +kernel

private lemma sh33 : shape 33 := by decide +kernel

private lemma lo34 : ∀ a : Fin 157, lowTest 34 a.val := by decide +kernel

private lemma sh34 : shape 34 := by decide +kernel

private lemma lo35 : ∀ a : Fin 163, lowTest 35 a.val := by decide +kernel

private lemma sh35 : shape 35 := by decide +kernel

private lemma lo36 : ∀ a : Fin 167, lowTest 36 a.val := by decide +kernel

private lemma sh36 : shape 36 := by decide +kernel

private lemma lo37 : ∀ a : Fin 173, lowTest 37 a.val := by decide +kernel

private lemma sh37 : shape 37 := by decide +kernel

private lemma lo38 : ∀ a : Fin 179, lowTest 38 a.val := by decide +kernel

private lemma sh38 : shape 38 := by decide +kernel

private lemma lo39 : ∀ a : Fin 181, lowTest 39 a.val := by decide +kernel

private lemma sh39 : shape 39 := by decide +kernel

private lemma lo40 : ∀ a : Fin 191, lowTest 40 a.val := by decide +kernel

private lemma sh40 : shape 40 := by decide +kernel

private lemma lo41 : ∀ a : Fin 193, lowTest 41 a.val := by decide +kernel

private lemma sh41 : shape 41 := by decide +kernel

private lemma lo42 : ∀ a : Fin 197, lowTest 42 a.val := by decide +kernel

private lemma sh42 : shape 42 := by decide +kernel

private lemma lo43 : ∀ a : Fin 199, lowTest 43 a.val := by decide +kernel

private lemma sh43 : shape 43 := by decide +kernel

private lemma lo44 : ∀ a : Fin 211, lowTest 44 a.val := by decide +kernel

private lemma sh44 : shape 44 := by decide +kernel

private lemma lo45 : ∀ a : Fin 223, lowTest 45 a.val := by decide +kernel

private lemma sh45 : shape 45 := by decide +kernel

private lemma lo46 : ∀ a : Fin 227, lowTest 46 a.val := by decide +kernel

private lemma sh46 : shape 46 := by decide +kernel

private lemma lo47 : ∀ a : Fin 229, lowTest 47 a.val := by decide +kernel

private lemma sh47 : shape 47 := by decide +kernel

private lemma lo48 : ∀ a : Fin 233, lowTest 48 a.val := by decide +kernel

private lemma sh48 : shape 48 := by decide +kernel

private lemma lo49 : ∀ a : Fin 239, lowTest 49 a.val := by decide +kernel

private lemma sh49 : shape 49 := by decide +kernel

private lemma lo50 : ∀ a : Fin 241, lowTest 50 a.val := by decide +kernel

private lemma sh50 : shape 50 := by decide +kernel

private lemma lo51 : ∀ a : Fin 251, lowTest 51 a.val := by decide +kernel

private lemma sh51 : shape 51 := by decide +kernel

private lemma lo52 : ∀ a : Fin 257, lowTest 52 a.val := by decide +kernel

private lemma sh52 : shape 52 := by decide +kernel

private lemma lo53 : ∀ a : Fin 263, lowTest 53 a.val := by decide +kernel

private lemma sh53 : shape 53 := by decide +kernel

private lemma lo54 : ∀ a : Fin 269, lowTest 54 a.val := by decide +kernel

private lemma sh54 : shape 54 := by decide +kernel

private lemma lo55 : ∀ a : Fin 271, lowTest 55 a.val := by decide +kernel

private lemma sh55 : shape 55 := by decide +kernel

private lemma lo56 : ∀ a : Fin 277, lowTest 56 a.val := by decide +kernel

private lemma sh56 : shape 56 := by decide +kernel

private lemma lo57 : ∀ a : Fin 281, lowTest 57 a.val := by decide +kernel

private lemma sh57 : shape 57 := by decide +kernel

private lemma lo58 : ∀ a : Fin 283, lowTest 58 a.val := by decide +kernel

private lemma sh58 : shape 58 := by decide +kernel

private lemma lo59 : ∀ a : Fin 293, lowTest 59 a.val := by decide +kernel

private lemma sh59 : shape 59 := by decide +kernel

private lemma lo60 : ∀ a : Fin 307, lowTest 60 a.val := by decide +kernel

private lemma sh60 : shape 60 := by decide +kernel

private lemma lo61 : ∀ a : Fin 311, lowTest 61 a.val := by decide +kernel

private lemma sh61 : shape 61 := by decide +kernel

private lemma lo62 : ∀ a : Fin 313, lowTest 62 a.val := by decide +kernel

private lemma sh62 : shape 62 := by decide +kernel

private lemma lo63 : ∀ a : Fin 317, lowTest 63 a.val := by decide +kernel

private lemma sh63 : shape 63 := by decide +kernel

private lemma lo64 : ∀ a : Fin 331, lowTest 64 a.val := by decide +kernel

private lemma sh64 : shape 64 := by decide +kernel

private lemma lo65 : ∀ a : Fin 337, lowTest 65 a.val := by decide +kernel

private lemma sh65 : shape 65 := by decide +kernel

private lemma lo66 : ∀ a : Fin 347, lowTest 66 a.val := by decide +kernel

private lemma sh66 : shape 66 := by decide +kernel

private lemma lo67 : ∀ a : Fin 349, lowTest 67 a.val := by decide +kernel

private lemma sh67 : shape 67 := by decide +kernel

private lemma lo68 : ∀ a : Fin 353, lowTest 68 a.val := by decide +kernel

private lemma sh68 : shape 68 := by decide +kernel

private lemma lo69 : ∀ a : Fin 359, lowTest 69 a.val := by decide +kernel

private lemma sh69 : shape 69 := by decide +kernel

private lemma lo70 : ∀ a : Fin 367, lowTest 70 a.val := by decide +kernel

private lemma sh70 : shape 70 := by decide +kernel

private lemma lo71 : ∀ a : Fin 373, lowTest 71 a.val := by decide +kernel

private lemma sh71 : shape 71 := by decide +kernel

private lemma lo72 : ∀ a : Fin 379, lowTest 72 a.val := by decide +kernel

private lemma sh72 : shape 72 := by decide +kernel

private lemma lo73 : ∀ a : Fin 383, lowTest 73 a.val := by decide +kernel

private lemma sh73 : shape 73 := by decide +kernel

private lemma lo74 : ∀ a : Fin 389, lowTest 74 a.val := by decide +kernel

private lemma sh74 : shape 74 := by decide +kernel

private lemma lo75 : ∀ a : Fin 397, lowTest 75 a.val := by decide +kernel

private lemma sh75 : shape 75 := by decide +kernel

private lemma lo76 : ∀ a : Fin 401, lowTest 76 a.val := by decide +kernel

private lemma sh76 : shape 76 := by decide +kernel

private lemma lo77 : ∀ a : Fin 409, lowTest 77 a.val := by decide +kernel

private lemma sh77 : shape 77 := by decide +kernel

private lemma lo78 : ∀ a : Fin 419, lowTest 78 a.val := by decide +kernel

private lemma sh78 : shape 78 := by decide +kernel

private lemma lo79 : ∀ a : Fin 421, lowTest 79 a.val := by decide +kernel

private lemma sh79 : shape 79 := by decide +kernel

private lemma lo80 : ∀ a : Fin 431, lowTest 80 a.val := by decide +kernel

private lemma sh80 : shape 80 := by decide +kernel

private lemma lo81 : ∀ a : Fin 433, lowTest 81 a.val := by decide +kernel

private lemma sh81 : shape 81 := by decide +kernel

private lemma lo82 : ∀ a : Fin 439, lowTest 82 a.val := by decide +kernel

private lemma sh82 : shape 82 := by decide +kernel

private lemma lo83 : ∀ a : Fin 443, lowTest 83 a.val := by decide +kernel

private lemma sh83 : shape 83 := by decide +kernel

private lemma lo84 : ∀ a : Fin 449, lowTest 84 a.val := by decide +kernel

private lemma sh84 : shape 84 := by decide +kernel

private lemma lo85 : ∀ a : Fin 457, lowTest 85 a.val := by decide +kernel

private lemma sh85 : shape 85 := by decide +kernel

private lemma lo86 : ∀ a : Fin 461, lowTest 86 a.val := by decide +kernel

private lemma sh86 : shape 86 := by decide +kernel

private lemma lo87 : ∀ a : Fin 463, lowTest 87 a.val := by decide +kernel

private lemma sh87 : shape 87 := by decide +kernel

private lemma lo88 : ∀ a : Fin 467, lowTest 88 a.val := by decide +kernel

private lemma sh88 : shape 88 := by decide +kernel

private lemma lo89 : ∀ a : Fin 479, lowTest 89 a.val := by decide +kernel

private lemma sh89 : shape 89 := by decide +kernel

private lemma lo90 : ∀ a : Fin 487, lowTest 90 a.val := by decide +kernel

private lemma sh90 : shape 90 := by decide +kernel

private lemma lo91 : ∀ a : Fin 491, lowTest 91 a.val := by decide +kernel

private lemma sh91 : shape 91 := by decide +kernel

private lemma lo92 : ∀ a : Fin 499, lowTest 92 a.val := by decide +kernel

private lemma sh92 : shape 92 := by decide +kernel

private lemma cert (i : I) : shape i ∧ (∀ a : Fin (p i), lowTest i a.val) := by
  fin_cases i
  · exact ⟨sh0, lo0⟩
  · exact ⟨sh1, lo1⟩
  · exact ⟨sh2, lo2⟩
  · exact ⟨sh3, lo3⟩
  · exact ⟨sh4, lo4⟩
  · exact ⟨sh5, lo5⟩
  · exact ⟨sh6, lo6⟩
  · exact ⟨sh7, lo7⟩
  · exact ⟨sh8, lo8⟩
  · exact ⟨sh9, lo9⟩
  · exact ⟨sh10, lo10⟩
  · exact ⟨sh11, lo11⟩
  · exact ⟨sh12, lo12⟩
  · exact ⟨sh13, lo13⟩
  · exact ⟨sh14, lo14⟩
  · exact ⟨sh15, lo15⟩
  · exact ⟨sh16, lo16⟩
  · exact ⟨sh17, lo17⟩
  · exact ⟨sh18, lo18⟩
  · exact ⟨sh19, lo19⟩
  · exact ⟨sh20, lo20⟩
  · exact ⟨sh21, lo21⟩
  · exact ⟨sh22, lo22⟩
  · exact ⟨sh23, lo23⟩
  · exact ⟨sh24, lo24⟩
  · exact ⟨sh25, lo25⟩
  · exact ⟨sh26, lo26⟩
  · exact ⟨sh27, lo27⟩
  · exact ⟨sh28, lo28⟩
  · exact ⟨sh29, lo29⟩
  · exact ⟨sh30, lo30⟩
  · exact ⟨sh31, lo31⟩
  · exact ⟨sh32, lo32⟩
  · exact ⟨sh33, lo33⟩
  · exact ⟨sh34, lo34⟩
  · exact ⟨sh35, lo35⟩
  · exact ⟨sh36, lo36⟩
  · exact ⟨sh37, lo37⟩
  · exact ⟨sh38, lo38⟩
  · exact ⟨sh39, lo39⟩
  · exact ⟨sh40, lo40⟩
  · exact ⟨sh41, lo41⟩
  · exact ⟨sh42, lo42⟩
  · exact ⟨sh43, lo43⟩
  · exact ⟨sh44, lo44⟩
  · exact ⟨sh45, lo45⟩
  · exact ⟨sh46, lo46⟩
  · exact ⟨sh47, lo47⟩
  · exact ⟨sh48, lo48⟩
  · exact ⟨sh49, lo49⟩
  · exact ⟨sh50, lo50⟩
  · exact ⟨sh51, lo51⟩
  · exact ⟨sh52, lo52⟩
  · exact ⟨sh53, lo53⟩
  · exact ⟨sh54, lo54⟩
  · exact ⟨sh55, lo55⟩
  · exact ⟨sh56, lo56⟩
  · exact ⟨sh57, lo57⟩
  · exact ⟨sh58, lo58⟩
  · exact ⟨sh59, lo59⟩
  · exact ⟨sh60, lo60⟩
  · exact ⟨sh61, lo61⟩
  · exact ⟨sh62, lo62⟩
  · exact ⟨sh63, lo63⟩
  · exact ⟨sh64, lo64⟩
  · exact ⟨sh65, lo65⟩
  · exact ⟨sh66, lo66⟩
  · exact ⟨sh67, lo67⟩
  · exact ⟨sh68, lo68⟩
  · exact ⟨sh69, lo69⟩
  · exact ⟨sh70, lo70⟩
  · exact ⟨sh71, lo71⟩
  · exact ⟨sh72, lo72⟩
  · exact ⟨sh73, lo73⟩
  · exact ⟨sh74, lo74⟩
  · exact ⟨sh75, lo75⟩
  · exact ⟨sh76, lo76⟩
  · exact ⟨sh77, lo77⟩
  · exact ⟨sh78, lo78⟩
  · exact ⟨sh79, lo79⟩
  · exact ⟨sh80, lo80⟩
  · exact ⟨sh81, lo81⟩
  · exact ⟨sh82, lo82⟩
  · exact ⟨sh83, lo83⟩
  · exact ⟨sh84, lo84⟩
  · exact ⟨sh85, lo85⟩
  · exact ⟨sh86, lo86⟩
  · exact ⟨sh87, lo87⟩
  · exact ⟨sh88, lo88⟩
  · exact ⟨sh89, lo89⟩
  · exact ⟨sh90, lo90⟩
  · exact ⟨sh91, lo91⟩
  · exact ⟨sh92, lo92⟩

private lemma covers (n : ℕ) (hn : n.Prime) (hl : 5 ≤ n) (hh : n < 500) :
    ∃ i : I, p i = n := by
  have h : ∀ a : Fin 500, a.val.Prime → 5 ≤ a.val → ∃ i : I, p i = a.val := by
    decide +kernel
  exact h ⟨n, hh⟩ hn hl

private lemma countFacts :
    (univ.image p).card = 93 ∧
      (∑ i : I, (roots i).card) = 162 ∧
        (∑ i : I, (cub i).card) = 90 ∧ reps.card = 12 ∧ (reps.image Prod.fst).card = 11 :=
  by decide +kernel

private lemma trunc {R : Type*} [CommRing R] (x y : R) (hy : y ^ 3 = 0) (k : ℕ) :
    (x + y) ^ (k + 2) =
      x ^ (k + 2) + (k + 2 : ℕ) * x ^ (k + 1) * y +
        ((k + 2).choose 2 : ℕ) * x ^ k * y ^ 2 := by
  induction k with
  | zero => norm_num [pow_two]; ring
  | succ k
    ih =>
    have d : (k + 1 + 2).choose 2 = (k + 2).choose 2 + (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ,
        Nat.choose_one_right, Nat.add_comm]
    rw [show k.succ + 2 = (k + 2) + 1 by omega, pow_succ, ih,
      show (k + 2 + 1).choose 2 = (k + 2).choose 2 + (k + 2) from d]
    push_cast; rw [pow_succ x (k + 2), pow_succ x (k + 1), pow_succ x k]
    linear_combination (x ^ k * ((k + 2).choose 2 : ℕ)) * hy

private lemma translate (n a t : ℕ) (hn : n.Prime) (h : 3 ≤ n) (ha : a.Coprime n) :
    ((a : ZMod (n ^ 3)) + (n : ℕ) * (t : ℕ)) ^ n =
      (a : ZMod (n ^ 3)) ^ n + (n : ZMod (n ^ 3)) ^ 2 * (t : ℕ) := by
  let R := ZMod (n ^ 3); let q : R := (n : ℕ); let x : R := (a : ℕ)
  let y : R := q * (t : ℕ)
  have hq : q ^ 3 = 0 := by
    change (n : ZMod (n ^ 3)) ^ 3 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hy : y ^ 3 = 0 := by dsimp [y]; rw [mul_pow, hq, zero_mul]
  obtain ⟨c, hc⟩ := hn.dvd_choose_self (by decide : 2 ≠ 0) (by omega : 2 < n)
  have hf : a ^ (n - 1) % n = 1 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hn.one_lt] using
      Nat.ModEq.pow_card_sub_one_eq_one hn ha
  have en : a ^ (n - 1) = 1 + n * (a ^ (n - 1) / n) := by
    have e := Nat.mod_add_div (a ^ (n - 1)) n; rw [hf] at e; exact e.symm
  have eg : x ^ (n - 1) = 1 + q * ((a ^ (n - 1) / n : ℕ) : R) := by
    have z := congrArg (fun m : ℕ => (m : R)) en
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using z
  have ht := trunc x y hy (n - 2)
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega, hc, eg] at ht
  change (x + y) ^ n = x ^ n + q ^ 2 * t; rw [ht]
  change x ^ n + q * (1 + q * _) * y + (↑(n * c) : R) * x ^ (n - 2) * y ^ 2 = _
  rw [Nat.cast_mul]; dsimp only [y]
  linear_combination
    ((t : R) * (a ^ (n - 1) / n : ℕ) + (c : R) * x ^ (n - 2) * (t : R) ^ 2) * hq

private lemma lift (n a t : ℕ) (hn : n.Prime) (hl : 5 ≤ n) (ha : 0 < a) (hb : a + 1 < n) :
    passes n (a + n * t) 3 ↔ passes n a 3 := by
  have cop (k : ℕ) (h : 0 < k) (l : k < n) : k.Coprime n := by
    rw [Nat.coprime_comm, hn.coprime_iff_not_dvd]; exact Nat.not_dvd_of_pos_of_lt h l
  have u := translate n a t hn (by omega) (cop a ha (by omega))
  have v := translate n (a + 1) t hn (by omega) (cop (a + 1) (by omega) hb)
  change
    (a + n * t + 1) ^ n ≡ (a + n * t) ^ n + 1 [MOD n ^ 3] ↔
      (a + 1) ^ n ≡ a ^ n + 1 [MOD n ^ 3]
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]; push_cast
  push_cast at u v
  rw [show (a : ZMod (n ^ 3)) + n * t + 1 = a + 1 + n * t by
  ring, v, u]
  constructor <;> intro h <;> linear_combination h

private lemma separated (i : I) {a b : ℕ} (ha : a ∈ seeds (p i)) (hb : b ∈ seeds (p i))
    (hne : a ≠ b) : Disjoint (orb (p i) a) (orb (p i) b) := by
  rw [Finset.disjoint_left]
  intro x h1 h2; have h := (cert i).1.2.2.2.2.2.2.1; have a' := h a ha; have b' := h b hb
  have eq := ((a'.2.2.1 x h1).2).symm.trans (b'.2.2.1 x h2).2
  have ha' : a ∈ orb (p i) b := eq ▸ a'.2.1
  have hb' : b ∈ orb (p i) a := eq.symm ▸ b'.2.1
  exact hne (le_antisymm (a'.2.2.1 b hb').1 (b'.2.2.1 a ha').1)

/-- **Six-element orbits in the local Fermat congruence.**
For a prime $5\le p<500$, take $1\le a<p-1$ with $(a+1)^p\equiv a^p+1\pmod{p^2}$.
The transformations $a\mapsto-1-a$ and $a\mapsto a^{-1}$ preserve this set.
Of the 162 solutions across the 93 primes, 90 are primitive cube roots of unity.
Those roots form one orbit of size two whenever they occur. The other 72 solutions
form twelve orbits of size six. Their least representatives are 3 and 4 at 59;
11 at 79; 8 at 83; 2 at 179; 70 at 193; 36 at 227; 9 at 337; 80 at 419;
33 at 421; 108 at 443; and 40 at 457.

The congruence modulo $p^3$ selects exactly the primitive cube roots in this
range. The test does not depend on the choice of a lift of $a$: changing the
lift by $pt$ adds the same correction $p^2t$ to both powers modulo $p^3$.
This is a finite congruence classification, not a statement about larger primes.

Source: Henri Cohen,
[Explicit Methods for Solving Diophantine Equations](https://swc-math.github.io/aws/2006/06CohenNotes.pdf#page=11),
§2.3, Proposition 2.5 and Corollaries 2.6–2.7, pp. 11–12. The local congruence
comes from the lecture; the exact orbit and lift counts are derived here. -/
public theorem
  exceptional_six_element_orbits_of_the_local_fermat_congruence_at_primes_under_five_hundred :
    let R : Finset (ℕ × ℕ) :=
      ([(59, 3), (59, 4), (79, 11), (83, 8), (179, 2), (193, 70), (227, 36), (337, 9),
            (419, 80), (421, 33), (443, 108), (457, 40)] :
          List (ℕ × ℕ)).toFinset
    let s (n : ℕ) : Finset ℕ := (R.filter fun u => u.1 = n).image Prod.snd
    let grow (n : ℕ) (x : Finset ℕ) :=
      x ∪ x.image (fun a => n - 1 - a) ∪ x.image (fun a => a ^ (n - 2) % n)
    let O (n a : ℕ) := grow n (grow n (grow n { a }))
    ∃ (p : Fin 93 → ℕ) (Z C : Fin 93 → Finset ℕ),
      (univ.image p).card = 93 ∧
        (∑ i, (Z i).card) = 162 ∧
          (∑ i, (C i).card) = 90 ∧
            R.card = 12 ∧
              (R.image Prod.fst).card = 11 ∧
                (∀ n : ℕ, n.Prime → 5 ≤ n → n < 500 → ∃ i, p i = n) ∧
                  ∀ i,
                    let n := p i
                    n.Prime ∧
                      5 ≤ n ∧
                        n < 500 ∧
                          (∀ a ∈ Z i, a < n) ∧
                            ((C i).card = 0 ∨ (C i).card = 2) ∧
                              (∀ a ∈ C i, O n a = C i) ∧
                                Z i = C i ∪ (s n).biUnion (O n) ∧
                                  (∀ a ∈ s n,
                                      (O n a).card = 6 ∧
                                        a ∈ O n a ∧
                                          (∀ z ∈ O n a, a ≤ z ∧ O n z = O n a) ∧
                                            Disjoint (C i) (O n a)) ∧
                                    (∀ a ∈ Z i, grow n (O n a) = O n a) ∧
                                      (∀ a < n,
                                          (a ∈ Z i ↔
                                              0 < a ∧
                                                a + 1 < n ∧
                                                  (a + 1) ^ n % n ^ 2 =
                                                    (a ^ n + 1) % n ^ 2) ∧
                                            (a ∈ C i ↔
                                                0 < a ∧
                                                  a + 1 < n ∧
                                                    (a + 1) ^ n % n ^ 3 =
                                                      (a ^ n + 1) % n ^ 3) ∧
                                              (a ∈ C i ↔ a ^ 3 % n = 1 ∧ a ≠ 1)) ∧
                                        ∀ a t : ℕ,
                                          0 < a →
                                            a + 1 < n →
                                              ((a + n * t + 1) ^ n % n ^ 3 =
                                                  ((a + n * t) ^ n + 1) % n ^ 3 ↔
                                                (a + 1) ^ n % n ^ 3 =
                                                  (a ^ n + 1) % n ^ 3) := by
  intro R s grow O; obtain ⟨h1, h2, h3, h4, h5⟩ := countFacts
  refine ⟨p, roots, cub, h1, h2, h3, h4, h5, covers, ?_⟩; intro i n
  obtain ⟨h, q⟩ := cert i; obtain ⟨a, b, c, d, ⟨e, f⟩, g, j, k⟩ := h
  refine ⟨a, b, c, d, e, f, g, j, k, ?_, fun x t hx hy => lift n x t a b hx hy⟩
  intro x hx; have v := q ⟨x, hx⟩; exact ⟨v.1.symm, v.2.1.symm, v.2.2.symm⟩


end LocalFermatSixOrbits
