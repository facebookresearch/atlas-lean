/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Invariant factors of small rank-two Drinfeld reductions
-/
namespace BinaryDrinfeldReductions
open Finset
private abbrev I :=
  Fin 71

private def bit (v j : ℕ) : ℕ :=
  (v >>> j) % 2

private def times (u v : ℕ) : ℕ :=
  (List.range 9).foldl (fun z j => if bit v j = 1 then z ^^^ (u <<< j) else z) 0

private def remainder (v m : ℕ) : ℕ :=
  ((List.range 17).reverse).foldl
    (fun z j => if m ≠ 0 ∧ bit z (m.log2 + j) = 1 then z ^^^ (m <<< j) else z) v

private def square (f x : ℕ) : ℕ :=
  remainder (times x x) f

private def action (f x : ℕ) : ℕ :=
  let y := square f x
  remainder ((x <<< 1) ^^^ y ^^^ (y <<< 1) ^^^ times y y) f

private def linear (k v : ℕ) : ℕ :=
  (List.range 8).foldl
    (fun z j => if bit v j = 1 then z ^^^ ((k >>> (8 * j)) % 256) else z) 0

private def nontriv (f : ℕ) : Bool :=
  (List.range 30).any fun i =>
    let g := i + 2
    decide (2 * g.log2 ≤ f.log2 ∧ remainder f g = 0)

private def gc : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => if b = 0 then a else gc k b (remainder a b)

private def n : I → ℕ :=
  ![1, 1, 2, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
    8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

private def pol : I → ℕ :=
  ![2, 3, 7, 11, 13, 19, 25, 31, 37, 41, 47, 55, 59, 61, 67, 73, 87, 91, 97, 103, 109,
    115, 117, 131, 137, 143, 145, 157, 167, 171, 185, 191, 193, 203, 211, 213, 229, 239,
    241, 247, 253, 283, 285, 299, 301, 313, 319, 333, 351, 355, 357, 361, 369, 375, 379,
    391, 395, 397, 415, 419, 425, 433, 445, 451, 463, 471, 477, 487, 499, 501, 505]

private def sm : I → ℕ :=
  ![1, 1, 1, 2, 1, 2, 1, 1, 4, 2, 6, 1, 1, 1, 2, 2, 6, 2, 1, 1, 1, 1, 1, 10, 8, 2, 6, 2,
    14, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 10, 2, 2, 2, 4, 6, 12, 14, 2, 4, 2, 6, 2, 2,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private def lg : I → ℕ :=
  ![2, 2, 6, 4, 12, 8, 24, 30, 8, 22, 12, 54, 58, 60, 32, 38, 24, 44, 96, 102, 108, 114,
    116, 20, 16, 64, 58, 74, 28, 48, 44, 88, 192, 202, 210, 212, 228, 238, 240, 246, 252,
    40, 138, 148, 146, 76, 116, 48, 56, 176, 88, 182, 106, 188, 188, 390, 394, 396, 414,
    418, 424, 432, 444, 450, 462, 470, 476, 486, 498, 500, 504]

private def gens : I → ℕ :=
  ![1, 1, 1, 0, 2, 0, 4, 4, 0, 0, 0, 6, 7, 8, 0, 0, 0, 0, 16, 16, 12, 14, 14, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 32, 21, 28, 30, 28, 24, 32, 31, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 48, 63, 60, 56, 45, 60, 48, 62, 60, 45, 62, 48, 56, 63, 60, 48]

private def basis : I → ℕ :=
  ![0x1, 0x1, 0x302, 0x50201, 0x20304, 0xb080401, 0x405060c, 0xd090702, 0x918020806,
    0x11090b0401, 0x1518020607, 0x1d060a1802, 0x1406170c04, 0xe16150c08, 0x27373f340401,
    0x1f0c1b0b2001, 0x2833040c1802, 0x2518030f0401, 0x7062f30340a, 0x39303a1c0d05,
    0x211c23063a08, 0xe2a233c0a06, 0x21223c3a3e28, 0x55584042053e04, 0x116b1802102a04,
    0x2e262b66180201, 0x49357e18034114, 0x676f5b18020401, 0x78234608737604,
    0x4e384818021312, 0xa6e1318024a04, 0x720d4053460401, 0x49486d78757b04,
    0x59353f2b4e4b23, 0x2f47676b791802, 0x53363b23204704, 0x22d483937660a,
    0x346b5061141802, 0x6e46527b775d40, 0x282755410a1802, 0x48611803142706,
    0x50867b2304281802, 0x4b10667023308001, 0x369525911c3a4001, 0x44f55a08474a2001,
    0x4d46f7a95d200104, 0x704911ce3207e0e, 0xc3f517908457782, 0x5082e967041b1802,
    0x2e5b049569c90801, 0xb9fcfa1ebb080120, 0x4d5f09c0d54e2001, 0xec4905a61802aa24,
    0xc9697172c54f0401, 0xccaa22d3f67a0801, 0xc4719d63767c9420, 0x7c53465e5d2bb305,
    0x4ee3e5312a67cb08, 0x1c8fadd53d0da705, 0x1611540e127dd708, 0x55b14e74dd910508,
    0xc28ea9753872940a, 0xc83d6853ed561c08, 0x779aeed8fb041802, 0x7bc61fa8dc11802,
    0x12aa410ee2d31802, 0x8e91df38c73a3c2a, 0x15bc4f9094d57f08, 0xf2a1f1d07696cb05,
    0x6284d5071db52808, 0xc104eb3518028808]

private def back : I → ℕ :=
  ![0x1, 0x1, 0x103, 0x50201, 0x10406, 0x4020d01, 0x9080a0c, 0xb0c010f, 0xa02050412,
    0x1109020c01, 0x151d060403, 0x70509011b, 0x110301091d, 0x190103121e, 0x363018021501,
    0x20c38283d01, 0x2c0e0c080133, 0x231e0e020901, 0x3f3b17061630, 0x253503321b33,
    0x163d012c2836, 0x121521222339, 0x1a0f1b060a3a, 0x102b5464011805, 0x661e0414010844,
    0x28736460510201, 0x76554a424b7074, 0x1d5a6860020401, 0x5a6c7e08014b07,
    0x1d28050d540403, 0x42234c44010458, 0x10490f23021601, 0x4d51796d016a60,
    0x575d7b09633965, 0x5f300d0f170169, 0xf04435b01666a, 0x511e25410d4072,
    0x3b442b292f0177, 0x12b774b476678, 0x734507051f017b, 0x237d736377767e,
    0x4932b4b2b00801a5, 0x2144440d83d4d01, 0x9d02718cd4502d01, 0xe79d0224101d8901,
    0xee7b0488f8013a02, 0xf13d043a6a402beb, 0x934a38ac088892c6, 0x41fae47a78080107,
    0xdbdcd7ea02207501, 0xf32a017404e88802, 0xecfc0245215c8501, 0x1572f5eee6f404d4,
    0xb7bc77ea8a023101, 0x628c75aa026c5501, 0xd93f01bde166edc3, 0x36394d6151c4ddc5,
    0x6ee14395012a4ac6, 0x6339474b05ce27cf, 0x6a39f491018899d1, 0x89db445901d62cd4,
    0xb30d74433ff23ed8, 0x3cbd9cc901cabade, 0x4351f8cdcf0401e1, 0xd437f05f5d6601e7,
    0xa4cb6681839201eb, 0xab4b38052d1214ee, 0x7bff496b011835f3, 0x70b5c9d567f859f9,
    0xe2703bd014ea4fa, 0x37fa509014004fc]

private def indexPack : Fin 32 → ℕ :=
  ![0x200060000004000000200000, 0xe00000000030000000000a00000,
    0x1400000000048000004000000000, 0x680180000016000000000000, 0x78000000001c00000,
    0x220000020000000000000, 0xa00000000026000000000900, 0xb002a00000,
    0x32000000000c0000000002e00000, 0xd80000000000000000000d00, 0x3a0000038000000000000,
    0x3e000000000f0000000000000000, 0x420000000000000001000, 0x11804400000,
    0x4a00000000000000012000000000, 0x140000000004e000000001300, 0x0,
    0x1500520000000000000000000, 0x1600560000000000000000000,
    0x5c00000000168000000000000000, 0x1780000000000000000000000,
    0x6000000000000000000000000000, 0x198000019006200000, 0x6c000006a000000001a00,
    0x1c8070000006e000000000000, 0x7400000000000000000000000000, 0x1e0000000007600000,
    0x1f00000000000000000001e80, 0x8000000000000000000007e00000,
    0x2100000000082000000000000, 0x86000000000000, 0x230000022808800000]

private def index (f : ℕ) : I :=
  ⟨((indexPack ⟨f / 16 % 32, by omega⟩ >>> (7 * (f % 16))) % 128) % 71, by omega⟩

private lemma primes :
    (∀ i : I,
        2 ≤ pol i ∧
          pol i < 512 ∧
            nontriv (pol i) = false ∧ index (pol i) = i ∧ n i = (pol i).log2) ∧
      (∀ f : Fin 512, 2 ≤ f.val → nontriv f.val = false → pol (index f.val) = f.val) :=
  by refine ⟨by decide +kernel, by decide +kernel⟩

private def move (a b x : ℕ) : ℕ :=
  let r := a.log2
  remainder ((x % 2 ^ r) <<< 1) a + 2 ^ r * remainder ((x / 2 ^ r) <<< 1) b

private def hasBasis (i : I) : Prop :=
  remainder (lg i) (sm i) = 0 ∧
    (sm i).log2 + (lg i).log2 = n i ∧
      ∀ x : Fin (2 ^ (n i)),
        let a := linear (basis i) x.val
        let b := linear (back i) x.val
        a < 2 ^ n i ∧
          b < 2 ^ n i ∧
            linear (back i) a = x.val ∧
              linear (basis i) b = x.val ∧
                action (pol i) a = linear (basis i) (move (sm i) (lg i) x.val)

private instance instBinaryDrinfeldBasisCheck (i : I) : Decidable (hasBasis i) := by
  unfold hasBasis; infer_instance

private def numGen (i : I) : ℕ :=
  if sm i = 1 then ((range (2 ^ n i)).filter fun x => gc 10 x (lg i) = 1).card else 0

private lemma basis0 : hasBasis 0 := by decide +kernel

private lemma basis1 : hasBasis 1 := by decide +kernel

private lemma basis2 : hasBasis 2 := by decide +kernel

private lemma basis3 : hasBasis 3 := by decide +kernel

private lemma basis4 : hasBasis 4 := by decide +kernel

private lemma basis5 : hasBasis 5 := by decide +kernel

private lemma basis6 : hasBasis 6 := by decide +kernel

private lemma basis7 : hasBasis 7 := by decide +kernel

private lemma basis8 : hasBasis 8 := by decide +kernel

private lemma basis9 : hasBasis 9 := by decide +kernel

private lemma basis10 : hasBasis 10 := by decide +kernel

private lemma basis11 : hasBasis 11 := by decide +kernel

private lemma basis12 : hasBasis 12 := by decide +kernel

private lemma basis13 : hasBasis 13 := by decide +kernel

private lemma basis14 : hasBasis 14 := by decide +kernel

private lemma basis15 : hasBasis 15 := by decide +kernel

private lemma basis16 : hasBasis 16 := by decide +kernel

private lemma basis17 : hasBasis 17 := by decide +kernel

private lemma basis18 : hasBasis 18 := by decide +kernel

private lemma basis19 : hasBasis 19 := by decide +kernel

private lemma basis20 : hasBasis 20 := by decide +kernel

private lemma basis21 : hasBasis 21 := by decide +kernel

private lemma basis22 : hasBasis 22 := by decide +kernel

private lemma basis23 : hasBasis 23 := by decide +kernel

private lemma basis24 : hasBasis 24 := by decide +kernel

private lemma basis25 : hasBasis 25 := by decide +kernel

private lemma basis26 : hasBasis 26 := by decide +kernel

private lemma basis27 : hasBasis 27 := by decide +kernel

private lemma basis28 : hasBasis 28 := by decide +kernel

private lemma basis29 : hasBasis 29 := by decide +kernel

private lemma basis30 : hasBasis 30 := by decide +kernel

private lemma basis31 : hasBasis 31 := by decide +kernel

private lemma basis32 : hasBasis 32 := by decide +kernel

private lemma basis33 : hasBasis 33 := by decide +kernel

private lemma basis34 : hasBasis 34 := by decide +kernel

private lemma basis35 : hasBasis 35 := by decide +kernel

private lemma basis36 : hasBasis 36 := by decide +kernel

private lemma basis37 : hasBasis 37 := by decide +kernel

private lemma basis38 : hasBasis 38 := by decide +kernel

private lemma basis39 : hasBasis 39 := by decide +kernel

private lemma basis40 : hasBasis 40 := by decide +kernel

private lemma basis41 : hasBasis 41 := by decide +kernel

private lemma basis42 : hasBasis 42 := by decide +kernel

private lemma basis43 : hasBasis 43 := by decide +kernel

private lemma basis44 : hasBasis 44 := by decide +kernel

private lemma basis45 : hasBasis 45 := by decide +kernel

private lemma basis46 : hasBasis 46 := by decide +kernel

private lemma basis47 : hasBasis 47 := by decide +kernel

private lemma basis48 : hasBasis 48 := by decide +kernel

private lemma basis49 : hasBasis 49 := by decide +kernel

private lemma basis50 : hasBasis 50 := by decide +kernel

private lemma basis51 : hasBasis 51 := by decide +kernel

private lemma basis52 : hasBasis 52 := by decide +kernel

private lemma basis53 : hasBasis 53 := by decide +kernel

private lemma basis54 : hasBasis 54 := by decide +kernel

private lemma basis55 : hasBasis 55 := by decide +kernel

private lemma basis56 : hasBasis 56 := by decide +kernel

private lemma basis57 : hasBasis 57 := by decide +kernel

private lemma basis58 : hasBasis 58 := by decide +kernel

private lemma basis59 : hasBasis 59 := by decide +kernel

private lemma basis60 : hasBasis 60 := by decide +kernel

private lemma basis61 : hasBasis 61 := by decide +kernel

private lemma basis62 : hasBasis 62 := by decide +kernel

private lemma basis63 : hasBasis 63 := by decide +kernel

private lemma basis64 : hasBasis 64 := by decide +kernel

private lemma basis65 : hasBasis 65 := by decide +kernel

private lemma basis66 : hasBasis 66 := by decide +kernel

private lemma basis67 : hasBasis 67 := by decide +kernel

private lemma basis68 : hasBasis 68 := by decide +kernel

private lemma basis69 : hasBasis 69 := by decide +kernel

private lemma basis70 : hasBasis 70 := by decide +kernel

private lemma transforms (i : I) : hasBasis i := by
  fin_cases i
  · exact basis0
  · exact basis1
  · exact basis2
  · exact basis3
  · exact basis4
  · exact basis5
  · exact basis6
  · exact basis7
  · exact basis8
  · exact basis9
  · exact basis10
  · exact basis11
  · exact basis12
  · exact basis13
  · exact basis14
  · exact basis15
  · exact basis16
  · exact basis17
  · exact basis18
  · exact basis19
  · exact basis20
  · exact basis21
  · exact basis22
  · exact basis23
  · exact basis24
  · exact basis25
  · exact basis26
  · exact basis27
  · exact basis28
  · exact basis29
  · exact basis30
  · exact basis31
  · exact basis32
  · exact basis33
  · exact basis34
  · exact basis35
  · exact basis36
  · exact basis37
  · exact basis38
  · exact basis39
  · exact basis40
  · exact basis41
  · exact basis42
  · exact basis43
  · exact basis44
  · exact basis45
  · exact basis46
  · exact basis47
  · exact basis48
  · exact basis49
  · exact basis50
  · exact basis51
  · exact basis52
  · exact basis53
  · exact basis54
  · exact basis55
  · exact basis56
  · exact basis57
  · exact basis58
  · exact basis59
  · exact basis60
  · exact basis61
  · exact basis62
  · exact basis63
  · exact basis64
  · exact basis65
  · exact basis66
  · exact basis67
  · exact basis68
  · exact basis69
  · exact basis70

private lemma gc0 : numGen 0 = gens 0 := by decide +kernel

private lemma gc1 : numGen 1 = gens 1 := by decide +kernel

private lemma gc2 : numGen 2 = gens 2 := by decide +kernel

private lemma gc3 : numGen 3 = gens 3 := by decide +kernel

private lemma gc4 : numGen 4 = gens 4 := by decide +kernel

private lemma gc5 : numGen 5 = gens 5 := by decide +kernel

private lemma gc6 : numGen 6 = gens 6 := by decide +kernel

private lemma gc7 : numGen 7 = gens 7 := by decide +kernel

private lemma gc8 : numGen 8 = gens 8 := by decide +kernel

private lemma gc9 : numGen 9 = gens 9 := by decide +kernel

private lemma gc10 : numGen 10 = gens 10 := by decide +kernel

private lemma gc11 : numGen 11 = gens 11 := by decide +kernel

private lemma gc12 : numGen 12 = gens 12 := by decide +kernel

private lemma gc13 : numGen 13 = gens 13 := by decide +kernel

private lemma gc14 : numGen 14 = gens 14 := by decide +kernel

private lemma gc15 : numGen 15 = gens 15 := by decide +kernel

private lemma gc16 : numGen 16 = gens 16 := by decide +kernel

private lemma gc17 : numGen 17 = gens 17 := by decide +kernel

private lemma gc18 : numGen 18 = gens 18 := by decide +kernel

private lemma gc19 : numGen 19 = gens 19 := by decide +kernel

private lemma gc20 : numGen 20 = gens 20 := by decide +kernel

private lemma gc21 : numGen 21 = gens 21 := by decide +kernel

private lemma gc22 : numGen 22 = gens 22 := by decide +kernel

private lemma gc23 : numGen 23 = gens 23 := by decide +kernel

private lemma gc24 : numGen 24 = gens 24 := by decide +kernel

private lemma gc25 : numGen 25 = gens 25 := by decide +kernel

private lemma gc26 : numGen 26 = gens 26 := by decide +kernel

private lemma gc27 : numGen 27 = gens 27 := by decide +kernel

private lemma gc28 : numGen 28 = gens 28 := by decide +kernel

private lemma gc29 : numGen 29 = gens 29 := by decide +kernel

private lemma gc30 : numGen 30 = gens 30 := by decide +kernel

private lemma gc31 : numGen 31 = gens 31 := by decide +kernel

private lemma gc32 : numGen 32 = gens 32 := by decide +kernel

private lemma gc33 : numGen 33 = gens 33 := by decide +kernel

private lemma gc34 : numGen 34 = gens 34 := by decide +kernel

private lemma gc35 : numGen 35 = gens 35 := by decide +kernel

private lemma gc36 : numGen 36 = gens 36 := by decide +kernel

private lemma gc37 : numGen 37 = gens 37 := by decide +kernel

private lemma gc38 : numGen 38 = gens 38 := by decide +kernel

private lemma gc39 : numGen 39 = gens 39 := by decide +kernel

private lemma gc40 : numGen 40 = gens 40 := by decide +kernel

private lemma gc41 : numGen 41 = gens 41 := by decide +kernel

private lemma gc42 : numGen 42 = gens 42 := by decide +kernel

private lemma gc43 : numGen 43 = gens 43 := by decide +kernel

private lemma gc44 : numGen 44 = gens 44 := by decide +kernel

private lemma gc45 : numGen 45 = gens 45 := by decide +kernel

private lemma gc46 : numGen 46 = gens 46 := by decide +kernel

private lemma gc47 : numGen 47 = gens 47 := by decide +kernel

private lemma gc48 : numGen 48 = gens 48 := by decide +kernel

private lemma gc49 : numGen 49 = gens 49 := by decide +kernel

private lemma gc50 : numGen 50 = gens 50 := by decide +kernel

private lemma gc51 : numGen 51 = gens 51 := by decide +kernel

private lemma gc52 : numGen 52 = gens 52 := by decide +kernel

private lemma gc53 : numGen 53 = gens 53 := by decide +kernel

private lemma gc54 : numGen 54 = gens 54 := by decide +kernel

private lemma gc55 : numGen 55 = gens 55 := by decide +kernel

private lemma gc56 : numGen 56 = gens 56 := by decide +kernel

private lemma gc57 : numGen 57 = gens 57 := by decide +kernel

private lemma gc58 : numGen 58 = gens 58 := by decide +kernel

private lemma gc59 : numGen 59 = gens 59 := by decide +kernel

private lemma gc60 : numGen 60 = gens 60 := by decide +kernel

private lemma gc61 : numGen 61 = gens 61 := by decide +kernel

private lemma gc62 : numGen 62 = gens 62 := by decide +kernel

private lemma gc63 : numGen 63 = gens 63 := by decide +kernel

private lemma gc64 : numGen 64 = gens 64 := by decide +kernel

private lemma gc65 : numGen 65 = gens 65 := by decide +kernel

private lemma gc66 : numGen 66 = gens 66 := by decide +kernel

private lemma gc67 : numGen 67 = gens 67 := by decide +kernel

private lemma gc68 : numGen 68 = gens 68 := by decide +kernel

private lemma gc69 : numGen 69 = gens 69 := by decide +kernel

private lemma gc70 : numGen 70 = gens 70 := by decide +kernel

private lemma genCounts (i : I) : numGen i = gens i := by
  fin_cases i
  · exact gc0
  · exact gc1
  · exact gc2
  · exact gc3
  · exact gc4
  · exact gc5
  · exact gc6
  · exact gc7
  · exact gc8
  · exact gc9
  · exact gc10
  · exact gc11
  · exact gc12
  · exact gc13
  · exact gc14
  · exact gc15
  · exact gc16
  · exact gc17
  · exact gc18
  · exact gc19
  · exact gc20
  · exact gc21
  · exact gc22
  · exact gc23
  · exact gc24
  · exact gc25
  · exact gc26
  · exact gc27
  · exact gc28
  · exact gc29
  · exact gc30
  · exact gc31
  · exact gc32
  · exact gc33
  · exact gc34
  · exact gc35
  · exact gc36
  · exact gc37
  · exact gc38
  · exact gc39
  · exact gc40
  · exact gc41
  · exact gc42
  · exact gc43
  · exact gc44
  · exact gc45
  · exact gc46
  · exact gc47
  · exact gc48
  · exact gc49
  · exact gc50
  · exact gc51
  · exact gc52
  · exact gc53
  · exact gc54
  · exact gc55
  · exact gc56
  · exact gc57
  · exact gc58
  · exact gc59
  · exact gc60
  · exact gc61
  · exact gc62
  · exact gc63
  · exact gc64
  · exact gc65
  · exact gc66
  · exact gc67
  · exact gc68
  · exact gc69
  · exact gc70

private lemma totals :
    (∀ i : I, numGen i = gens i) ∧
      (∀ j : Fin 8,
          let d := j.val + 1
          ((univ : Finset I).filter fun i => n i = d).card =
              ![2, 1, 2, 3, 6, 9, 18, 30] j ∧
            ((univ : Finset I).filter fun i => n i = d ∧ sm i = 1).card =
                ![2, 1, 1, 2, 3, 5, 9, 16] j ∧
              (∑ i : I, if n i = d then gens i else 0) =
                ![2, 1, 2, 8, 21, 72, 250, 884] j) ∧
        ((univ : Finset I).filter fun i => sm i = 1).card = 39 :=
  ⟨genCounts, by decide +kernel, by decide +kernel⟩

/-- **Invariant factors of a rank-two Drinfeld module through degree eight.**
For every monic irreducible $f\in\mathbf F_2[T]$ of degree $1\le d\le8$, put
$k_f=\mathbf F_2[T]/(f)$ and $\theta=T\bmod f$. Let $U$ act on $k_f$ by
$$L_f(x)=\theta x+(\theta+1)x^2+x^4.$$
Exactly 39 of the 71 resulting $\mathbf F_2[U]$-modules are cyclic. The counts by
increasing degree are $2,1,1,2,3,5,9,16$, out of $2,1,2,3,6,9,18,30$. Summing the
numbers of cyclic generators gives $2,1,2,8,21,72,250,884$ in those degrees.

For $f=T^8+T^4+T^3+T+1$ the invariant factors are $U^3+U$ and $U^5+U^3$.
For $f=T^8+T^6+T^3+T^2+1$ they are $U^3+U^2$ and $U^5+U^4$.
Test
irreducibility by trial factors through half the degree. For each $f$ there are
monic $s\mid t$ with $\deg s+\deg t=d$. A change of basis and its inverse carry
multiplication by $U$ on $\mathbf F_2[U]/s\oplus\mathbf F_2[U]/t$ to $L_f$.
The basis maps take sums of basis vectors to sums of their images. Thus $s=1$
is precisely the cyclic case; then generators correspond to residues coprime to
$t$. The counts concern just the stated finite degrees.

Source: A. C. Cojocaru, [Primes, elliptic curves and cyclic groups: a synopsis](https://swc-math.github.io/aws/2016/2016CojocaruNotes.pdf#page=34),
§11.2, eq. (41), p. 34. The reduced module and its invariant-factor interpretation
are from the lecture; the action and its finite census are derived here. -/
public theorem invariant_factors_of_rank_two_drinfeld_reductions_through_degree_eight :
    let bit (v j : ℕ) := (v >>> j) % 2
    let times (u v : ℕ) :=
      (List.range 9).foldl (fun z j => if bit v j = 1 then z ^^^ (u <<< j) else z) 0
    let rem (v m : ℕ) :=
      ((List.range 17).reverse).foldl
        (fun z j => if m ≠ 0 ∧ bit z (m.log2 + j) = 1 then z ^^^ (m <<< j) else z) v
    let act (f x : ℕ) :=
      let y := rem (times x x) f
      rem ((x <<< 1) ^^^ y ^^^ (y <<< 1) ^^^ times y y) f
    let lin (m v : ℕ) :=
      (List.range 8).foldl
        (fun z j => if bit v j = 1 then z ^^^ ((m >>> (8 * j)) % 256) else z) 0
    let move (a b x : ℕ) :=
      let k := a.log2
      rem ((x % 2 ^ k) <<< 1) a + 2 ^ k * rem ((x / 2 ^ k) <<< 1) b
    ∃ f s t d gen u v : Fin 71 → ℕ,
      ∃ gcd : ℕ → ℕ → ℕ → ℕ,
        (∀ a b, gcd 0 a b = a) ∧
          (∀ k a b, gcd (k + 1) a b = if b = 0 then a else gcd k b (rem a b)) ∧
            (∀ p : Fin 512,
                (2 ≤ p.val ∧
                    ((List.range 30).any fun j =>
                        let g := j + 2
                        decide (2 * g.log2 ≤ p.val.log2 ∧ rem p.val g = 0)) =
                      false) ↔
                  ∃! i : Fin 71, f i = p.val) ∧
              (∀ i : Fin 71,
                  d i = (f i).log2 ∧
                    rem (t i) (s i) = 0 ∧
                      (s i).log2 + (t i).log2 = d i ∧
                        ∀ x : Fin (2 ^ (d i)),
                          let a := lin (u i) x.val
                          let b := lin (v i) x.val
                          a < 2 ^ (d i) ∧
                            b < 2 ^ (d i) ∧
                              lin (v i) a = x.val ∧
                                lin (u i) b = x.val ∧
                                  act (f i) a = lin (u i) (move (s i) (t i) x.val)) ∧
                (∀ i,
                    gen i =
                      if s i = 1 then
                        ((range (2 ^ d i)).filter fun x => gcd 10 x (t i) = 1).card
                      else 0) ∧
                  (∀ j : Fin 8,
                      let k := j.val + 1
                      ((univ : Finset (Fin 71)).filter fun i => d i = k).card =
                          ![2, 1, 2, 3, 6, 9, 18, 30] j ∧
                        ((univ : Finset (Fin 71)).filter fun i =>
                                d i = k ∧ s i = 1).card =
                            ![2, 1, 1, 2, 3, 5, 9, 16] j ∧
                          (∑ i : Fin 71, if d i = k then gen i else 0) =
                            ![2, 1, 2, 8, 21, 72, 250, 884] j) ∧
                    ((univ : Finset (Fin 71)).filter fun i => s i = 1).card = 39 ∧
                      (∃ i, f i = 283 ∧ s i = 10 ∧ t i = 40) ∧
                        (∃ i, f i = 333 ∧ s i = 12 ∧ t i = 48) := by
  intro bit times rem act lin move
  refine
    ⟨pol, sm, lg, n, gens, basis, back, gc, fun _ _ => rfl, fun _ _ _ => rfl, ?_, fun i =>
      ⟨(primes.1 i).2.2.2.2, transforms i⟩, fun i => (totals.1 i).symm, totals.2.1,
      totals.2.2, by decide +kernel, by decide +kernel⟩
  intro p; constructor
  · rintro ⟨hp, hf⟩; refine ⟨index p.val, primes.2 p hp hf, ?_⟩; intro j hj
    exact (primes.1 j).2.2.2.1.symm.trans (congrArg index hj)
  · rintro ⟨i, hi, _⟩; rw [← hi]; exact ⟨(primes.1 i).1, (primes.1 i).2.2.1⟩


end BinaryDrinfeldReductions
