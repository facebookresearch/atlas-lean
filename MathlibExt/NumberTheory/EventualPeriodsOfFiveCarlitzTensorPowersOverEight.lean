/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# Finite dynamics of Carlitz tensor powers over eight elements
-/
namespace CarlitzTensorDynamics
open Finset Polynomial
local macro "carlitzDigits%[" ns:num,* "]" : term => do
  let v := ns.getElems.foldl (fun a n => a * 2 ^ 192 + n.getNat) 0
  return Lean.quote v

private abbrev I :=
  Fin 5

private def n (i : I) : ℕ :=
  i.val + 1

private def d (i : I) : ℕ :=
  3 * n i

private def M (i : I) : ℕ :=
  8 ^ (n i)

private def h : I → ℕ :=
  ![1, 2, 1, 4, 1]

private def period : I → ℕ :=
  ![2, 4, 30, 8, 8190]

private def jointCount : I → ℕ :=
  ![2, 24, 120, 1920, 8190]

private def seed : I → ℕ :=
  ![4, 2, 3, 2, 4]

private def coord (x j : ℕ) : ℕ :=
  (x >>> (3 * j)) % 8

private def timesTheta (a : ℕ) : ℕ :=
  if a < 4 then 2 * a else ((2 * a) % 8) ^^^ 3

private def sq (a : ℕ) : ℕ :=
  (![0, 1, 4, 5, 6, 7, 2, 3] : Fin 8 → ℕ) (Fin.ofNat 8 a)

private def loMask : I → ℕ :=
  ![1, 9, 73, 585, 4681]

private def step (i : I) (x : ℕ) : ℕ :=
  let top := (x >>> 2) &&& loMask i
  let low := x &&& (3 * loMask i)
  ((low <<< 1) ^^^ top ^^^ (top <<< 1)) ^^^ (x >>> 3) ^^^ (sq (x % 8) <<< (3 * i.val))

private def comb (f : ℕ → ℕ) (m x : ℕ) : ℕ :=
  (List.range m).foldl (fun v j => if x.testBit j then v ^^^ f j else v) 0

private def eval {K : Type*} [Field K] (t : K) (x : ℕ) : K :=
  (![0, 1, t, 1 + t, t ^ 2, 1 + t ^ 2, t + t ^ 2, 1 + t + t ^ 2] : Fin 8 → K)
    (Fin.ofNat 8 x)

private lemma arithmetic {K : Type*} [Field K] (t : K) (hz : (2 : K) = 0)
    (ht : t ^ 3 = t + 1) :
    (∀ a b : Fin 8, eval t (a.val ^^^ b.val) = eval t a.val + eval t b.val) ∧
      (∀ a : Fin 8, eval t (timesTheta a.val) = t * eval t a.val) ∧
        (∀ a : Fin 8, eval t (sq a.val) = (eval t a.val) ^ 2) := by
  constructor
  · intro a b; fin_cases a <;> fin_cases b
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; ring
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; ring
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; ring
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t - 1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t - 1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; ring
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; ring
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; ring
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; ring
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2 - 1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2 - 1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; ring
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2 - t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2 - t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t - 1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2 - 1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2 - t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t ^ 2 - t - 1) * hz
  constructor
  · intro a; fin_cases a
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (0) * ht + (0) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (0) * ht + (0) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * ht + (0) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * ht + (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * ht + (0) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-1) * ht + (-t) * hz
  · intro a; fin_cases a
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (0) * ht + (-t) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]; linear_combination (-t) * ht + (0) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
      linear_combination (-t) * ht + (-t ^ 2) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
      linear_combination (-t - 2) * ht + (-t ^ 2 - t - 1) * hz
    · norm_num [eval, timesTheta, sq, Fin.ofNat]
      linear_combination (-t - 2) * ht + (-2 * t ^ 2 - 2 * t - 1) * hz

private def ncycles : I → ℕ :=
  ![3, 6, 18, 36, 6]

private def base0 (g : ℕ) : ℕ :=
  if g < 2 then (0 + 1 * (g - 0)) else (2 + 2 * (g - 2))

private def len0 (g : ℕ) : ℕ :=
  if g < 2 then 1 else 2

private def which0 (k : ℕ) : ℕ :=
  if k < 2 then (0 + (k - 0) / 1) else (2 + (k - 2) / 2)

private def base1 (g : ℕ) : ℕ :=
  if g < 2 then (0 + 1 * (g - 0))
  else if g < 3 then (2 + 2 * (g - 2)) else (4 + 4 * (g - 3))

private def len1 (g : ℕ) : ℕ :=
  if g < 2 then 1 else if g < 3 then 2 else 4

private def which1 (k : ℕ) : ℕ :=
  if k < 2 then (0 + (k - 0) / 1)
  else if k < 4 then (2 + (k - 2) / 2) else (3 + (k - 4) / 4)

private def base2 (g : ℕ) : ℕ :=
  if g < 2 then (0 + 1 * (g - 0))
  else
    if g < 3 then (2 + 2 * (g - 2))
    else
      if g < 5 then (4 + 3 * (g - 3))
      else
        if g < 6 then (10 + 6 * (g - 5))
        else if g < 14 then (16 + 15 * (g - 6)) else (136 + 30 * (g - 14))

private def len2 (g : ℕ) : ℕ :=
  if g < 2 then 1
  else
    if g < 3 then 2
    else if g < 5 then 3 else if g < 6 then 6 else if g < 14 then 15 else 30

private def which2 (k : ℕ) : ℕ :=
  if k < 2 then (0 + (k - 0) / 1)
  else
    if k < 4 then (2 + (k - 2) / 2)
    else
      if k < 10 then (3 + (k - 4) / 3)
      else
        if k < 16 then (5 + (k - 10) / 6)
        else if k < 136 then (6 + (k - 16) / 15) else (14 + (k - 136) / 30)

private def base3 (g : ℕ) : ℕ :=
  if g < 2 then (0 + 1 * (g - 0))
  else
    if g < 3 then (2 + 2 * (g - 2))
    else if g < 6 then (4 + 4 * (g - 3)) else (16 + 8 * (g - 6))

private def len3 (g : ℕ) : ℕ :=
  if g < 2 then 1 else if g < 3 then 2 else if g < 6 then 4 else 8

private def which3 (k : ℕ) : ℕ :=
  if k < 2 then (0 + (k - 0) / 1)
  else
    if k < 4 then (2 + (k - 2) / 2)
    else if k < 16 then (3 + (k - 4) / 4) else (6 + (k - 16) / 8)

private def base4 (g : ℕ) : ℕ :=
  if g < 2 then (0 + 1 * (g - 0))
  else
    if g < 3 then (2 + 2 * (g - 2))
    else if g < 5 then (4 + 4095 * (g - 3)) else (8194 + 8190 * (g - 5))

private def len4 (g : ℕ) : ℕ :=
  if g < 2 then 1 else if g < 3 then 2 else if g < 5 then 4095 else 8190

private def which4 (k : ℕ) : ℕ :=
  if k < 2 then (0 + (k - 0) / 1)
  else
    if k < 4 then (2 + (k - 2) / 2)
    else if k < 8194 then (3 + (k - 4) / 4095) else (5 + (k - 8194) / 8190)

private def lens (i : I) (k : ℕ) : ℕ :=
  ![len0, len1, len2, len3, len4] i k

private def start (i : I) (k : ℕ) : ℕ :=
  ![base0, base1, base2, base3, base4] i k

private def cycleIdx (i : I) (k : ℕ) : ℕ :=
  ![which0, which1, which2, which3, which4] i k

private def forward0v0 : ℕ :=
  0x9bd2d0

private def forward0 (k : ℕ) : ℕ :=
  ((forward0v0) >>> (3 * (k % 256))) % 8

private def forward1v0 : ℕ :=
  carlitzDigits%[
    0x986e9a3ae4b20e37ffacbdd74f33ef1246387be0a2b0cc10,
    0x269575d96a8a841f5dedb9c7534228c51b4d679165f1c800]

private def forward1 (k : ℕ) : ℕ :=
  ((forward1v0) >>> (6 * (k % 256))) % 64

private def forward2v0 (k : ℕ) : ℕ :=
  (if k < 256 then
    carlitzDigits%[
      0x40dc9ff0ca9a82de9c98b09c710b9a0165418a39c2fe4813,
      0xc610fb1bf12f88f5255c17f891346ec85cd9a280b37d427b,
      0x22ae98831a7e2feb39e3cd697843d231e4322623fe336242,
      0xfc83bee1ef3887b0f7871d91f634d70e74b024d09773ae,
      0x191d7da52e78a3649586d499dd9227ccdab297ca16336563,
      0x6e8d114728677ac18d99f1275dd31a266fcb5a9a2ad8e183,
      0x27dd2f64f004c8db5b2a581dfdd416d5758df137684745d,
      0xe380330c7ad6f44cf1b7943993b53f80f664fd714b15f62b,
      0x8af6d4a74e548f3b650db24ee9a1234c5acaba67840dcd15,
      0xfc82af28a17777ac2583bd30471f5066b2aa2868cf5899db,
      0x23b82f1c72d933a19707ec05d29590770b124632ea1ff33b,
      0xc2d34e695d5d9a31dab2609787107b226ddf10ba7af3e600]
  else
    carlitzDigits%[
      0xb8a09197f6bc931e7ce10c70a767ec399d3d92b58c392067,
      0xfc6bc670c49dd1dadaa39a3e1870cd79899b02fc8d9cb288,
      0x3b239607326a6ecb9614344de8bbae29687ce14a8a89e501,
      0xbda236640ce1bcafa4b6a79595f54d6847d0ff037b62897b,
      0x72bcada3ad3da1e276f78e3487bf240d375c63a2220878c2,
      0xbe64fdb284b1b3a532660f1047f6087245cc997435d7d01b,
      0x624dc35e995367a8274d5a7903b5d5276c458b3971479a42,
      0xecb1ab6c4ac75c9aa29cf18b535572c65b426c4dd5ba21c0,
      0xdf5853e754599b317e80737677724a51d4238ef5ad1807f0,
      0xc01ccef8489b8200f34ad98fb8e1677c97b8a6af9a52182b,
      0xd83fecd014c13fa5fd3278cf65ce35e5cde13c53da60cc92,
      0x1637bc13e20288b893b6e6fcb25ade61cc21afe5ed394352])

private def forward2 (k : ℕ) : ℕ :=
  ((forward2v0 k) >>> (9 * (k % 256))) % 512

private def forward3v0 (k : ℕ) : ℕ :=
  (if k < 2048 then
    (if k < 1024 then
      (if k < 512 then
        (if k < 256 then
          carlitzDigits%[
            0x5115ef0a105fc5fca19ef91166f6913df321f21fdfa91a6f,
            0x9299d7c99c670670995d7529a57aa9fe7f193193e76a9657,
            0x6866783363c8fc8f36a78a865f85060480b6cb6c489069f8,
            0xabea40f0eff03f030e6406be9c093ec70c8e08e07053e5c0,
            0x4be44010e1f0df0d0e8408be7c073e27028ee8ee70b3ebc0,
            0x17e1804ce4308308ced80d7e2002fe7b074eb4ebb0efee00,
            0xb11befea1e5f25f2a17ef71186f891ddfd211211df49146f,
            0xd46db88f68084084f61b8146e38ec6b88b767767882c6238,
            0x7297d7299267e67e99bd7b294574a91e7119d19de78a9857,
            0x2e92177597a7ba7b59e17ee91971694274d98d9827d69d97,
            0x886878d36dc81c8136478486bf8b06e48eb62b62487067f8,
            0xed1e2fb61b9f79f76122f2d1dafd5181f8e14e141f1511af,
            0xd102f56159f99f961c2fcd13af35161f6e1ae1a1ff51faf,
            0x3463b86f6608a08af6fb8f460380c6588576976988cc6c38,
            0xce9c179599a75a75590170e9f97f69a27ad96d9627369397,
            0xf7ef80acea306306ce38037ec00cfe9b094e54e5b00fe000]
        else
          carlitzDigits%[
            0x7c9737279287e87e79b37bc94b74491071f9df9d078498b7,
            0x3e93176596a7aa7a59f17fe90970695275d99d9927c69c97,
            0xf1afe4aaaa546546aa3e431ac64c9a9d492a52a5d409a064,
            0x9029fccb2c4c04c0b25fc502a7ca82fccf323323cc68267c,
            0xe31ecfb81b7f77f7812cf231d4fdb18ff8014014ff1b114f,
            0x6296d7399367f67f99ad7a295575a90e7019c19ce79a9957,
            0x57558b0c503bc3bcc598b97560b6f53bb345f45fbbaf5a0b,
            0xf55fabae5a1b61b6e53ab355c2bcd599b96556559b0d502b,
            0x7d172f26129fe9fe61b2fbd14af45111f1e1de1d1f8518af,
            0xb46bb8ef6e082082f67b87468388c6d88d761761884c6438,
            0xb22bdce92e6c26c2927dc72285c8a2decd121121ec4a245c,
            0xd5eda08ee8104104ee1a015ee20edeb90b6e76e7902de220,
            0xc11cef9a195f55f5a10ef011f6ff91adfa216216df39136f,
            0x5465b80f6008c08cf69b89466386c6388376f76f88ac6a38,
            0xf4dfb3afda036036fd3b334dc33ccd98397d57d5830cd033,
            0xf66f98ad6a286286d6398366c18ce69a89565565a80e6018])
      else
        (if k < 768 then
          carlitzDigits%[
            0x91a9e4caac540540aa5e451aa64a9afd4f2a32a3d469a664,
            0x69e66032e3d0fd0f2ea60a9e5e051e0500aecaec5091e9e0,
            0x2112ef7a175fb5fba1eefe1116f1914df4218218dfd91d6f,
            0x1291d7499467867899dd7d292572a97e7719b19be7ea9e57,
            0xd75d8b8c583b43b4c518b175e0bef5bbbb457457bb2f520b,
            0x4a64581161e8de8d168588a67d8726268296e96e68b26bd8,
            0x9d192fc61c9f09f06152f5d1aafa51f1ffe13e131f6516af,
            0xf29fd7a99a676676993d7329c57ca99e79195195e70a9057,
            0x1b514b4054fb8fb805d4bdb52cb23577b785b85b7be35ecb,
            0x2a62587167e8be8b16e58ea61d8126468496896868d26dd8,
            0x64d6b33fd303f03ffdab3a4d5335cd08307dc7dc839cd933,
            0x3093f76b9647a47ab9ff7f090770895c75399399c7c89c77,
            0xe1aee4baab547547aa2e421ad64d9a8d482a42a4d419a164,
            0xe9ee60b2ebd07d072e26029ede0d1e8508ae4ae45011e1e0,
            0x9e291cc52cac0ac05251c5e2a9ca62f2cfd23d232c66269c,
            0xf31fcfa81a7f67f6813cf331c4fcb19ff9015015ff0b104f]
        else
          carlitzDigits%[
            0x8028fcdb2d4c14c1b24fc402b7cb82ecce322322cc78277c,
            0x9ad953c1dce30e301d5535adad3a2df63f9d39d36362d6d3,
            0x1fa10444a4b48b484ad04dfa28427a7347cabcab34e7ae84,
            0xc6dc939dd9235235dd09306df13fedaa3a5d65d6a33ed313,
            0xb95b6be25edb2db22576b7958eb815d5bda51a515b4154eb,
            0xa3aac4f8af7437438a6c463a9449bacf4c0a00a0f45ba544,
            0x26d2937dd723b23bdde93e6d1131ed4a345d85d8a3dedd13,
            0xffaf04a4aab46b464a3043fac84c7a9349ca5ca53407a084,
            0x1ad15341d4e38e381dd53dad2d322d76379db9db63e2ded3,
            0xa09af7fb9f473473b96f7609977989cc7c390390c7589577,
            0x27528b7c573bb3bbc5e8be7510b1f54bb4458458bbdf5d0b,
            0x7557ab2e521be1bee5babb5542b4d519b165d65d9b8d582b,
            0xc3acc498a97457458a0c403af44fbaaf4a0a60a6f43ba344,
            0xdf1d0f8418bf4bf44110f1f1e8fe71b3fbc17c173f27128f,
            0x3da32466a694a94a6af24fda0a405a5145ea9ea914c5aca4,
            0xf02ffcab2a4c64c6b23fc302c7cc829cc9325325cc08207c]))
    else
      (if k < 1536 then
        (if k < 1280 then
          carlitzDigits%[
            0xb504b5055fb9fb905c4bcb53cb33567b685a85a7bf35fcb,
            0x53a5c408a074c74c8a9c493a6446ba3f430af0aff4abaa44,
            0x19e16042e4d08d082ed60d9e2e021e7507aebaeb50e1eee0,
            0xa11aeffa1f5f35f3a16ef61196f991cdfc210210df59156f,
            0xadaa24f6af9439436a6246da9a495ac14cea0ea01455a5a4,
            0x36d3936dd623a23addf93f6d0130ed5a355d95d9a3cedc13,
            0x866898dd6d281281d6498466b18be6ea8e562562a87e6718,
            0xfd1f2fa61a9f69f66132f3d1cafc5191f9e15e151f0510af,
            0xad05351d5e39e391dc53cad3d332d66369da9da63f2dfd3,
            0xd95d6b8258db4db42516b195eebe15b5bba57a575b2152eb,
            0x5a65580160e8ce8c169589a66d8626368396f96f68a26ad8,
            0xe4deb3bfdb037037fd2b324dd33dcd88387d47d4831cd133,
            0x8fa804d4adb41b414a4044fab84b7ae34eca2ca23477a784,
            0x20fc5b254c94c9b2cfcc0237c3826cc632a32accf82f7c,
            0x25e2a07ee710b10beeea0e5e1201de49046e86e890dded20,
            0xfe2f1ca52aac6ac65231c3e2c9cc6292c9d25d252c06209c]
        else
          carlitzDigits%[
            0x6c9637379387f87f79a37ac95b75490070f9cf9c079499b7,
            0x47548b1c513bd3bdc588b87570b7f52bb245e45ebbbf5b0b,
            0x8c9837d79d871871794374c9bb7b49e07ef92f92077497b7,
            0x1a0e45aa5549549aace4c1a36439a6d462aa2aad4f9af64,
            0xaf1a0ff41fbf3bf34160f6f198f971c3fcc10c103f57158f,
            0xbdab24e6ae9429426a7247da8a485ad14dea1ea11445a4a4,
            0x4f140f1411bfdbfd4180f8f178f77123f2c1ec1e3fb71b8f,
            0xfb5f4ba05afb6fb60534b3b5ccbc3597b98558557b0350cb,
            0x81a8e4daad541541aa4e441ab64b9aed4e2a22a2d479a764,
            0x1021fc4b244c84c8b2dfcd0227c2827cc732b32bcce82e7c,
            0x5c253c07208cc8cc7293c9c26bc64230c3f2ff2f0ca42abc,
            0x8318cfd81d7f17f1814cf431b4fbb1effe012012ff7b174f,
            0x9b594bc05cfb0fb00554b5b5acba35f7bf8538537b6356cb,
            0x9559abce5c1b01b0e55ab555a2bad5f9bf6536539b6d562b,
            0x8558abde5d1b11b1e54ab455b2bbd5e9be6526529b7d572b,
            0xfc9f37a79a876876793373c9cb7c499079f95f95070490b7])
      else
        (if k < 1792 then
          carlitzDigits%[
            0xe7ee80bceb307307ce28027ed00dfe8b084e44e4b01fe100,
            0x8e281cd52dac1ac15241c4e2b9cb62e2ced22d222c76279c,
            0x8ad853d1dde31e311d4534adbd3b2de63e9d29d26372d7d3,
            0x6666983d6328f28fd6a98a665185e60a8056c56ca89e6918,
            0xbbeb40e0eef02f020e7407be8c083ed70d8e18e17043e4c0,
            0x28d27373d7c3bc3b3de73e8d1f310d4434bd8bd843d0ddf3,
            0xefae04b4abb47b474a2042fad84d7a8348ca4ca43417a184,
            0xf9ef60a2ead06d062e36039ece0c1e9509ae5ae55001e0e0,
            0xe66e98bd6b287287d6298266d18de68a88564564a81e6118,
            0x4d0b35fd5039039fdcb3c4d3333cd68367da7da83fcdf33,
            0xc95c6b9259db5db52506b095febf15a5baa56a565b3153eb,
            0x23a2c478a774b74b8aec4e3a1441ba4f440a80a8f4dbad44,
            0x99e960c2ecd00d002e56059eae0a1ef50fae3ae35061e6e0,
            0x1e211c4524ac8ac852d1cde229c26272c7d2bd2b2ce62e9c,
            0x4c243c17218cd8cd7283c8c27bc74220c2f2ef2e0cb42bbc,
            0xfadf53a1dae36e361d3533adcd3c2d96399d59d56302d0d3]
        else
          carlitzDigits%[
            0x550ab5e551b91b9e5cabc5532b3d569b665a65a9bfd5f2b,
            0x43a4c418a174d74d8a8c483a7447ba2f420ae0aef4bbab44,
            0x6026fc3b234cf4cfb2afca0257c5820cc032c32ccc98297c,
            0xdc2d3c87288c48c47213c1c2ebce42b0cbf27f270c2422bc,
            0x3c233c67268ca8ca72f3cfc20bc04250c5f29f290cc42cbc,
            0x7ad75321d2e3ee3e1db53bad4d342d16319dd9dd6382d8d3,
            0x59556b0250dbcdbc2596b9956eb61535b3a5fa5f5ba15aeb,
            0xe55eabbe5b1b71b7e52ab255d2bdd589b86546549b1d512b,
            0x6d162f36139ff9ff61a2fad15af55101f0e1ce1c1f9519af,
            0xcdac2496a99459456a0240dafa4f5aa14aea6ea61435a3a4,
            0xcf1c0f9419bf5bf54100f0f1f8ff71a3fac16c163f37138f,
            0x4464b81f6108d08df68b88467387c6288276e76e88bc6b38,
            0x8d182fd61d9f19f16142f4d1bafb51e1fee12e121f7517af,
            0x8b584bd05dfb1fb10544b4b5bcbb35e7be8528527b7357cb,
            0xec9e37b79b877877792372c9db7d498078f94f94071491b7,
            0xf86f78a36ac86c8636378386cf8c069489b65b65480060f8])))
  else
    (if k < 3072 then
      (if k < 2560 then
        (if k < 2304 then
          carlitzDigits%[
            0x6316cf38137ff7ff81acfa3154f5b10ff001c01cff9b194f,
            0xddad2486a89449446a1241daea4e5ab14bea7ea71425a2a4,
            0xb6db93edde232232dd79376d8138edda3d5d15d1a34ed413,
            0x39536b6256dbadba25f6bf950eb01555b5a59a595bc15ceb,
            0x1c9137479487887879d37dc92b72497077f9bf9b07e49eb7,
            0xc75c8b9c593b53b5c508b075f0bff5abba456456bb3f530b,
            0x33a3c468a674a74a8afc4f3a0440ba5f450a90a9f4cbac44,
            0xe02efcbb2b4c74c7b22fc202d7cd828cc8324324cc18217c,
            0xe86e78b36bc87c8736278286df8d068488b64b64481061f8,
            0x14d1b34fd4038038fddb3d4d2332cd78377db7db83ecde33,
            0xb09bf7eb9e472472b97f7709877889dc7d391391c7489477,
            0x5e95170590a7ca7c599179e96976693273d9fd9f27a69a97,
            0x860785365c89c8936c78c863f83066486b6ab6a48f06ff8,
            0x5225dc09206cc6cc929dc92265c6a23ec312f12fecaa2a5c,
            0x9319cfc81c7f07f0815cf531a4fab1ffff013013ff6b164f,
            0xe29ed7b99b677677992d7229d57da98e78194194e71a9157]
        else
          carlitzDigits%[
            0x1551ab4e541b81b8e5dabd5522b2d579b765b65b9bed5e2b,
            0x3a63586166e8ae8a16f58fa60d8026568596996968c26cd8,
            0x1d112f46149f89f861d2fdd12af25171f7e1be1b1fe51eaf,
            0x4da42416a194d94d6a8248da7a475a2142eaeeae14b5aba4,
            0x7027fc2b224ce4ceb2bfcb0247c4821cc132d32dcc88287c,
            0xa5eaa0feef103103ee6a065e9209dec90c6e06e0905de520,
            0x4114ef1a115fd5fda18ef81176f7912df221e21edfb91b6f,
            0xeb5e4bb05bfb7fb70524b2b5dcbd3587b88548547b1351cb,
            0x7317cf28127fe7fe81bcfb3144f4b11ff101d01dff8b184f,
            0xa46ab8ff6f083083f66b86469389c6c88c760760885c6538,
            0xcbec4090e9f05f050e0400befc0f3ea70a8e68e67033e3c0,
            0xa8da73f3dfc33c333d67368d9f390dc43cbd0bd04350d5f3,
            0x5095f70b9047c47cb99f79096776893c7339f39fc7a89a77,
            0x1861784364c88c8836d78d862f82067487b6bb6b48e06ef8,
            0x2be24070e7f0bf0b0ee40ebe1c013e47048e88e870d3edc0,
            0xee2e1cb52bac7ac75221c2e2d9cd6282c8d24d242c16219c])
      else
        (if k < 2816 then
          carlitzDigits%[
            0xc09cf79b99475475b90f7009f77f89ac7a396396c7389377,
            0xde9d178598a74a74591171e9e97e69b27bd97d9727269297,
            0xb75b8bec5e3b23b2c578b77580b8f5dbbd451451bb4f540b,
            0xb3abc4e8ae7427428a7c473a8448badf4d0a10a1f44ba444,
            0x5f150f0410bfcbfc4190f9f168f67133f3c1fc1f3fa71a8f,
            0x8298d7d99d671671994d7429b57ba9ee7e192192e77a9757,
            0x11a1e44aa4548548aade4d1a26429a7d472ab2abd4e9ae64,
            0xd6dd938dd8234234dd19316de13eedba3b5d75d7a32ed213,
            0x9fa904c4acb40b404a5045faa84a7af34fca3ca33467a684,
            0x79e76022e2d0ed0e2eb60b9e4e041e1501aedaed5081e8e0,
            0x58d57303d0c3cc3c3d97398d6f360d3433bdfbdf43a0daf3,
            0x6fa60434a3b4fb4f4aa04afa58457a0340caccac3497a984,
            0x46d4931dd123d23ddd89386d7137ed2a325de5dea3bedb13,
            0x660985d65289289d6c98c663183e66a8656a56aa8fe6f18,
            0x4224dc19216cd6cd928dc82275c7a22ec212e12eecba2b5c,
            0xeade53b1dbe37e371d2532addd3d2d86389d49d46312d1d3]
        else
          carlitzDigits%[
            0x2c223c77278cb8cb72e3cec21bc14240c4f28f280cd42dbc,
            0x310cf58157f97f981ccfc3134f3b16ff601a01afffb1f4f,
            0x2462b87f6708b08bf6eb8e461381c6488476876888dc6d38,
            0x74d7b32fd203e03efdbb3b4d4334cd18317dd7dd838cd833,
            0x49546b1251dbddbd2586b8957eb71525b2a5ea5e5bb15beb,
            0x9c9937c79c870870795375c9ab7a49f07ff93f93076496b7,
            0x7867782362c8ec8e36b78b864f84061481b6db6d488068f8,
            0xd22ddc89286c46c4921dc122e5cea2becb127127ec2a225c,
            0xa6da93fddf233233dd69366d9139edca3c5d05d0a35ed513,
            0x4094f71b9147d47db98f78097777892c7239e39ec7b89b77,
            0x61a6e43aa354f54faaae4a1a56459a0d402ac2acd499a964,
            0x56d5930dd023c23cdd99396d6136ed3a335df5dfa3aeda13,
            0x7fa70424a2b4eb4e4ab04bfa48447a1341cadcad3487a884,
            0x3f130f6416bfabfa41f0fff108f07153f5c19c193fc71c8f,
            0x7b574b2052fbefbe05b4bbb54cb43517b185d85d7b8358cb,
            0xd3adc488a87447448a1c413ae44ebabf4b0a70a7f42ba244]))
    else
      (if k < 3584 then
        (if k < 3328 then
          carlitzDigits%[
            0xa75a8bfc5f3b33b3c568b67590b9f5cbbc450450bb5f550b,
            0xca6c589169e85e85160580a6fd8f26a68a966966683263d8,
            0x2222dc79276cb6cb92edce2215c1a24ec4128128ecda2d5c,
            0x1311cf48147f87f881dcfd3124f2b17ff701b01bffeb1e4f,
            0x5da52406a094c94c6a9249da6a465a3143eafeaf14a5aaa4,
            0x9e06052e5d09d092ec60c9e3e031e6506aeaaea50f1efe0,
            0xd8dd7383d8c34c343d17318def3e0db43bbd7bd74320d2f3,
            0xd09df78b98474474b91f7109e77e89bc7b397397c7289277,
            0x2da22476a794b94b6ae24eda1a415a4144ea8ea814d5ada4,
            0x89e860d2edd01d012e46049ebe0b1ee50eae2ae25071e7e0,
            0x67e6803ce330f30fcea80a7e5005fe0b004ec4ecb09fe900,
            0x3113ef6a165fa5faa1feff1106f0915df5219219dfc91c6f,
            0x6b564b3053fbffbf05a4bab55cb53507b085c85c7b9359cb,
            0xaa6a58f16fe83e83166586a69d8926c68c960960685265d8,
            0xdbed4080e8f04f040e1401beec0e3eb70b8e78e77023e2c0,
            0xd11def8a185f45f4a11ef111e6fe91bdfb217217df29126f]
        else
          carlitzDigits%[
            0xb8db73e3dec32c323d77378d8f380dd43dbd1bd14340d4f3,
            0x29526b7257dbbdbb25e6be951eb11545b4a58a585bd15deb,
            0x6556ab3e531bf1bfe5aaba5552b5d509b065c65c9b9d592b,
            0xba6b58e16ee82e82167587a68d8826d68d961961684264d8,
            0xa22adcf92f6c36c3926dc62295c9a2cecc120120ec5a255c,
            0xac2a3cf72f8c38c37263c6c29bc942c0ccf20f200c5425bc,
            0xbc2b3ce72e8c28c27273c7c28bc842d0cdf21f210c4424bc,
            0xc5eca09ee9105105ee0a005ef20fdea90a6e66e6903de320,
            0x5be54000e0f0cf0c0e9409be6c063e37038ef8ef70a3eac0,
            0x6e261c3523acfacf52a1cae259c56202c0d2cd2c2c96299c,
            0xcc2c3c97298c58c57203c0c2fbcf42a0caf26f260c3423bc,
            0x45e4a01ee110d10dee8a085e7207de29026ee6ee90bdeb20,
            0x7e0805ce5309309cec80c7e3003fe6b064ea4eab0ffef00,
            0xc8dc7393d9c35c353d07308dff3f0da43abd6bd64330d3f3,
            0xa95a6bf25fdb3db32566b6959eb915c5bca50a505b5155eb,
            0xda6d588168e84e84161581a6ed8e26b68b967967682262d8])
      else
        (if k < 3840 then
          carlitzDigits%[
            0x55e5a00ee010c10cee9a095e6206de39036ef6ef90adea20,
            0x7e271c2522aceace52b1cbe249c46212c1d2dd2d2c86289c,
            0xb5eba0eeee102102ee7a075e8208ded90d6e16e1904de420,
            0x38d37363d6c3ac3a3df73f8d0f300d5435bd9bd943c0dcf3,
            0x966998cd6c280280d6598566a18ae6fa8f563563a86e6618,
            0x84d8b3dfdd031031fd4b344db33bcde83e7d27d2837cd733,
            0x7667982d6228e28ed6b98b664184e61a8156d56da88e6818,
            0xc22cdc99296c56c5920dc022f5cfa2aeca126126ec3a235c,
            0x3223dc69266ca6ca92fdcf2205c0a25ec5129129ecca2c5c,
            0x6ad65331d3e3fe3f1da53aad5d352d06309dc9dc6392d9d3,
            0x2092f77b9747b47bb9ef7e091771894c74398398c7d89d77,
            0x986978c36cc80c8036578586af8a06f48fb63b63486066f8,
            0x94d9b3cfdc030030fd5b354da33acdf83f7d37d3836cd633,
            0xfa00454a5b49b494ac04cfa38437a6346caacaa34f7af84,
            0xbf1b0fe41ebf2bf24170f7f188f871d3fdc11c113f47148f,
            0xc46cb89f69085085f60b8046f38fc6a88a766766883c6338]
        else
          carlitzDigits%[
            0xe201c5525ac9ac952c1cce239c36262c6d2ad2a2cf62f9c,
            0x35e3a06ee610a10aeefa0f5e0200de59056e96e990cdec20,
            0x87e880dced301301ce48047eb00bfeeb0e4e24e2b07fe700,
            0x77e7802ce230e30eceb80b7e4004fe1b014ed4edb08fe800,
            0x48d47313d1c3dc3d3d87388d7f370d2432bdebde43b0dbf3,
            0x1661984d64288288d6d98d662182e67a8756b56ba8ee6e18,
            0x3be34060e6f0af0a0ef40fbe0c003e57058e98e970c3ecc0,
            0x97e980ccec300300ce58057ea00afefb0f4e34e3b06fe600,
            0x4e94171591a7da7d598178e97977692272d9ed9e27b69b97,
            0x71a7e42aa254e54eaabe4b1a46449a1d412ad2add489a864,
            0x2f120f7417bfbbfb41e0fef118f17143f4c18c183fd71d8f,
            0x290d7599567967999cd7c293573a96e7619a19ae7fa9f57,
            0xae9a17f59fa73a73596176e9997969c27cd90d9027569597,
            0x37538b6c563ba3bac5f8bf7500b0f55bb5459459bbcf5c0b,
            0xc9037579587987979c37cc93b73496076f9af9a07f49fb7,
            0xbe9b17e59ea72a72597177e9897869d27dd91d9127469497]))))

private def forward3 (k : ℕ) : ℕ :=
  ((forward3v0 k) >>> (12 * (k % 256))) % 4096

private def forward4v0 (k : ℕ) : ℕ :=
  (if k < 2048 then
    (if k < 1024 then
      (if k < 512 then
        (if k < 256 then
          carlitzDigits%[
            0x8f70052fc99bfc1c63297b910b64e13bf36c2c399c1c86b,
            0xc1cc584a74fb335777130cf25f1bace64231ee27b3e92ac3,
            0xe912ee63257ddbe07873b488ffb8eecf9c237eb54abb8e97,
            0xd76bc16d11cb9c57ace9ad77ebf40b4052efec70c95d905f,
            0x664242759f3a90314f3453791b5472ee1e20ad5aae971941,
            0xb3307dbeb0b90ef058f10d28ae17abcba68ca5f70f812fe,
            0xd4e64862d4aa31bb72c83b1c30cef62cf7bb5632c3ec08c9,
            0xae76c0ab76ec9cc2e79d0b552b2d47e5c93fd4885441b377,
            0x52aacaa27e5541d06fe62e2dcd405dbdff142f274ff08d6d,
            0x5c205c71a3099e5753dccca8247db4bd9a37657532fe2193,
            0x36317ddc685c964b42679f355e2ed3d5d6ba13836b4028e2,
            0xdfc8e355a9c96c836409b455905551b17abcb116cf248f,
            0xf6ae391a8be806cbe5a30f295e55ad174bcad16c10693b2e,
            0xe799a0b6007dbc694c946b40679b38a1352db8ac60e422cc,
            0x36bf066fb0ae7d1a0893803cfef5b98481c0123e3ab8338,
            0x217d53472bb211947a99eef7a4ab2629e1427e212004bbd9,
            0x26a987f0cb8e967a3d4a94096ee9b9c2687c3dbc147f27ef,
            0xf34902d4f3a71655f14326e9ea8ac4a8da0df2ee160d37f2,
            0xad213589f2025be41b8ecb5bc7ac6984176712d33418e365,
            0x80308d7001223680021963237ad619eac243b59ca2378000]
        else
          carlitzDigits%[
            0x7645fd375142e475dc9aa2d65368c90aa904ee26a80ba375,
            0xd7f0648a0d7b3a4d6524f22da2a97983e8cbf3538916773d,
            0x517306a0fe6aedce37912b4de54adb2ab171241640bd9aba,
            0x973141fa28e5ef15d26d5132d37e5f1b7a5995543b17572a,
            0xe8a2ea14cfe7920b4bd2aab4e83d743c19c0a29a8a975141,
            0x340b79a86d1c9ccc59e9a80980576f256b5b69560eeaed74,
            0x2bf3b521ae2c91623379f567ac3d330b7ddf0d7a755b0fa7,
            0xa3c97bd40b2fc7446c041c677debea68a11d04c02a714f01,
            0xe147adde8eaca39e6b7a2982021fd32d6235d9f2a2582074,
            0x618a0a05a915966dd2495589444dccf44ac1843e26580a4,
            0xceda8c0bbceb3f2230357bb2e721a101ed12650246427313,
            0x573d430dc274ece2c87aa27102137cf7e217a8eb3e29a542,
            0xf621a005b8a6e0561cae7d337e13ed9a5090e7d938e36a2c,
            0x289c3e869c1c855b56f055e2dade4ad551c58be8066f3eaa,
            0x3baa97e4342f401aefd348b72e16486a611e1327e19a875a,
            0xad824ab85d0cfce1aa524f53d463c7abea466a25700c1cc0,
            0xa89ab6d1a9cc0bbd06c7e0cb876f3d8f60c3fbc398677ddf,
            0x45533ee086881c0bcde5dfa490f8304c38c4377143539d69,
            0xd9674ddf8aa4d64268eb0a8904aef959b445a27a5f1e907,
            0x94f0b6b0768d265e23d7ccbe2759daf5492e23478e275821])
      else
        (if k < 768 then
          carlitzDigits%[
            0x8c5e09008bf55118f280fee71b8a581d812abdba373299e5,
            0x42d147344a071f352fd5b4b72f9ec6cc966a9b1159344f79,
            0x206d9c9dcf262f5792dee1d2cd028bb9929763ddf50af1e5,
            0x348e0668d9c00fe733889b76c7f6649b0d593a6d65642ddc,
            0x1d4fae2e47b1e927bd27515f1d534ee06a6fa5c489ffd790,
            0x61dfd203200206f8a52051a2cf81f0030117be35a82da649,
            0x9d88c9b5d704e9c0c23dc65fca40edb0c0884654e3fd30eb,
            0xdc74bcaf85b81a6bfc2bbc38b17c7347d753e85a62c5de7a,
            0xd531c545cb9a284664ca37fcdee279db37d96377d750176c,
            0x682e802c1bb329223dee4acd29951f6cc559fba8064e48f3,
            0xc4ee9861811744dbb68676d355e2c4533db7c617d8694263,
            0xd5dc773b2a192891409f38323692391569c1c5c7e4120535,
            0xb7d1cbe562cc34839450ecce848618b181e745342ef9460c,
            0x115c4d4a738559cb87d1fb048712ecec1db70fd30e1a7be8,
            0xb1229dd4205c73fc88c08090bc1a34729616dd364cddddd4,
            0xf4c0f83f5ed2fb52fd14e1f60328694ca988ec5e24fab187,
            0x52155ecb79f983541716ebc99163e3f6dc250e0e735df5aa,
            0x56832940a77bbfeca4390c1dc04a912811746415511bb9c6,
            0xf2498bc76e9f6096056af60afd0e2391034d1451391e4fa8,
            0xd9a877e1f43706aa62d3c6b6321d887de1261357f0eba5b8]
        else
          carlitzDigits%[
            0x27df5e01588ef7ea57a5b4988ef572ba18658c2c4c1e6cd3,
            0xe8bc27488afea242553a36702a19fce2e21bee73b3d830a1,
            0xded4b9ef86a9bc48804ec4f28c3a09c85484effd5aebae06,
            0x5f48d1c4ce98215ee6fb3d612bd9a94f96f0621bd58a3790,
            0x29d6669dd6c955d6c4ac0449b6a941147cdc88a2d99d7755,
            0xeb2cc7e6f1b1a595b77a7502fe4193f812e19b109267d629,
            0x5d4963c503e565e9da6d824f42677c3fe39a50f0ce8aa404,
            0xf5c1a7c5b4a6f8562f269a22a02051fd0a5e524c9e282780,
            0x27442106d51c16bcd93f414e33879a277021f9ece2660240,
            0x427ff16ef934812d6d3a51651fcbc3d1787f01e5f7baab1a,
            0xd046b1330a9a53cc9a682f002f4431312973ef0932549fc8,
            0xae8a966ee8b2f1fef243031240d06ad1ce55a46f275e0dad,
            0xa472a4a3be692dc989f0d78e9858210ed449ee6931c3785f,
            0xa7a7b95743b5788db57443db9609d887f7fe38cd6a41d3c,
            0x7c8dc5ea9034f9ad9cb09e7081fc6fbe22bc746311d8e7de,
            0xdc42a9387674aa1a0f6505238f0371edf6ca5364128edf34,
            0xaf72b0d925dd7495f89780b34797577fb51ab8f11ef89ce0,
            0x871b527056115d3972b42107be2e6de28e015af30af70e1f,
            0xd7fbc02be74671c27fc20b13873cfd7d3e9591d0321e18b8,
            0x778ada24af882fd43077dffe029ce17f39acc242605384c8]))
    else
      (if k < 1536 then
        (if k < 1280 then
          carlitzDigits%[
            0x1b5b27082f9419d36697d6f5132e4993b236d924960fdfb8,
            0xee6a13e6e3a2a93a43caf481affe4b4d8d7a3a301bf988e2,
            0xaedd31fc9a5905a9d5c5efe4e31ed7832f1218dcfb68ed19,
            0xc177edad684b6c89bd55843a396fa3e183aca9624379cdef,
            0xdd2c32097fdd2d7e35d7d0be1c6034869828a14ab26ea0b2,
            0xcec68c3085054cf336b7768eaed932c7dc9e077bdab141e3,
            0xd2dc74b3ad08388160bf1a32729af4e4f23b5132cd227355,
            0x5a37602839fee2e61611684db54a7b29751eacc5bbda6c42,
            0x4a40fbcc6e8963b26b222513bb3c9f487aff2a974490db6d,
            0xf022f3b4fcbb4832ff15af3ae35d7afc01afd244604284ea,
            0x8c7e09405404eefe252d519d01fe6c2ca748f19a7f720de0,
            0xadbf95ab6da9ba026fc25c40d7023515d72c3a1e8cd668b,
            0x714de6dd385d61a104704c8fb196729303e2413ff2aefe8a,
            0xe0d1ae47439f3baefb1b070e7f071227e020bf1a6f8b9793,
            0x69d9950231c2bc411747f19e5c4324c0b0e750d545054e65,
            0x93ca362ac209c2eb160737ceebd9b8b6447d3469cc95683f,
            0xa164a3ff839050c5b034e6558a5b7147f95af2f18a7083f0,
            0xb9fd0fbcee59cda8583df414401f9180cf15d8d0fb70ed2a,
            0x4990fc735bf70bd373e0119cf2220fee5bb3292b43ea2a60,
            0x12389ee0260ddf5fd1a5d45a155cdeff4d4e2b87a9af9730]
        else
          carlitzDigits%[
            0xc29a9488c085c7f7dafeae0a19d05c355b7b09abff11036e,
            0x77c735af2f31903231d8338421f2049512e322022bee56cd,
            0x12acf11f145f79a53a07b06002df1403f88bb7e9460397e4,
            0xeb8db8875e1f03af9b19cbebc6cc5bc2f3ea234757332ef2,
            0x1b136117d9cb7ad29ad95ca304f445ae7e4f0d85fa32300b,
            0xce748d5768da9744df98a4d98c7777eb0cc7a62e401a7360,
            0xd7da78e435a7c93483d730da27422c1543ddabff38e17cd3,
            0x44133c608999a2288208407f738df6a4e1dd8543ddb6a0b9,
            0x88377fdcb4a8d79b2b70ae998c28eff31b89294f4322f511,
            0xacdd368b76ec9b9d587c9be889b80f36e9ca428f47d44bc7,
            0x5af1a45edba9f1a2f7f4f43b4032ef2253551ae89197df29,
            0x4f496c0b1c79846c19655556ec51be9266fc24bc2648fb80,
            0x4a231800cbf626f78710ca4ed3beb6c1fb17b0d588fa0a2d,
            0xe69fa2693bc3c9cc0fdee3a8764b0f96db42a3e456741dcc,
            0x7d625d95a0ebbd1315a9d0421e2030069bdb26ad8a0fd070,
            0xfb00e7bd35ae2daaaba44cbe39381d3f736f58afed192bee,
            0x46c7685414c704d318195f86f9f1849212e0aa853afe46ed,
            0x328ef15b1c92883ec093454932a974ee1e207ab274d5f266,
            0xaa093bb6927c9b5b62f03a7ee5e61599ef5ca55a5b09571e,
            0xe8cd762bf7b8deb5d2fc18e98e54c0ef7e216d591d09fe7c])
      else
        (if k < 1792 then
          carlitzDigits%[
            0x62b5d4d6e3a181b0893009a23e801246e59c7585474c7caf,
            0x845e2748086cefa8c4b631a80c4e798d4c8fd559530cb70,
            0x29220e02e7161f37fd633ea96877c153330220fd996a290f,
            0xf05b8fd08cb0a701da454fddaea08a00d06e028714b0c1e5,
            0xc53b3f476543fcc396a90643b1129e63c99a622f3c69bcbc,
            0xe9f0c8084e54f3cacc8425c157c45b3e8766f06224abb96,
            0xe6362d601eaf5f97ae91bf0738f21975293ff03b8f1eaf2c,
            0xe07914b4d2b69476dc9bfd58b2b874cec0c1c774a1785911,
            0x4f66f1eacec420da8df3ed69cbc869f39788619bd28b2082,
            0x7fbdae6ae3991374deb68c76ef131a496c8bc8a99a0f72e,
            0x107b314bd40beee6a87c4b33d023cf9c52291b901b66c139,
            0xf36821c687e2ebc6c63225000cf0271155f2cba1f8fa9ae4,
            0x88f80db6e6dbfcac0839d41cb98462b602b043906911c9eb,
            0xc593e4231f5780179c69c118532b6c6d9cb4f704ffb64940,
            0xd47c3ea9669d997f5de3acd6e4c2cdc36b12473f4ee3d9a8,
            0x81b812cddc27feb6b93c69afb61b0358d7a011e70788f4ea,
            0xf8ce3bd7b3c014df38024468ce284fe18426778880080101,
            0xbd11c6657550dbba756caeb6d706bfb3529ae3ca69e5c804,
            0x8cc7e3b59670d344e2e6531db786c829d6a4b478730d215,
            0xe2d19b722d3187a76063c5d637fab3b3996903c9e40b8c78]
        else
          carlitzDigits%[
            0x6313d798c81dd6cb28474b526de0b437057fb571cea561dd,
            0x92a0e8359404b9c0623e0230429316d736709b2559cb7687,
            0x50d305e0f19972293c78bc9e0ebf0cc05b14f0da7b65ed26,
            0xf087182ce1423266a0a2f93ae3c930ee272db02a7b82e74,
            0x1a1cfce8e227a88b3ee786deb1596ef425cdda804a355005,
            0xce2c8de451b4e596a6dc567e9b3959c5549b149345607111,
            0x73391f4f7af1e4ecd8649acd736de1cad84ac451e78bc806,
            0x2fe15b844c40499b555a6edbe26ed56236002af51b5b2d5f,
            0xf47b8729174391cc7fde0f4fcf844b8cd37652c3b43b050a,
            0x4cebbbe66c207f04917729ffed71bea58d3a2b6fac2f9c30,
            0x48e780711af6731af0a4fabb5932dd158f3aa3828b43e778,
            0x7feb1a58f0debd586b0c744cae6a20655b236f02b1a83241,
            0xd80b0c50e3059710e102066b6289d4ad05be4d87581fabe4,
            0x6d0cb5b1f2725bdc93ffda5ac5ae6ba413279e0c2da74a2a,
            0xd2a38a160ffc5c3cd7c23495d414b46f913553716172868a,
            0xdfbaaeca87f949031df7200e46d8e2b5e47a75a12f04a354,
            0x77b32921162d268f5ca09e6d7a25603bdba4a18d2c0f410f,
            0x3d49c6d573a3565d714b26f9dd76ab516fe6993090903afe,
            0xe4b9a681e0127ee5498c64c0789b08a1552d768ffca35a02,
            0xf2f69b5c2d5c7cfc96390763b1ee7f9a07823e1fb118265f])))
  else
    (if k < 3072 then
      (if k < 2560 then
        (if k < 2304 then
          carlitzDigits%[
            0x3d2d6be475dcad495da3a0b5ceaff22d214bff6e329a9096,
            0xd0367313a248db66a770f105a4f95483b2c6ec49b73ec96c,
            0x2dbdbf3d8149b388a44e8cf2b30277bbd293e3de068d16dd,
            0x55fec45d1fab825798e9c2ebd4cc540cec76c2c2943bf9eb,
            0xb525a3ba5cad0e9e721b0327bb16fa6b011fd32452046067,
            0xbdea6a6b999375ddc94a89744dacf484e218795e96fbd186,
            0x9216ed559ec4933c37c52f56185f80ee1a0297c14072fdf4,
            0x45f8cfb76a3d8560ffbd3b1558cba02adee9fb25ec7ac307,
            0x9e4b53d2eeb4603df43d1abf646511c9e7fcdc62a978a985,
            0x15fcd8c8aa59957745dcd0a81f445ace4b31e7780eb7d900,
            0xf000f1be11c06579b2e27e02e041af01b512d63b2830a16a,
            0x13cfe41a8c5ac2ba94c81f7478110d53017003a468047d19,
            0x458bb751976b3fcd8bc1d3ec14a738f1a2f7031ce108d9fb,
            0x7ab29a177f3f438c8b5fe3243753aca91d3d7e4bed2969fe,
            0x950b41a7988b3fd210a8c44037e6538a57937e3d2d7e1e93,
            0xa6305ddc94bd6f855a3bafb82fb430b9fc6245e42f8ea4c7,
            0xf89436c8a9fe3c61697e8ad153576cbfc2b5a82f3f5e49ad,
            0x2c7224a2bd16eb3612ae61337031f1de10d06759b0e27a0f,
            0x1f5a516ccfc8219a8f73e27875eb261e085382ee1463f99b,
            0xb5c9440393e9149646ea24c5f40e3c5a88f9a0e899c677e3]
        else
          carlitzDigits%[
            0x3313779b0c725e18d320bdaab0910e01431339d677ea15fc,
            0xfae2286694a206031db98e775a130f77052c411ced0c7309,
            0x5bb30b20e9f602f7d6ad6935b6ca7c28620c82e807a114b2,
            0x8ea1728b0207bbea1b92cf078f14df75fa84d1c0b23dfed7,
            0xbb51ecb2c28a6650a371eff263ddf3fd16bf7c65224100ed,
            0x251151ff34ba0697e03e7f59aaf5a5c99a88ca3d5015f9d,
            0xe21de45f8e4820415b72d2a1cacd468b31921762de8acc0,
            0xe7e6a38bb80b010df23aa01abf7e6f4348e2d73c3d696123,
            0xf8839e9ebe2cc0a7f509146339ddab7e9292eee4cc75412e,
            0xc4a3b656776d251e252e0f4da2ad111cdbc50691e8bc1517,
            0x76ebfc6b85734c1333377dbd383e1fe048d12d0aae53a306,
            0x57175f63faa81f9b2e89608687f829614901f0478fdeaeac,
            0xe3419ac5cf55afb0a9371601e8d4c014003c468ca5e8502f,
            0x379a00a00051bdd5afedaa498588fa3d301537f37e5a9c91,
            0x7fd54b7b8d24498cfc7d79eb4f9333609114f3322cd99ddc,
            0xc378974eebb9918f044f1361140647acd248199bef712e9d,
            0xcc206ffb1b991eb32cdb40fac703b0167be0d205cb7489f8,
            0xacb95d344651fdb826f1098d3ead6ce562ce8364e1d8d845,
            0xa4e7b6a4dc52736422a7a82e41e332e2233203151ddd4bf,
            0xef8a4b858cf7c22beb5a89a4ad3d363c96591da9e64d08f5])
      else
        (if k < 2816 then
          carlitzDigits%[
            0x83a216f906964bd7751ff1e972168b994c2327122a62a579,
            0x9be8f87bb498c844813629c8156bcc26839b9ef3526503db,
            0xb956feeb02ec54c36a6510a5882c01e6293814845459b344,
            0xda4ddb7c4de9268aa153bb8b060df1b2270baf6e4f636ae2,
            0x9334f098fad96c76b7aec84c2d415ec44f51efb8293f1611,
            0xdf28afedb5d72d5223755d237e0293a8124198d4fdef05d2,
            0x3abf9b18725f53afb6e125f60d135d57a15a03f06835677b,
            0x724de0dd34bf586573fca3966725dff66a509254f158f96a,
            0xf2918abea06cfe85c14d7332f77e0ea6d922f020f1fece31,
            0xda9f654fd178fa359b3093709a1b6070356f5bc55a747087,
            0x462f9de18e075affe8ceca685b14d9fd54eb14abcd116010,
            0x713b1d6f7eb16833c1db338221fee6acd694aeed3238e560,
            0x77c543cc7f5c8fa2da15f044fb3ce7c6d3b1e19d7a8beef8,
            0x6ab4bac8648176f639aa8d1b8b2ce18487665425b9f576b6,
            0xab96e91cc9d40bec780cb908cfb84b366ab1c4785c82fd6a,
            0x85641b77aadb134cf048fb671c8a56d3fab649fb97b1d6f7,
            0x3cf5b6b8291f81521319089657d32957495f83fb685a5fa5,
            0x20f9859c418592b502b6439c8b280d9c497cfdf5acfae57,
            0xe2ebaaa1ba52c8c7fdc900ee70c73627a820802211f81184,
            0x65fac9648919b6f702de20adff4a5ad24f6dafc0b84634e3]
        else
          carlitzDigits%[
            0xd910a9d9837769128b34abda0bf2e2f434f38521ce2c5f4,
            0x1af3e8da95da05831ab89965743eb30c7ddc85fd644b1f87,
            0x83eb7b9003e236df9690e94e4d9d8a8547b6c99b18a72a83,
            0xa0c32eef42cf3b6a9293d81721359d767e835fefae625998,
            0xf5c6b79c74e2fd019501d1121ee4598e44c2789f055e4ed3,
            0x1bf52654fba5b1b5893a099e78789f7953e31a089057dfcb,
            0x6e8d280f14718cec0867662a8aaf1baf2cb039241d315173,
            0x1cefad99ab6647d74b63d2a8ee80ccbd9e5f7a461e3d278c,
            0x61dcacf740ff3e49c0d57f416f9906c7c9e00bc506340654,
            0x4a5b93663d1ef6f9827803e1bbce73da10fcf0e214206c2f,
            0x39b562d603a041b06b11cde63a881a4e658d77b63b2a820a,
            0x350fae6918bdb7507f1dafaf19a477f9f4048e4d730df50a,
            0x554746c87480d81a5ce47da7f60cfda4b6cd2b617073fb06,
            0xa1492d78ade0e71a427276135d3d7f4b3af9d354b7152fa6,
            0x19b018912addd37fc96bb3c6da24900fd35ad7ae646a0cbb,
            0x7f89eeaf9d337c9548bb8a9a28703f006b116bf60baaee65,
            0x8dd0c944d6e6ac2449f676b0ab9a0b250da3870361da0aa5,
            0xaad1f9e501b2327fbc90bd4e7c87e8b281e14538ccc0827b,
            0x9db3549cc0283ca23502900771150cfe5d93f630fddf50d2,
            0xe756a15c5940f2c58a8fba0ec94396c1d0e690d6f69ba958]))
    else
      (if k < 3584 then
        (if k < 3328 then
          carlitzDigits%[
            0x82d214181f8479fe952c31af471ae11d332bda57e8e92e0c,
            0x6d031016e44233e57674e12d84ac45c99066cc89f6c5fa9a,
            0x484774c817fedee674242c270e0d0da7b6cb2b6d924a3f71,
            0x2da634ae1e4d8273f0a11d10ab3a9f597add2ab744d0049c,
            0x4fc4241953c15246cb248958af7d32bc95aa9a4ede2c7837,
            0x8eb0069c577cc10c0b09a85594eddd58ebaa0ba0532fa9b,
            0x442d6ff41b87e734dfd6b4b12f9224f5521d17fe40e2fcd4,
            0x45042e4ea425d95072cca1f634e1787cb9ad35a9c98288f9,
            0xb5b70427e35e7abe913bdd868a16dedd79d54d0f8ba27598,
            0xadca262557ae98195ff2b4f4d61f40787e916c392f4f1af1,
            0x2acf4423e20382f08af00e1c5f7cd13bf76651e07f8603de,
            0x76a707e9cbbca1a652f3fe13bad1e8f2ca0a6e50b346139d,
            0x9a681896c839e1682e08987e0a43053af219a2c6e5bcd094,
            0xbfed1038c560371ab273998b220da00f8470ca1a858af3f9,
            0xa1097fc3e4460448674cf1885f674a8863fe16e7f9dc37d7,
            0xad0c4ba456cceb6192523f42a54125702df1e5293e1488b6,
            0x60773356a2c2aafe4443e31380d088f00a11a0672f568dbc,
            0xa641d8c540cc1083c5ed4fb5e1f2d25818fc7709a1a25893,
            0x79629da84a412bed939dd7ab7e4d3c0f3c717df7ea5398f3,
            0x77112cf3423da8bf3e18bf20c1e7f7891b7287fee4930d49]
        else
          carlitzDigits%[
            0x5785beb4be553a5d82ca1e5ed579c57af3e45bc073c614a0,
            0xb85aa2d181ccfaa6e4f31e127ad10ad30e4e6a58bb4e938c,
            0x985b64f0369cdc226215004573e9f66c3eac3ba675ddf058,
            0xccf5f605fb1a4b7ffab90a1de5200188c77e5461b97d7636,
            0xaa9596da364f555ac5e4d0d81f7cd2bf5a30e57a0c97dd40,
            0x7cdfe801b88f37eab58470dc8afd7ab298748e1f30789276,
            0xd5f66b5512c5dbe8a66cfac5b3796c83c2d79d6b55e50edb,
            0xa2b1f125153f7b6521c987fc1241353fd14be461b3f27c0f,
            0xe5a736cefc861457ecc04afd8445c047c67b3c8762fd9d3,
            0xf55d414b99577a6a9b6eb1ccdd9f4f78661c3d23819ec752,
            0x9a3a25c9e867963c5309bdc4c34de94b91869fe0bb8783da,
            0x36af87e1cbac965a3d0a4bf8d10f6e6fc70627c8204e018d,
            0xbf694a9467a25e5f4f2dda346e1fcd814b7ed000f390fcea,
            0xf5918470dbf00ac461ce3c20895aff2aba3a6e47cd327210,
            0xa2d28ad40e4de2dfaa5e83acb87964b43e512db99881f56c,
            0x439f9681d807f6fd470b95da8d7175343779d38b0350fb88,
            0xc60a4fd3dbc8d27cb5470fda594b81e6183cf13d8dc19492,
            0x95dc57fe5a5e85a6ebac1337a9f0425effc1b97d0c8b02f0,
            0x15a444ca2685f115e66d3eaeec460057c4c0bbe666713e9e,
            0x3bc50bdb0c700ca476fdfaea487ffcb906ffdce476042867])
      else
        (if k < 3840 then
          carlitzDigits%[
            0x55dbba0864648e3f312f79834fc2f05301b7bdf1c7a575b2,
            0xfa7e3168a6bedf86aeb161e68534ccd8824815544542f394,
            0x5bf8fbb705a1ba58a0f1858c7679fd4cb75d28420db50090,
            0xe46efdbeeac07f7cb805801a1bed5a9eda6abbc4c8db1d,
            0xf0ce140d33ff523acbe488d8ac45bccd8849a188ab80936e,
            0x5287b4b3058a4de8c42093bb21b22c9f402f3db5272cbdbb,
            0xa6dfc3abc1ab15c730708a257bcb5687100cf45f174edf8,
            0x64662c8aa3f996e8c7b5cb04e7e2de79861f4ac065b1d0ab,
            0x71928c17633f78b5652c3222b55e90e0e5aeb87a614b1062,
            0x6639b12279bc81bd6c7ca7e8f25e10fade1b6d2d0187c760,
            0xade64a70827d420402391fb290a14e72a5f4f6c1a1c5b844,
            0xc19258aa753b7693fc9863ec81279dde2060350405ff36ef,
            0xd397e3693572bbfe86a64923b6d67c135be2f1390123198e,
            0xc759e14d338bd9938761fdf70af5e8cb95f805a31af84694,
            0xcbd864a1d2a69f89507a39e5cfcb33d097e77ed528fe1593,
            0xc90883acd6c5eb75fd3ae19bf8739f166b3d6a4ae8d32f6c,
            0x6fc30bd8d3de237b5748c8edd724b0387b8d295e3d2e4b4d,
            0x2aad911dd8bac06e73e2a3aa9e822cbb41eac523b2167fed,
            0x2d1e3519f3225b18fa7705439b9ce4f58d847ef9ec4e8421,
            0x4ebca8884adc1d7c5584141996b3c92165107b3b2129863c]
        else
          carlitzDigits%[
            0x3e1f6d828f1158d308f70a1228e03e469d9c8663d8814801,
            0xe1183f79ba9cd184b2b5fe57ba5293743d1138e61e998622,
            0xb3196a74263e5d67725420c7fbeae669e11f84cf3bcf6c4e,
            0xcd8763dfb6a4b4772c81b1ce72203a8c33ed8bea0c2df79,
            0xf80691bc38913fe61057fdbe4758caf7692c234383d843df,
            0x658ddaa55d3efc82d454b37b14324753ebb66925760c1022,
            0x915ec15d46d5dd0eaba2897954043e796723e983bc9e9e2c,
            0x807804b6f2b49472d164e6a6dfc2ae3961668437b31e7dd3,
            0x4be2f8aa9a448b3c623e35209b5af0e4a5a68fc20e3aa509,
            0xce448798b2b9693429cdc28079bdb714101f31830b7a500,
            0x300171bd294e146451d9b8774caaf65bd9a60cfbd5b1596e,
            0x83c6da6270ab88740155105666562d1d41e3cd03f55215b5,
            0x9437a429b9faa2ee9619685d82b614d0c0f5c71b3d47614e,
            0x3d868c47c9946b339208a88040bfe6d38b54ecb8c2b620a,
            0x82e4e598d0c5024e6b5db1aade83a941a40479133f67baa0,
            0x282341f8d5eded25d03abb96e769a13ed56c1684514e504f,
            0x3185980774617533fbd9ab0f10ecf608f7eaeb91b8897c03,
            0x47efdb994b63c7dc78f53585c9148397ef2b98a4fbb8eca7,
            0xb18b0cd05ab1083374201d9cea223c66bca2f718ff8d70ae,
            0xa7ad382b6ba1d087ce259d5a86bb513059e2c2de795db6d4]))))

private def forward4v1 (k : ℕ) : ℕ :=
  (if k < 6144 then
    (if k < 5120 then
      (if k < 4608 then
        (if k < 4352 then
          carlitzDigits%[
            0x859010e28a817a7299f48d27be098f95ee301ef9f99c818,
            0x412b63a3832816813cbe9e597a4afc04e3fbed33b521f352,
            0x5b2072061442999ee6d589c4f226f5f12d6e1c2fafee4402,
            0x77c08037397fce97d169560cbd02ae6618a34ed78c105be4,
            0xf135e31addf94bb6f89b8026bcfa35b296f4fcf208d9d5dc,
            0xfc40e93d6dae9dac5829abba1eb05235037bba929163d117,
            0x333592b8611fbe6a6d6a8e815bf07531f184894d7dc38e96,
            0xa106e64b3b92a63ead681ebf686bc1680aec532c9fe82433,
            0xb9a31c16bd3cc57846b67d2d2b41bdbebf12d6e4bc7579a6,
            0xb5b2b754756f051a65a2d0541d045e4e48c2609f36d6a9c2,
            0xc5c69a33a16b04202ff1443277a080f91ae389ef1f98cb67,
            0x87d4f8fd3595fee8ec6e5ac0f37a7d25e1abf8139fd848a1,
            0x2d322622b20755155d43fee893443736c9c9d56b2e0747df,
            0x9afb5a6d83cabb65828dfc4969892678889ef186f2b0e58d,
            0x8de4c4389388a9553d4173935aefe999281dc12050356405,
            0x31157394ef2d98a8198128d03d641506e91c6d5ac6f3769f,
            0x1c25dc74fc860efb0c485b94f1d904a312bd51becc6aa7c4,
            0xf3e2f3831f128f3ec31bc25822b954ce3c203ebab924699c,
            0x3efc1286e41c76bdc93d614c338397d86bdf94963891a3e7,
            0x13ce308ddf685a9647a05e5b42d2c1ca03651776ead9934]
        else
          carlitzDigits%[
            0xbc3469d654b0ef92c6d4965913f648ea7cc5473752285a80,
            0xe41a3ed139cd4d4b8b2a7518acc959e3a835c6afe21add24,
            0x6dbd9f14e104d3b7f5a3adbd374b755f057a656cf3c85a7,
            0xc90bfd5a95a49604d84f475f9fa4da04f066fb1ce7860c40,
            0x5e7bad26418270c08ef942e33ad671ea191ec3265fea7bbb,
            0xd0b0b0dce7c589780c8102cc535cc9f590fa9e9831769dca,
            0x8a8eca2c5037f9f0e25d3bae31aef7ecf408c8d5fefc60e9,
            0x7db25f224a8f8404c004c466042519f6b2d92345127b3f2c,
            0xd69dc23aff64431ff2791e90ac3a9cd1fdcc3aa764f0269c,
            0xbcce9e8c83bc6b3e214ff38429b9971ce984c2b5c6dfcb4,
            0x392763f1318e25e15593b0cb02526b5393b69ac3e9c1248c,
            0x78031c507ccfc270955c14346e924a958efa2c303737d37e,
            0x1a4360c0339cd6225e53f8c84c5f8903b37b200511bb3892,
            0xb7610147ed9e677acab361e1d2d8794cb6f655fbba48bb95,
            0x31d9e682d6f955b6c46227d5f1d18fe5e1b7b2748f065a63,
            0x5b13a798f095a7da294549504de4f4bbda660ad881f7f2da,
            0xf4ae365f28d10aed046626280aa00a110fffd4bbc6d224b5,
            0xf436b42b99f8a2ea9be673a3efccce27615284582f21458c,
            0x75c61842819ed55d6ed52c15499677a0a9ba092509ae781,
            0x89fb7707f5d705ea642a0545b7e9439473cd36819670e88e])
      else
        (if k < 4864 then
          carlitzDigits%[
            0x923435d7d0dbe742ce348799aff730e9fcc246204006773c,
            0x9f62ce15d8440a2705f22d681c234dd78075fb2f99e18ad2,
            0xabfe63ba3d0f4b054e745887b7347fd570dea741df92a4e5,
            0xca8ffad4bab8c9a39701d004b112b29fa1508b2207fb35ea,
            0x2d29d022bba56f8eb0e0e6d071de9ffbc5e9fac83408ac7e,
            0xf57afb4a4c80dff85ae1ae3a19b05cfb78e74ed331e09e05,
            0x4d1163340207200d51a632a023bd9aaa2eb191a74cad9e4a,
            0x8364e28f30acd0426f9d9b546ddbca085cecff2e302d7b81,
            0x6fc6b0dfdeae025888f7e6b59c70ef021a6b6cabc8e945fe,
            0xcd07d01ebbc75acada5ba1a6ff1d4a7c6dc06a9b076f4ab1,
            0x970a3fab8d1b5cc059f1a83a08b07efb58e70e0cc05f78d2,
            0xe0be192e7633112b33ea12e863299fe2240fff5b91290b43,
            0xaaf591adde494d8977c52be594f238597c96bfd94b638d17,
            0xc16beda34a5728c9fdd504b2387f80d645c3433197dd0c36,
            0x5e9ba8a64ab1e627a3ded6ac10a70508fbfb46ed743a2c1b,
            0xf7aafeea9d717c1ad104b9f6f2298b094d0327eecb9b6b61,
            0xc7d8750a2e7ba46e59604e8cdbe7e9dec865b50f05900e31,
            0xa3d59bedc5d5bab0a5718e8c1941233cf525acb2aab44eb3,
            0xd723c15229b5efd1bbe58e2b8d4cd04ae4fa75a1fafe9921,
            0x74bdc88a8ac7d34bc9948a38aa9a0972ede58ad0cacc51f7]
        else
          carlitzDigits%[
            0x164b3d2a95196cc9bbc26c71c2a7ea125d3504e8a597b0b5,
            0x70713347a2e0aade44033ce23f365f5da56bba131b67abde,
            0xea619085d4c958897b83b3686567db71898f55e7443f938b,
            0x21d22c5163b37acde9dd20d030bbaaa1912c016313790986,
            0x55f32b574d527ce09637257ff5ae3f1a870a3f0f922fe030,
            0x88e6007222780207139f3ccef5d9844fe38e794276c21f7c,
            0xefe224200c2ff796fe917b6eb02d002b1bb0a1a52cfe5aed,
            0x9b71f28cd940a33fcdabddaf498f88c67bc898084501351,
            0x14664762f1d45ee32180b3f6f6f6396036afae8c4ca541de,
            0xc54c2e2947b261a0ac37417f3d714ea462a2545f736b22b9,
            0x51a9b2eec6a9cba397f634208e057332cd7426c151c457dc,
            0xbea287eecbb26fddce07bfb3399efa8ceefbe233abd874a1,
            0x56d439ee85d67ab71b10724f6453d918901d66cddbcaac56,
            0x4a68fb3d756b574cb2df9b24e75212d9e1dc0379174dd337,
            0xe092e774d514b8ed1ef6befcc35b12f0d6995c295183e768,
            0x547db9464fd8d94490583b731ca25622e1547d054e4c68c0,
            0x609b3b29b23ca8bc40c400cc47633d9760f0732489b94e63,
            0x2209f055132ed74661ea07bb10b130dfdf4bf865efbac4b9,
            0xffb790affc4e4458ccf765ce1a87f454acc6b33e77c0348c,
            0x2fe9d7a2b49b067263aa0845ac0e4c5a641e1927dddc7fd7]))
    else
      (if k < 5632 then
        (if k < 5376 then
          carlitzDigits%[
            0x43fb964907764818ef60c53bc9b3fced78cb4f6fd2995f0c,
            0xaf02a1a8073faf524f188cfd5f0321b7589f3ffa1059dfa2,
            0x3188a77e9a42253a0ef85b08fde0e019ce77f354efb8617,
            0xdf6bd15aeda465e2478273f176f90709ca7ce462d978910d,
            0x64edd9caa85bb57305500fb1a0ed159cd8368176d0dd65d5,
            0x432d97e635d82d4aae24478dafdf3018e72072de99fbc90b,
            0xc30c4384436723c9562f25320c935917a9da0bf078029b14,
            0x8bf80bb6ea39c5687fb53b056f37cfd36b0290fb6ae7ce0b,
            0xd7d3c0dafca4453ca63fb524db5270eca5b6b83e61c310e2,
            0x673acee48627df0bd194ce38229a8973ee9a4c2f5192e74a,
            0x545db906902966a247f5940906d66213c7363125060cfcc5,
            0x289185474ee12c2949ed91bf658dd80aabe82b9438406791,
            0x73298a15e45599b0f744aae66c25c9f54e3eda87e81ecbd6,
            0x2be83880661170110464f9b6a27682e841bf36497d2f8ec3,
            0x5b7fec8ec2e85314c9caa884ed1e267abe96ec361126e622,
            0x6021d1fe32d023517d13e1f58baf785cb9a8cc7c24beb94a,
            0xa38ea45f8cd0b32277fb0d625c38d120b9a74f8af06c39c9,
            0xce77d0a956ee9cc6ea6210ab46579d12689897cb462797b5,
            0x562ec3e22ad5ea36802bf6649dd2c4aacd3ac17e934108e6,
            0x573fceee861b99f35cab78474d175e684dfe2ae79be973bd]
        else
          carlitzDigits%[
            0xdc90a2ea159044351f7b81ab7f100011b138aef1998c785,
            0xbe108f71da8c285b410b337220117ed3e64bea53bb21ab52,
            0xe8191c74c63bdd6c41c2c7eadc7ea943906b662dde4aa765,
            0xdc8fd61ae1247d3dc63d79c162993909b67c2463597ba983,
            0x15f03af16e2e19985c0a63057a2de81d2032117feea59924,
            0x9e3027b3afa330d8e6a071e6178ad4e8f8ca3628a83e79a,
            0x5e2f5e5cf8d6b5d87a0e4730c8948558116f729a8ad198b2,
            0x8ec7b9c98395f6302d711e8d5fb7aed160f68714ced88645,
            0xea4fbb2f894eac595cf446b3dc7c62f50185362d7de751b2,
            0xe59a44e5920917d64013e73671faf7b31a12853eff5d3ad5,
            0x1d0f2ba1b1f72519dd42a1564568e5c4f2985ab8f9370ab0,
            0x47bef1c1a57950c3ba46e449a7093503d40854565fcf2e8,
            0x5a8071461bb10679ed3c1e1719d3221bc70bc8e39436339e,
            0xeff9b04fdf8e02a4690e28adc04062738088008110bf22ba,
            0x38bf5e6f03971368daeac4ce59e2f7aaaf984e8c87bd498,
            0x6671d715106e4f6a71c55cd05de64d53cbbc757dae94d72,
            0x6bff38d6b5c2cbe48677e12b84a0a7f054114066ef134937,
            0x2d2ec61b7cfd28e194366c03f7eefe629df17d19aec2466d,
            0xac9f36e124d3f72a52125be0e6da251f0e515dd5aa165cd8,
            0xff41ac1243de237829f16cf364313c24815453b3789cb556])
      else
        (if k < 5888 then
          carlitzDigits%[
            0x31a772f302f2431ff0aefa871fca502a3945cc0f5c58441c,
            0x1923d0236429ff4eef20717ca401dc52a35bab7339a9a842,
            0xedc6afcbaf75cff05702ea6ae47ed943a8e3173cdf48a567,
            0xfc8b96963e3dc294896feac60497e7630aa9974e3f238d9b,
            0x5dc3263757a15606c3133137dec859d64853c1bc493b5619,
            0xe890c09c00bc478fda2eafb4692cbd4869816d1136649ac8,
            0xa48aaa28103fce488d2c8ec55b730eb7069fdffbd01c1b29,
            0x887794a9d5951a31f134a60699c2223b19ea7525419b98e9,
            0xa967a138336b925860dffbaee6e1e19f85cc440993d5526,
            0xecbd592ba9b83eb412b9dc62053bde314210553b4cd2ddca,
            0xd470b32aa9913c369f7c80bc6d3e2dadca405e3578053f3,
            0x76fd0af6d1828918038f30aa27aecbac8c99b1f70c105b31,
            0xb0bfa51007fd1e449ca57fbad744b57b05326553cbb629f,
            0xa87b3f6f53cf1bb4732e1ec28c9eea93114903b316d9d877,
            0xf611a0b25a9e977941c5109b9c93c561726eb5c68411cc4c,
            0xc8508b45e54fa5d60ebda1ad171cd7273f559f30fa0ea05,
            0x8510eecc19f7830c17a5d2a7e3b19ab22e8219405d73adf6,
            0xe43e2c3aa50a1b0fc392434bed92ca9bbb63303a9cc42251,
            0x9de754adda4a0b64628e33d316bdf4c32de985b21ad89875,
            0x761eb10c79d17ae69a26655d744adcd340f050fb54946d47]
        else
          carlitzDigits%[
            0x9bf8264f1caa7fa25a15afd5d4efc6e33ed7c3f0e3a73a2c,
            0xc54263db03d99c4e2920a9f515103f71651d8f7f712df74a,
            0x505c9cffc2d794b4c575ce842ef94c4d404ec66f53efbc24,
            0xc00defb252751a14706e11311379e17a869ae846c1333212,
            0x22dd9b6a2d020f4071bdf66a50a07d060ccfc88448045467,
            0x42d3941b270a08e37617f7daebf1b8475f9f00971568d608,
            0xfd0a2e6e18b3792be3e9ee0f9aeb6587d0f5022e6b939236,
            0x99fb67b0396f43c569fc9796981c2186d4c9ef6a4e0587c4,
            0x54ccc67d1deb874c42de74bc9862cd9d5f551a3725d20f68,
            0x582b80261b8f6fdab0d1fcb24618c877663d9d60cc35dc04,
            0x86f81c4d84274eb04ab18eab91934c52a7b4f3da7bf20e13,
            0x8d3cc13bc618ae664d71956f6c29be4267425440c735c97a,
            0x2e99d1755250f5ba1897f5408dc40a354656ca5482d81e51,
            0x1b66599b762753176a68226215dfc4a5cd2438f9604cfcad,
            0xbfae5a0dafe65c08d73d0d6ba4aa2d12af8a0e0fcfd4dbc6,
            0x1c0729b34e7ada0493983ccd7d5e955ff3ae5960768617b1,
            0x1e79deb4f906c7e09e7c9dc57d7632fd7e32e021afcf968e,
            0x9143e6c13c012919b281a16c7285f4b61e507a5e936c3d22,
            0xb0010f47b59ed443a4c1b398962ade5bf8d87ba3e6fa0690,
            0x4bdb9726359efef9924fff8e427b98b1ce7a6def1869f4bc])))
  else
    (if k < 7168 then
      (if k < 6656 then
        (if k < 6400 then
          carlitzDigits%[
            0x37197f8e4820d6b0db10add47c6c977ff1ee5c7bacb1a1e6,
            0x52d747254a251f152f956b4690781161391081656d05691b,
            0x6c4dd4dd5b23675d2cb01d0f4997829003e4413310973afd,
            0x6c3eb791f0325ec749c86c0d8900f235a00446f99c4ebca9,
            0x3fada98a48de3d781508cb00291a8673f6171d35ff433ae9,
            0xe4a8d8ec9a4d726e9e0c27d19ae75a63a1d6ff25c20d7cc1,
            0x6899054f4ef11bd5261424540e535e97a6e4620cab487581,
            0x5628d8174bce26879661e8ac0879014ef759a841fe32e7a8,
            0x6194acc878814dcfd7d95c1d0921ddcd7ff5921435970f2a,
            0x58a4199928e3b58304d8daa00a000846e339d768707b2499,
            0x8eb20cdbbc1b3ecda84a4b6da39f2818a320fade19faca74,
            0x5f3d8daf5dacba086ffe1ab85a3d836ab8a1ed052fb20e7,
            0xfdea5f924c7c09e3c4234c290e550d148fa559bfeb0ecdd6,
            0x3ae81a80461130cef5db1f610fd9f8f2358b076f1f63ae8b,
            0x1bebe9c6c8563de8144e3d8dc48f5558507371fd097e5693,
            0x990823af12aa63a6065d1763250225202d51e6ed519c5b4d,
            0x781cb8bd3789cb828cf44aacfa4a99848d1f36789e94ec3,
            0x21cd9fddc0d5b0b09937760126f75c5378f2b711ced28679,
            0xacb736103f31c3d48befe5d7bab4a88e9572743bf9cb5482,
            0xeff1b8d26a71d3a7c8127d35443754285662ddde495dd6d4]
        else
          carlitzDigits%[
            0x27bb5ec987ff490fffcee479ca37fb6357d710c89dd7c857,
            0x81b4c9335609df6caf65b5572c515cb3a2b820b42e407b91,
            0x4810646635531bbdcb0d5275aa14459737a229b5189b2ae1,
            0x9587445405b9b5a94714703eb166ae11984c3d9f6a839803,
            0x76feb48c72e2ec01b701f1125e3ba831a215d5307f443ae7,
            0x2ad34418dbedf1218c720320168442fdc6ea3399e375312e,
            0xf3463057a4c075c5fa364650ca5860e1da269789404dc58a,
            0x367ed8bb4961e3d824b78d00c11a9389d797e9da6685d6fa,
            0xdd31d57237f5d1f38fa1e97a43ef7592af4a6b65c775163e,
            0x6a811b932cd20c60778a1605922c781e034fd78478043467,
            0x8cf0085c5fc4f97e1d2d218c70dc8ef760ff7e96316a9996,
            0xc2367cddbdd43ae36478261c0acf962e37a098055ffc96e8,
            0x925f00f8fe196d290c78dc9ec09c908723da0147105f3b70,
            0x94254732f1745d274e08600d9100c1bd471598ca2029e667,
            0x8a380f41057232a00a888200bafd09bce2bbf46c2fb11b0d,
            0x96ac3ce5a6a70bbbf886eaca5bd0d88ab804cef849b665a0,
            0x7a5b136f62b16611dd9f73c2a17e6eadc6b7992b5dd2b6b4,
            0xd3049a4fc8c62097b6dea9d2f23af5ca14806ffea96c493e,
            0x3e3813f108f3acee4d9a64fc38e399d877df9ab424d5e3a7,
            0x81bc6b09cdd5b26f0b90563110ecf59f17acfe420266c0a2])
      else
        (if k < 6912 then
          carlitzDigits%[
            0xdf9aae8a5808f6e5ca5a8f745cacd684c218398167443751,
            0x3fb9974feaf0a21a55890f1e58cb85a610bcf93d9df668fd,
            0x6c69bc9584d818abe7e58ba4a1e2527bfe93bbd297343591,
            0x30e60eae7a4d4aac811ff8b8c06a7e1db854f3f8f64ce04d,
            0x8660a0705b2f299a3c59a7a2f0fe15badd0acb0e7de2bfaa,
            0x90a030ff01aa45a33a176fce1ad85af3a0f6ffd923f4b2d9,
            0x34a9883ed41277fffe424310c0df7b6fed1a49f0fcbd786b,
            0x4cabbd118cf7c8f459757685991423942b44107700df1a5f,
            0x6cfab6e61cdd8494cd6f69bd8260fc35bc0448db800afce9,
            0xbf2d218b58fd0abe7ae298d48ddb5ff0418db2009388637f,
            0xedaecae05d7cfc0d4deb8017ce6bf35acda4253db63d9526,
            0xdb567d13be48d544bb34b1452479dc82a2e5db8fd8d49ab8,
            0x897c66be36d31cbdc885d564ba0465b715a26dbdd56ab11b,
            0x1726d6473d9584fecd92b0c67032c501ccf0c53091b6cfa,
            0x9f0f21af58acb71d0187ec1e644244c27c02e91e0ce05daf,
            0xf970e927b68b021e212dfc72d4a3528e9406cdeadfba697,
            0xfc341cc8fdfe0d7b0b494c86dff4b8d86a4d955f452dcb4a,
            0x2bba8333f506bb1683264223d9eea263199a75c9a62257ad,
            0x109e4ee2a4d4f63d403c765c9da2d5dbefd81ab924ce04a8,
            0x4fabb8266b9e1ef8520a3b05c914866ff24b558d49b2d70a]
        else
          carlitzDigits%[
            0xdb1ea783179a69cdfa6aef1be173ad21b752d320f207173d,
            0x5f617d8b3f791a4f2521e9f7951f2ecf465262e0aace828c,
            0xb885854df049718915f06f8f2fb54ed7bf43387162f3de24,
            0xa68d22c13a93c90866563cb1287980c745e14311979dd3c7,
            0xe17d7f0be5cbfc5397eff0ce5c874d486ffe0ee7ca54d0c6,
            0x733ff7c30c025ef4349972eeaa993af064f176ceb1db9c1a,
            0x892ee3a48326d8faa04adff9f905ee7ac70a6150adbf946e,
            0x979c537e59ad0241d3cd63f59c3629d34f6ad824919838c0,
            0x82456b328974aec1d1c554a3785d1cb07d0f87b41ed77b2a,
            0xb0ae7badecabf7138121cf5220c66dca2393b63ca0860563,
            0x5311bdf74baaf895a23af8ba7532167cfde22bee13b3161,
            0x33d99ac771e1bc2869ed6d5e9c43c0569b655a0edb2c4d49,
            0x254ecedb687061fb096f56b1992823efcd5bdc40d1f0b819,
            0x3f7611110b33aacd19dccf484f8b75e52fa5182d21e6d5d9,
            0xed4a4c0583c9abd73810673170ede59d37aefe460f99db5c,
            0x5a63a579e98795f3c976891678e89e3fa56ef79d437c79af,
            0x245de32780bf14cf324eecd9b6783fe1c0286c16272ddf4,
            0x5273e088cea28cf85a74f2169edc266fea1bbb1e932c9b9,
            0xf0b78e567bbd49ac871ff45af9ae0991574d254b5b2989ff,
            0x550ba3865ccf3bda18a0445135d52feca9364377616386a8]))
    else
      (if k < 7680 then
        (if k < 7424 then
          carlitzDigits%[
            0xc858810d102666bacaa48ea7d70bc1a33257db2f6218301c,
            0xd1225ddb7fd95c4fa923917b640ddc4aa368239428779bfe,
            0x8a9c617e3ad304bdfb0d32756437d9d04f6cd82873a1fcb7,
            0xeaa72e43ad9cba863163fa08e5afca23d2b7e57ed125010,
            0xe6da472595b7762a836ef5cc559fcf796563fbdc1ac071ef,
            0x7253f5192cfe1f0cd228bf94d66dc3b22a75e9f2efa3259f,
            0xfa243c77bc80f738ffcdaf5f184bef86c4dbcaf3fa14bb38,
            0xca9b1970cde78ad4c7334a09d14eb321f517acd1d4b2b29b,
            0x177241aa2845ecd1bde582c9b488a7c60be3a312579bf093,
            0xa7d6cb7c8d27c10bed6d69cb6fb1332499d902a9d64d68f5,
            0xf30ef7a30d125cd4369976e35582c49d1e2b816f1698df08,
            0xef0a21a0072f98ae20e1391634dda72a559376628351cdb2,
            0x2619d875463f9d64c1cac7faeb82c6ba25800df358d7aa69,
            0x95174512f334583c943fd65addae582cf436403f91c010e4,
            0x67362cdd425053e4c8427d9547f33ba08599ba28b180a76e,
            0xadbe4ac3bb1330d67b7ded1587ef605cfda8447ca4bfba35,
            0x65713f013a6d5b4ba72bc9fbd5085001bbf75aaada95823a,
            0xb865848df0ab504d51f4678727355fd58c3f5e8fc7ce9468,
            0xbb1519b890609fc4d3cf5c2149594cb45d077e2fede1b68f,
            0x2beee9ccc86a7b1099718bf2ab028243f3171735c305c264]
        else
          carlitzDigits%[
            0xf190f8e70a8a7a1da12afd65c68d7f32ef7e3d2e3e332e1,
            0x34d9994ff6f0ac3849cd4f5ed84b0da7009fcefbf21c3b29,
            0xc8a865163342b79e8b2ed232a8e4407739a235b144d39257,
            0x646aa797163f90b4f52f115f73a5064148ed3d696b6c755c,
            0xac4a22655f2e90194fc5489b2faaab13a017f13423068262,
            0x22dd5406e351805f114f397d7a3e9b5fabaeea5918f4c5c8,
            0x5a8b79a3b728e9b8c2ce20c0077443599d554b6ef9e24ed5,
            0x22e9f19513ccf68225ee0fb3183121ddec379e9b4a878ef5,
            0xe22fabd656bd1294796e055e7ba73827b4208e000dbc51c4,
            0xe57a4165993a81316d3473795b8b8351f8f700f5d48d6d75,
            0x3a156597cb43d07b00c71a6ce41da7382f61e3ce03dafc1b,
            0x492d503a641bc89280991b6670398d62012df89f9e909c30,
            0x84e7b58994eb38cd884954fd04b718d180f747142cf94201,
            0xee47b327095fae6a2092b816e1362ee899be4f878eb19d07,
            0x7cfad484b2c564cea62ed94c0d9fbf79898442135eda79db,
            0x8374175634382e85345b735f147a476cd3c81aa36100337e,
            0xf7e61a57f0c044df9801800746fbb48672deaaf93a3e476d,
            0x31b67f2a0171b3f8b53fae1068c5c034deddfb4a7045fb58,
            0xd2f5cafc5ce9065440ee7d5eaba6865748c1f332f7d8eb0d,
            0x90e3e7b6d4a5060e636a09c5af36c22b79fd22e1a870948e])
      else
        (if k < 7936 then
          carlitzDigits%[
            0xed3ccbc76f52985c7369fd3af6b182473b9fc84864d633a0,
            0x965acf2ada3aa06451750ade534fe1eed81b79f29ceebccc,
            0xc67840b671cf1285ca32500b00571110101466d9b4a2728f,
            0x175a415b33a7d82f64183cfee8e62a5790c08afc0446f8c9,
            0xb766dfbca48831d40c8e780d4fb75b284eef8cc4e78c0b77,
            0x2b0d47a516ce6b6e83ec1c0d48defe9358370df027a6ba28,
            0x854ae3d303c9abb246d91c1e7eceb9ec6811c6e7e225e55a,
            0x755dcefd6d4c2b83a4508cce4aa584f6f929b4a945c3905a,
            0x8a717bfa4ce527caa3d3b49ab82ebe5fb8d04c1b898bb3fb,
            0x21066e7dc709e9d7bcaf844eb7be533a5160f3da295996dc,
            0xac40493ea9c1157fa34e5d42c3c1e80345173635282ca536,
            0x5b7752eb61b901a912ed02c643706c91c2d85374c9048b18,
            0xaa66e88b23fdd6e047bdcb14d01eb18033f4211ee32cdda7,
            0x380a1f1f712f5db4372e9db90a69f1c5a7e4dc26a9f0a905,
            0x14ffa70e55c2cbc1f834b978cf80c3477bb0c67a5ea2f92a,
            0x9bb02c8039441dff72ef5b976368360d7d011df8ff9e5eb,
            0xfacc39f7b780980021bded279cbb48878af81d3455bb2c67,
            0xe535de2d464c1d83fa233029ce548d17b72b28a208350ba3,
            0x960343da2aa5ea0e085ae7659fd0c68ac97a4da18afea1a9,
            0x5acc98888c5f34f89185521153346207ee2ecde14a6ed22]
        else
          carlitzDigits%[
            0xb8f460571ba271b9892209adf09f8ea7605f7d525ee24a6d,
            0xa5c08400cc6e0ca508f481a545bbb7467560cb05f9435597,
            0x15d347e07e00cd1a50a2e52a07991e8c43d4c15f7f2fe59a,
            0x41f0ec8a8404b51e567a527155f9553cee16910633b12a16,
            0x12d89b602d3e49b8fc8240153f2daa1dafabae4c827fc090,
            0xc51037223a02888a200fa22f803046c59c355ab6f39a78,
            0xa5ea986ef4b2ffdcee074352c050e2d0de7693a948b45e79,
            0xb37d2009f382fce53b8e18915e33021378600ae224df99,
            0x5ef6d2ac18498d90af67adda0aafe5d48fc62d1d4b84882d,
            0x56a747ff9435402eef2c71495ea8d1175fa14e594f3cda16,
            0x6e3fcdc1948f6fe6243d5390efe5b041fd9246e4298ea825,
            0xc150414446e7ead2c41be363803c6f49c555ba6f1ba7aa5e,
            0xe9591ef4c92a634f0e2f58313f0b6fab4972d41f40af9ab5,
            0x592edd1bad26e7c2cbc367f07efb396f36b1570bbfa8b595,
            0x2dddbaca6e4fa45b27a13453d4cc3dde80d670b727568ac2,
            0x5be5a6771dca7d6ebfac649c31fc0c7f63ef7b4982d5f0d8,
            0xd0aa6a1d905402e314781e947bde972c35a2b8011f7049f1,
            0x2df64faa6d1e0b27d212604b73b1f6df07c249740c9902ff,
            0xdbbbd82ba346f9c2ffc3086c41c36623882879b9e2cedc21,
            0xfeba5b05add83af41a8e640d748eb55b9fe90ec9dbc5f3e4]))))

private def forward4v2 (k : ℕ) : ℕ :=
  (if k < 10240 then
    (if k < 9216 then
      (if k < 8704 then
        (if k < 8448 then
          carlitzDigits%[
            0x30ef70621ae073398ee2062de89fbe697bc34a2b9011d898,
            0xe02a3e59b8dc7ba7e6f1e18f85e3d876ab346f2cb17fd5ee,
            0x174342c07f7eafe697aeeb321e192d8c73d4a15d10eb3a21,
            0x28863eae424d3aad811df726bf5692dfe1d034c578378143,
            0x4477517fb9293e161326ef5c63a6030af8870015ef749a86,
            0xe624ddf495cd6d6623fd5c10f7e5808fe60e719de77d3ad0,
            0x84bafb1d32559dd02a1e8349406400791b011e46539b2a27,
            0xebc91bd4c85401b3c9235629268b5cab7972b41d2f6b450e,
            0x30580f3f6b6f68711ca4c2a79454fe8c3977f2c8f42e1ec0,
            0x7b7270d5fa58d3f5c8059b1a884794c9d7fadeee4a5dd0d4,
            0xbd046bb4aa3d12801671372ee999bcb6407d3f8ed35b5070,
            0xf1fa096e56b360efd061de8ffbea7585f0d535ee045f3daf,
            0xc68c295eacb98868fe0ab87ac46499766dc89d63c1d69868,
            0xb51505b8d0601c234c006711df387d7b3e99a66c5d644acc,
            0xd36f6c2fc3b5a92f3da78e5ea261f08517b29e7edea4f926,
            0x3e076db251e0e53a41259984f0cd8eb08670b1229e03cbf5,
            0xa6f08700ca6e2a59450f37322899fb22ed9bf67383162b3d,
            0xe9ad771c145cf9a23a17b040fb38e7cd34ae2fa535db7052,
            0xfb6199f84ee123cee3db3c1f49256e4398e87b9be68a0790,
            0x49d4095909723ca01688c20039c467ce30c2b09e88a65523]
        else
          carlitzDigits%[
            0xa1f05822c681e2cd3a8bc9939761d26b75cd09f6d782afe,
            0x44e74863d4a8c87c814628c817645259bf775caad6a23e55,
            0xc237f029151d5b216c729c8af764ff75712ea4a1d992a8d6,
            0x4c68f70ac9042d1ec67b7e92ec3e2f5f1ad1d328b7ed2e26,
            0x1abcf928e9aa4f90f044e79871810744f42af94e3268a0be,
            0xf97ae34ad771e81680bc1ab328223f178d3ea786cb4b6ffd,
            0x8ee0ca44d0e68ad8040dc027c6b847419558ba751b8f740f,
            0x56afc9196bee06c7d625e824802611f3f69babc2863417b3,
            0x272221ee0acdaa7280a3fe696dc937812b6d1cad28e47d54,
            0xbc5a33657d0c87dd6085381bcf74aaafa6c65c976a9a115b,
            0xcd888aae7e48ba65825a1f5ed479c7833417d5d3a7e1be04,
            0xcd126edb19d9b490789f5f22f8b2fb14edc585cf6492da34,
            0x8e375801f110f39c30bc278db5ea700f005a6f6cafc8e2a,
            0x2e1033f9f4e256dcb1ff96b8bc6aa25900ddcc4a89288a85,
            0x53fb8b460d4fc3dbe82b9b4689c3ffc107f23eff8ae1d1ac,
            0xbe846cb5bd2f3cadaa0a4fde2d7835f12cf3e7d6a3ebba64,
            0xc5d24953d6c89bb826ccfb35b0996a83cee41b8c583b7d67,
            0x460ca05fbba92649bc093c7d4a4b8529ca87d3f49af82e00,
            0x2e4433c8ee80611ae673356cdbc25a6470a7bfc86e2f4222,
            0xc2b39b162dde4bf8f882441534cab5d397e4fed228ee15b3])
      else
        (if k < 8960 then
          carlitzDigits%[
            0x612dd3e72a4212747c99e2c4224c2bf792fe9a9c717e154f,
            0x7b851a30700fce708d5c8fc5597c90c83a731da254db26a7,
            0xf3169a6bc26415d3f7232a29e68adca841fcc500cc50837b,
            0x9cb3566507dbb2b1e1253aa3045dc0f4c586b80661b311e2,
            0x6535509bbacb1d525553f3b659fb87b1f96b43cd57856b65,
            0x2b154795c83fd687ca3e8f9b90f34e6543db3ab1612439dc,
            0xc2a25baa733b506fb163d57bec05d1bab89b08727faa4845,
            0x2fe9d3955f2e8f46ec131c494a7785522c981fc34bd78c46,
            0x7dc8943ff96e4f4332c093991629d3b4e306ef3ecfc36b12,
            0x90d4f698f6eaea91ba70bbf0c9fc0fbee1c7b294b4ffad90,
            0x87221ffbae1b1ac70a7f0f2c5e1cd30c1309988b65503411,
            0x39399d787e9f5fafaee1be073afd870a15d332620bd992a2,
            0x9b181a76c5479b94da8c7177cdf08a5d98d777512cb34283,
            0xd943dd9c4a292b4eeadb287021fbb71eaa521ddd2a056446,
            0x8e73d356bd4ab2d10a014713323168242db3aa7c82f74181,
            0x36297decb6ad2ba20bb50ca386036323cd5624c22dc2ab16,
            0x4737709a255b32b174dec0d1c75b3d0761f072248b408990,
            0xac1a2472b98aa20eade09fae5e87acb39e7b7a061e7d2732,
            0x10204f73b5f6d4e0dd874c43c99c554a6efb1b8926acfa25,
            0xb2b96883cae9e497a65607bdb1ad071cf8bb406d7e0db874]
        else
          carlitzDigits%[
            0x2e6f4d61957f6c06223d5fa36902bd9f8e2ea25978f406b3,
            0x9c7cdc84fd66b2d8740df8afb7a94643975a9a715b03ab16,
            0xe906864bf8e960c9084f54f1330b77abd283e3f19af22e3c,
            0x68bcbef758ff0e9731689608bd0a901fe450fddeea034712,
            0xc8d86721d5a68f897083de1601071648db94a6329eeef9b2,
            0xb6187d8cb7bd298209b508ae79189d4eb78cd3638a81e804,
            0x2113b29ea15272e5f475263e0a837457f3696516a5aed04c,
            0x1d9faf79a6183d2bbfe73ba1293343daf491afd1d732b59b,
            0x7726153cfb6221d987dceba6c6f11d6e7c2dc02a9bb91eb,
            0x65213ff364124060ef35b57ad69851765eb14c796f0b1a79,
            0xa290549ee3c18173f2f6fe0719ca5c1d852ab65d28fca1aa,
            0x124feda59f242f1f4f808c6d5e2fc20e9fe55c0ed71bf126,
            0x5f1cba7f8dc66a9734e9adbc4979834f304a266ecfac84a7,
            0xc80bffa3525718170c68edfbeaec160e6873b52a7bea4d70,
            0xdc185ce1a2099f5751250b5baa6e609a3093103dfef4b986,
            0x7807e1b0296c1428b3a07cbeb1b90c099f02833b7a30016f,
            0xd3c469fd979461dbd208c71dc8c0ea70cf085e54d3332b77,
            0xeb0d725c174d5f814672c88ac67e9d42b77928020df5002e,
            0x71188d794be32ad661ea3682bc1ebed739c17af7e450276c,
            0x82cefe8c4084054efca8c84a626c80b600e1107c1ad4735]))
    else
      (if k < 9728 then
        (if k < 9472 then
          carlitzDigits%[
            0x4815819510b66796291d49ddb4ff06e11cd3872b5210547e,
            0x99e6c9dd57d59ae8246d3dd63d565d1da1d834f4068e240d,
            0xf7692a94a4d998a8ea0a907a357f7b42931160ddf68af6e5,
            0x248e26913e33c12b1610d7051f11d28be178457d9b444ca4,
            0xdfb85aa1ae84684cbf7f8deea47a2cb2ad07eb1430b9a51c,
            0x3041713eced1db5f614fd94683c968839a1689079649d8eb,
            0x60cd05b04f0f5e71ad5c7324a0b288940afe6c38b7b70c7f,
            0xa571dea54e41ed980908d67e138736b2c299c3c7f5bef0b4,
            0x882d7ff46af9686dfc9d0c5de9a037f9ab9c96623d7a4af8,
            0xd300f010fbeae591a4893c03c4084456705351bd493a561b,
            0x11573312136860257e5be77863b4a8065f1d015006e6f939,
            0x636921c787e0120135bc36d42b5a83641d3ec139edb4ac78,
            0xe4b93d34852a3b4f83d643c365cdda26baa133b9e4c2d24a,
            0xdb51d98ba806ecd935f491a772551e8f79710b0b07abea0b,
            0x92e09bf02c3e48b8fe7b87e6b13e7e3a050fdb044e755885,
            0x4ef38c5b630a80eb7be7ec29c017ef9a8c24a5e2a783b3f5,
            0x76f13970368f576bbf6b8dfb5d005df1a004714c8d485181,
            0x1d1036669556dbb646ea49bb09750357efcb9964ffb8e499,
            0xc877ff6353d71b2f8219f018d12a63a2832aef46cf308d8d,
            0x5de05871ab37e7aba06fc5ce3761428477b35e7d6d3a1e1b]
        else
          carlitzDigits%[
            0x35437b39750eacea27a554a37702816629ddef72c2a371f0,
            0xd2fa5b5b72d9158b3aa865948ddf372f75b0c925fd8d720b,
            0x594c96dfdb24a752aca81d3f878c1ea77a2ab2a1e5d2d047,
            0x354a05e6f2dc5ba763083462b9dea691894c7a79e54c2cac,
            0x1facd7e8b41931760d114b33292a8613f478d9ea442a4c3b,
            0xc06e9163299a15cbc9e6881679e89cc6629d798e975bd30b,
            0x770d1238e01ebf7a6f48affd19047239ff896956bdae944c,
            0x959f2f78a567fbd424b98d1cc15a930a300826e15613b7cb,
            0x12524baa7445540fcc5968ffa0e4aa4090eebd606b7c754c,
            0xac65be1a67cfad5b356f0fcfa36a0292f4f498f2e7158a44,
            0x1dc12a3e5da8fda2d5d4b076fb2999c7769f5048f4d71f43,
            0x2f9db5492efde24ad5290eee5b2b83a61c8f7fda90281b41,
            0x88d4edef2a4e45877a253025f9e8e26de55f8c47be3e679e,
            0x10f84e0a7b054af319a0c97bc3ec787db494fff8ee4c7bbc,
            0xb18e7a2defa618085fb5527b19abef112cf208ffd4926d4b,
            0x3a756554f32da0a6e7fcd427310a0dd14ab32a120862e99b,
            0xe22c3186a7629a0225b9e9679433cd76812801146d8cac08,
            0xe481b545942b394d81f64783e912c39913ee612ae3a4dc94,
            0xb1ed0c388560b4fd2dbca2bbb46c91c0e7ee1259350f0fba,
            0x5988fa20ef99d677c39af4245604384e875b9face47d0c95])
      else
        (if k < 9984 then
          carlitzDigits%[
            0xf038f1ce10c067762c9d42ee22182bc6889cad5a26f2b69b,
            0x1c2de20d0075bdf26a5b4762c83480981ae295814472f9f4,
            0x4e1fd0795272d5fe552cee3668e1c07fe6338a94e8b8ca88,
            0x5954ddfd50eb1f4cd2df585f21a5b7feab925819a18e0b58,
            0x504fe26edf1b69f2bc175b3f08b4652e3dbcca627c22bc2a,
            0x7f47ef30716ca42e402d9bba96314303ef166106064afb96,
            0xa6369311e24cdb62a77b161a6ac11bd32c6c7d9c940ee30c,
            0x7885654c304d71812b89937c9cbc28c4a3b5019ce6c8d67b,
            0x62b2aad964a374f545ac71d172b916f0698f0949032c09d4,
            0x55532e9746df9bfb58944439357656aa56ed1cc1ea72108b,
            0xbfb06edca4bd0f8735ff700346c2e29d3a2bca57f8e90190,
            0x123bf12ba63899a222f8218405f8a6a056a2df81d0fae6e4,
            0x70f98db5ea3a456f7fa53b2596d03c1da72708b7193f29bd,
            0xc73fe1a5ec5a655ddefd42d054bb456dceb4e0e2d07a3980,
            0x35fda6aa569e99795dc5509b1f745aae495e23a7b5deafd2,
            0xd4c6b831a21702dce508d1c5034e69a4765950907d660ea0,
            0xc5bf36d22b56615dd9494dd6f4621fd581d08fe7ee29cd4,
            0x863c403e79c2e29e3919b65cdd84aab565a68dbc49298998,
            0x9747d7573fb5a4c90dfd7c69e96db24f226513fb3c21398,
            0x61cae624d7a7270a211f112f9e8c595e405e31a7ba10b04e]
        else
          carlitzDigits%[
            0xbd186b8f93d3615110f33a12a0612f7071f15df74fa86280,
            0x741b3ed039cfb48c78a466cc8b63fd96e0f9cc37f754ebb8,
            0x6a9ae9732de18ad8f4b5ad040f3d0fc54846d67f42ef9e06,
            0xd7c9c0f222f5faca71d217e0bedaa8e615a307131f9baf0b,
            0x18e7087f0b21a1072d6169d36f2ac21377035f1d5f7cfa96,
            0x1ffb2e4a58e8f725ce5a874a25502537cb7e2a9d917ddad5,
            0x4b1c88bd578ba446534f23da286e5fcd02ace11f3bc3069,
            0xddb3af21aa898408f382236bda56a5120f8859eb842613b1,
            0x16264362f5d455043e4e8bb9a66893f1e38c9ea62cf07904,
            0xb4fd2aeb4e3da6bf2218ff20420068462042119fd55c6ed7,
            0xd5d2ba1864748e10ad50416272808af946e331316e242151,
            0x93b8f57bae98e09ad089df1ff8c908430b43944347da2ea5,
            0xe1e91794df2acf4e6c1b1c597d8beaab9973741dcd4a814a,
            0x34500737eb7e6a4260c23c02a91eb291a14c8b620778d275,
            0xe212e0b4da94a0ed2e38a560f422dc03446c19c3ebda93da,
            0x237f57432ff2191cff68e527b88b1e1e612d7f954b6c69be,
            0x267fc25bc24b13c73c430cc27615253bf4b1a525b9d882a,
            0xadba2732b6793de9a609087db5727b59741eaeca25a550ae,
            0x88197f0b530718d365e032e2b4de995ff6d055dfba03837b,
            0x40077e7fe729de17d3632bd7e8c91dd4c4b63877beafb930])))
  else
    (if k < 11264 then
      (if k < 10752 then
        (if k < 10496 then
          carlitzDigits%[
            0xc7129f98978569faeb44cd540dec743b0567b5ea3f928f07,
            0xcf14610406675535bbd757cae962ee14c7d9ebf7b861a3d2,
            0xfb218205f4449992d5536ec92c554915903f668139b3689f,
            0xb77b016f33cfd88c1d5ec325b750a14606e3ead6c410047c,
            0x4e0420195bff2bba3897803ebc61c485782ea14681e847bf,
            0x10b530d43854365da0ea5a136e62b39fd62e11601686d4ca,
            0xd88e7b93b3489c8028bf45aacdab37e7743d313e0d2e734d,
            0x5aac911fd724bf529f20fa2e59bfa2c020e4073443199deb,
            0x3a921a66bbdcc840ecc720ce50877663a8a8087d01451046,
            0x6679b1627902f0418ff852e118f70da8ed19cb28520a607b,
            0xbdaa6ae87e0cbae6f9dce84582cf6a5ca1a8fca2d5035003,
            0x711d3287a16045399bcc4c24debb2567511f36fa0297e43e,
            0x74beb53b9d86ca1660ac8536c9fa8248dc85fff9248352fd,
            0x15be44e2f8d44ee331809c6a89ced85d74d504cb18298177,
            0x4418cd40817672a88a085d0105cfb7d99f66cfd678ea35bb,
            0xc9748354d745e8791c8322ec649ca6393f63c1ef7f98081c,
            0x41235dda7fdba5885aad82af43a7783feba4290c3d39ad62,
            0xe6dd51fc5922c35e70e2a5aab87e6140f77da801fe72e716,
            0x10684f4c8d88a766ca8b6f1faf248e40d8ee8258150ff35b,
            0xa046e27cdf14a7ed20f6defc00637c800b7e67e71a56f0c2]
        else
          carlitzDigits%[
            0x59fba248206406373cdf62706424a78ed20c1884754e104f,
            0x718526768882f1c6f233021242dff4aef2b96636a3993023,
            0xdf13aa61a998222b8fe75ba1e710df9d8c5f5e4cbc0863cd,
            0x9c5f57e3f0d65c1cbc7f81245353436542a59fca2e2a59f8,
            0xf505cc5a8347da4bdb5ab1a4dd3c363e99c762950a8f5171,
            0xfa10e59f14d26f5eacac42b3d923dd5269b56c36242ab51b,
            0x1b2de1858764ade24a7b65628c3c4d69811801746d428f94,
            0xa3f97bb40940039bd76d6ab5592da3e712ca63657d9be0c6,
            0x2486b7b4de725353e2c86481d8bc45accda7d5deb04abdd,
            0x114f8c0e03fc523ccbc2749557f32ba0aa05c51050bde514,
            0x7f91e4f7bbab18298142bd194e74663e1d67cc25dc247f1,
            0xfef834802d6fc3969691d817f6d2db74ad3bb0330f9e702d,
            0x5f4baad1af6bafcc8bc0d3eeed60cb7fb12324b6457d9137,
            0x702a8f5949a32fcdbbdd80d5f0b027468ae2a20255b9d1ef,
            0xe522cc74832a21102d0073115b28fa17072c5f435f9cfb56,
            0x5a3fa5c137f62919ff62e51bfe739321d75210189c77cada,
            0x64af365e28d3f32af7e835fc2d0aae644733de23d39c1229,
            0x987784a9fa0965091009e47c338576b7d943f471a2f25e2d,
            0x199e5c2c9f48819b7f70027e75e71598ef5e5c9da88744ca,
            0xcf67d25ebf74d42dc7b22e75e215f06d1dd0aaba96e669a3])
      else
        (if k < 11008 then
          carlitzDigits%[
            0xe0c2d03ae6718a1b7107f9e4830d69f476f9535412eedd5b,
            0x6bad0bb0530f5053b1183364203200951add5bfed85d5fab,
            0x1b00726f9db42ad65c38fe81a8124be05a84da426595772,
            0xdca1d6cd068bb27588ade5ba5a6f4fa55b2558f3a05adfe9,
            0xf92a7205ffeb5c12d715d33a1b5cfaff0d4e6b8717de6bd3,
            0xa32a57ebf193a5d95503b1cb035269aa544514d03de68e28,
            0xd4bd05ae4da8c4609305504ecf1bb526d71c3a7e8eb9ac6,
            0x8afb71b01a110539ff4d3af5e4e8d86f7dd2bd55ae9a46e0,
            0x5584c4bbe2667ad981f5fd448b92da9d7155cdd08a1d4726,
            0xc8b7fb1eedf9c337e9ad6c4b676ea29bbc7569f10970568f,
            0x9948232cf535ac9d36cb7652ea61bbf86ee163111264dac8,
            0xe48a1459ecdc4abd84c627d809400c1103cc525ccb0c5709,
            0x108be551376effc60626c822b7c67e317a9eb3cd062b1783,
            0x274221202951ed0a4e526302571f611a065bac92489a7c70,
            0xbe15ad5a415e347807c6f09c5ebcb93f8235f5703f003a6f,
            0xa28c54a5da2ff2a2f474f33b5032cfdbb4a6d424b40f935a,
            0x97aeda1bf058fb7ce745342e2ea64a1d8fc9a5d724102731,
            0xf30a7a520c9e68273e56b8c2822015fc15c46d724c9582c9,
            0xaad73ae9a0c2fefe31ba9d0a8b0ec393434914553915a8b7,
            0x179038b16a9d977f41e3ecd66725520c5022d15e7f2cba36]
        else
          carlitzDigits%[
            0xf64cfd275152e45a40e59a376e2ab3a0ee5062e6018af796,
            0xbe36a099055d05511b1c4cd4df54bd1861c072448b8eaa0c,
            0xeb62ea8324e198d8fb7bb298eeb8cccd9f5f784980421b60,
            0xa38528307d714528ce1768b0607b00d045cf748df8a75e42,
            0xfa7e1ead268c60dcae0e870cb05a14f2d5e51ad1cacd51f5,
            0x45f39a584764c83862a1de95196e5da44a592b7662aa3971,
            0x23f9b53eae12910233bacd09dce0d430b394d86ddfb26a75,
            0x6a15706c1eaf6c450db8df1e2f7b4f48531ce0ca6a65cf04,
            0x18cc5ec2be94c3f86bb62942039fda92714b34577910b36d,
            0x20266ffdc40406cc623b19678ed3d1e15e014d195d4dfef4,
            0x930437b52e561a501e9126ee5598c4b5c07a3e99c1757dcc,
            0x8a82f9aab73a27835eb986ff4b0061b1d895086e7fa46a59,
            0x6ba99315dfa68e56cf24da26a02451f6ed419c74d178b92a,
            0xb6910236ff7c4384034ef04af18e15e06fafd652bd197366,
            0xa03d112b3992b66103be2a6de9691e94cb45a790b5462ee3,
            0x1bcd2624faa5b3ba17453572ba211bbe6e6d61699e95c83a,
            0x616f2e18985ef3a4f6f43e3c3a8a96643722af013147d59e,
            0x177bcab16e7fade4958eef7292c63433da9bf3ce178d34ff,
            0x423aeb1d6f2b62899955c43a796f1d907f4f2d974a9364f2,
            0x8f1f30af7a8ea0d92ec79c9e849c457e7ad344bd457cce96]))
    else
      (if k < 11776 then
        (if k < 11520 then
          carlitzDigits%[
            0xfeb0e6a7ae8b32d03ab1cb0b1a50c07bd1ec77b3ab081e7,
            0xd2d44aca51fb8b8806ac06c44b7770dffa64950d453a2d65,
            0xe7ca43d2749eb82680264423ff12ef98af0d18ebea46cf56,
            0x2de834b7da7e0a4370c01c00a91abf6ebab2e618dd8f73d2,
            0xa151f2d2fe56a4692778f1e05fc433ce9c25495172cda1f4,
            0xcd268bf2aa7912036df7c035bf2f1169d5c216ffa1b9be77,
            0x4df55532ee0a91463332cd89dde3abf64c0f86db625a03a5,
            0xbad1e9e52e2e4d475dadff34d6c0bc3e4148c46c2fa944bf,
            0x8ebb72a3dc56041ccc7f6dc3ea9c077f4a916eedcc65413e,
            0xc48c2a294f8c185c5f8448192e6db89d8f266f572caf1d31,
            0x49f782533b8a31eef7acf4b6b9291d7895e0971b4270798d,
            0x22019389637d1469396e4ea8dba7e99ec8dbc4f3e614fb38,
            0x497c86bff6d71cb5f6fc2997090d03a4095454505151b944,
            0xc54de57c2de9e5b2cf23666c3dc3ba6730a1460b9daab6e9,
            0x2b217033fbb8d0b5cefc58e90db35f204511fb382cc69de2,
            0xc318978dd3d7e152e374dd2ac111ed45b79ad047e4c93b1d,
            0x67210e47d8e04c2389fbb2fb2309f002fbe52b8e3868b9c0,
            0xccdf5df84691fc382f4e1af3d308b7adf1d7a55a2e8546d0,
            0x55e4c475c1fa3da14f04602fb1448c065c637defea634602,
            0xcaf86521d1ab70928eeea4ccf6a6b10b9886c0165cea7dbb]
        else
          carlitzDigits%[
            0x287f41400b9c51cfe62ed79b61f2ac20a750f1018e45e33a,
            0x576f706b24b97755ff15703ea681db92acdbb3730967b3de,
            0xdabf61383d808a1aed5b9ed8937c3746c8c9d764b0787b33,
            0x58a2deaabe44c0048c4febb8666b206f04b18ece0c23bd9b,
            0x3dc149f3881a3f701137f77e517b8eb1ed042b138ed859df,
            0x4d538b1aabe9112010313ba31e8252ecc6c8319a9f73cde4,
            0xad3c7234a2928a940ef3932349da76a552d079e60d538bb,
            0xccb0c527753d3b61924760e1fbcee622d9f1f511a3325d9e,
            0x8779613cf768525fe0f93e1d6d213201206d7395f6943f2c,
            0x38aa9464332f501acf2aaf44e0da6df22d6dcbc0578a6b7b,
            0xd292b4983c743e165edda6665508c5f336f7d30c125edba8,
            0xe64a0f97db405a23a5fa0e185ac8f9e0e827b78b00e7e6de,
            0x72610084f82ae14e01e047af27495f2d8dbf5d832677571f,
            0x27fa2097c43e346144847b5167b91ab6f102f8dce004fccd,
            0xbf6d21cb58437b4299666ddd677242a2728f1405c005c464,
            0xfde2ea78a10d04efb60e77e0dc05d774c9f82f5ec2fb7d61,
            0x6bd9173e6a13e6eedc609e8d7be5643bd39ad871dfbc4869,
            0x2e5530ec9e276d552e8f1971c5289bec92c5637df0cafa68,
            0xd395c8cbb886cf3f5a384a91e4381cc6fde20d3b0bcaab19,
            0x10cf884e0b7c5a3cdbf588faae46c0cb7483581d5cf47d87])
      else
        (if k < 12032 then
          carlitzDigits%[
            0x3e276df28e115adc968836feeab9ba81a012fd02d6435ff0,
            0xeefa396e36b3aecc4c26a6410a771ebf2683aec332ef02cf,
            0xb88d0d5ce327b754acb91d1d87ac1ee7a5db0d47327f7f3d,
            0x2f3e31d7d4be17872b48a067f1d418ff7591feecec65bddf,
            0x3d4232757f0169c6bce862c1780afc530303971cd284e166,
            0xbcfa6849b8ef3729ce428779adb734e9f8c24dc75fc84f73,
            0xcffc64840d673a0d65a715b26d92491589fa3c3017ce348d,
            0xd48f45587fef0ec5e84314e9334f7723d203e2f2e534d1a7,
            0x360a031f312fde53a8e1a6899c08c00ac47a046519755546,
            0xec7e22ed5e1d19fe5ce2bcd4c6e3b1819f154f314303c268,
            0xeca2c8f945eecd284c6183266788a0f1e6f273dde3fd3923,
            0x35dc37c4297a816419333e2213d9d6a213189a77c6385d6,
            0xb41d2c7ca25995a8d5c4efe61ad9240d3cc63f765f1da5d5,
            0xcbeff8e35ed700c88dd7e7cbfe8c280e1473752bfbe975fe,
            0xad05bfda647c33bc087f67ef70ae9d1bc8978034c08c4577,
            0x32c9742d264e0a6f93ee3c2d7f1e915ff7ae528769482ffe,
            0x4ee774252c25f7cafe29a51f0cc7363f77bd273e21e028d1,
            0xee32c0237ee16cd914b6ed02f6fefc40bc8d3feda9ca4860,
            0x4c84f68c3e09c3b39b21c515bb30acce9df2f4e4f874663c,
            0x8a8c65e9d02688897e4da58af546b6cb9486d8166f629aaa]
        else
          carlitzDigits%[
            0xc3aa96ea3e083ae50a5b0f7de3bfa86967c371127e62099e,
            0x62270210404fbd966a93981376d128f34a03d143cdabb646,
            0xd2fb01b0f6f6bcf6bb5732c115cf3a2065148cdc48e98a2b,
            0x979340651bdb89880f56eba58650fcbd3d157e37edd1687e,
            0x9607a01e5bfca33d2987901e9c43c4c170e350dd7b7cb296,
            0x20c35039defffb06923c3f912fe630ae1a4d8994ef6f255f,
            0xfba435c8affe1a9d24853c463e7520db5a4e9559450b3707,
            0xd00c145ed74adf8e781b34598c90089f67aa89a3fa16efc7,
            0xa5cb241e052db74a3ad28c1669371d617ead6873c158d41d,
            0xeec5d63ab7a5618eace0a6d0f2390034fed96ca905c7cfe0,
            0x2d394bcfb0c32779df02a5e5cb8ff82d7d4b47b043267aa0,
            0xc45a7e953945c5149b9774daaf4a21e5582e80196f3caf68,
            0xe1668e8bec6429d395166e435dcdaa26822942a8e5c0d048,
            0xfb559907771f53707aa602a0145bc0e5c5a4b82661f3ce13,
            0xdad3873615b107266162d5d415dbcff16d6e0bc7e9eb97b8,
            0xaf804ebc594cf4692fa34483c843ff9c6a296b911b64cea7,
            0x8c54cd04de662cfb4849440ecee7d61eb7f4dc2dd785d21a,
            0x1ba01b06c35637b79aaff130cf008fbd96d76b5570fbfa35,
            0x28ae3e5f59af0e5358e04911e3381f4e7af31d2b2bea8919,
            0x54c745bf9086cec9f2c5fe9a43a06b062fb18e78deb5f904]))))

private def forward4v3 (k : ℕ) : ℕ :=
  (if k < 14336 then
    (if k < 13312 then
      (if k < 12800 then
        (if k < 12544 then
          carlitzDigits%[
            0x3d096baf4d32dc97c55e9165450ee52c2d49e676a0abb597,
            0x5a3542ba411b704df12611506455515bb97883b568439b96,
            0x8a3f1838c5085b0b701ca456041d1986b3d9214a8c0403c0,
            0x14c446fdc2ea387efcbb0961a3d89ac671e345ef9a637e8a,
            0xbbe96423d3a95096ce627bd5490ffe590b81a6188280c16e,
            0x45619b7f754aac695c23a3b821b42cb9bc62c603b0419ff7,
            0x6ef50707ca60e422d9fb7692abd6e95cc96a7a109b884c01,
            0x2511566459b3627d0f0f5a7195283bef56aaebae0bad0c90,
            0xee472fdfeea4398e3773eb08c7adc95fd44b2f8744d275e,
            0x84f91ee382080056f328d74a526ce0b6cec28c3b621a82c,
            0xb79e7e8243f0c11f7f6fe524300c0f0e710d5fb74b286173,
            0xf3fc06b1490d814a1329d667ea3a6085dac95bd6d8ac4449,
            0x354ededb47ec1ec3e85214cb336f77630df25d1432997edd,
            0x2c7e372e174d9273e0a1328cd4027e6438a780f0105cc435,
            0xce90c7709505414eed1b952697c3cbc1686e01c7d5ad6f35,
            0x903631d3d49befca4bc58c49b3d708de7cad47942b6ea55b,
            0xbbacb5c0afee2d614b7c89ad55aba6465742dcc1d6032517,
            0xf50d465c78d160b9193e7613e8ccc024decdfb65ec3ac3b9,
            0xefb7b0561bbd8a94e96f29bdc260424440e7cc2e89e055f4,
            0xed1e232d5dae871961f2d4f415272e08a37657f7649a0d5b]
        else
          carlitzDigits%[
            0xf27af549f31fa0c599fa280ff15b8d294b4329120e62e579,
            0xdbe8460a487b4cb188dc80d54758ce8086c8135449754ffb,
            0x21aa8f13e017b1349d777e81a6285dec4a4cd26c13e93c2e,
            0xf799804fe78e72a5690c2733bf7c8eb1d90cc7bc9ec443b4,
            0xc19c04e9123f66baa2d1e4b276c639ca8f744ff35aedf1b4,
            0x70e3f07ac561cc33bef66613e8e3bea97a4349131e60c57b,
            0xdbec4bf5538521cb522b2172041bdce6a20a17d040351b7b,
            0x8a4c60de385ee1a604604caf4871815dcfc7d9738176193c,
            0xf03d8f3853611bcf83d9f0faf0ee27a68b22e7c6de32bef1,
            0x3b1efd4ce17bfa339b166f3d61adf71d17233f5da14906fd,
            0x1351371df037a695b4fa7202ee41b301f51255dcb7ff9a5a,
            0x85aed5d5efc41af9244de337809088b00aafd19bccd278b5,
            0x4ce8c59773ceb6869660e8aef1bef2c0e48d8feb5a47af64,
            0x6b0cb9864e1d218ee75b3feccec25622e82a4e5d8d07b73b,
            0x288d944a3342ab4139706df166cea1dbb386f6160299c15c,
            0x72bdf4c61f5078510d1301ce72588b808810af22aa03a469,
            0x99c8d84c74f704eb18695e86fbfe1aed2e0c68dcbe397b63,
            0x49efff990b6387dcc684c9664de18a7d4636ca97f91ee9f4,
            0x3c2c17c0169190cf05d8ff670fd5cb74d286d91ca38713da,
            0x61457f9be4cbfd539516373dd294996fc55a7baf065e48d3])
      else
        (if k < 13056 then
          carlitzDigits%[
            0xdc46a933916b642240359b891ed652dddcaa065cc8ff6e30,
            0x6d7b3f1e3a535b2ba7e8f195a5d5b73a75bc8fbd707ce7e8,
            0x71b98f35e52bfb4c3048a4fe75a5faf57e3eba8587da146d,
            0x429eeaa4a058ffa2d3035ce148d9450b4e79938a36a92596,
            0xdd0269156ff24ba266e07cdb1958f6de9ba426f7c2dbc34,
            0x86c01c3d85274cbfd4ceb24753cac8959a3a88bb753019e2,
            0x82dec72c4a37d12eb3e2cd79dc0c33897cd0c265eb434d97,
            0x250db65d97491f89c67ac89af182f2bb029243dc8b680d22,
            0x38801e7159f30fd733e899190329dff27b8b1eab2ceb9e0b,
            0x7aeaf9c4e8760a287b8292149bf81bb6c5a5ba509e88797f,
            0xc5709b5fabab11af898e08cfc4dbe6e5e0da7d825f4248e0,
            0x40db7b6db2b420e35079010e44e0459190eb3592049f3c2f,
            0xc5b4a72fb15ab3ae8ba653239e082dacad351c9bc5469156,
            0xcde9f4f21ef5812c6e1e20319178eeb59904f004f1b5f6df,
            0xab41fdb2e0a871948c319f728303f241106ed1c66bdd93d4,
            0xed04cbb76e529a53ed16c1d634e806800611b3296a142451,
            0x99b8c93d5615df2cafe652c8e36a6c25c389efd7b0983821,
            0xcdec279eb4d6f8b614df6dd17c11e99e54d0ef51bd1261fc,
            0x34bc06b11c7384ef3d988785fe103100266facae48e19a6f,
            0x72227c75e31867f4a031e77270e56d8c24c0389bb6d0a9ce]
        else
          carlitzDigits%[
            0x2f8d4ea7be433a7efc8ce2c864d4a606071db26968942b40,
            0x279b86d0c9ce3c59690e8bd15158f2c0fe596a76bb997423,
            0x57132a60aae7e4d414b9ed1c0f790f4d48c6d77c3d29619d,
            0x897f7d1a4b252a0ee85b27619fd8f8f33589fea8ecedbd5f,
            0x3c414db3809a377001000b11a8ce65da3382b61e8291c14c,
            0x45419b3faabb138f8b8e0cc23bc018889a008a23f8010bf2,
            0x26ffb96936bd60b7d0d2e7e189380cc1027222a02a7165f3,
            0x74312c24aec82c8b99a1f72ce9bcc2c5c7dfc94c0c0903ff,
            0xdabbdad264b577d12be4a2c8348baa29103d378f7ea29d11,
            0x7cd9aac24e53d563c5522db5e436a42bb664ddd27adb31d9,
            0x458b9aaba1fb050ccc488348145447bb3467d5eb2f90af05,
            0xcf106cfb1d99384f6120f66daa21fc72e31bef73b121f752,
            0x50c76dc82c0dc9004c445ce7c20c95a415b46d9eab2c4d8d,
            0xb0df0e188720b1e6f78b14ecf8c2085154cdcaac84e6f939,
            0xb486d9bca8bbb73301500bb1ab0a0a52e079d1e87a4cb0f6,
            0x7307f7b30d025cfbaae64e0268c0be37597f0dafbf198beb,
            0x86cce5b30f09a7b25ed987ef492063b1dc98f77581c91083,
            0x9c0834569cb4e8720d205e2fe070d15d0bae51ac98282bb3,
            0xa1a32cd8a6a0f2018845efd86eab07e7cba0a1e65270198c,
            0x75ead864ab3ba1332d9e502d1f945b6e49bc0263f1daa7da]))
    else
      (if k < 13824 then
        (if k < 13568 then
          carlitzDigits%[
            0xafc44e3459ccf56a5065bb1896f5427403f9bb5582edfe26,
            0xad569d11fe4cd540bb3f565aea4193d23c4f4a5afbe4b0d8,
            0xdc44bccf87d7deb44742caea95ba3ac864848fff352f71bd,
            0x363e03e008d1aeed319c9836c1766eac9936c7d89e0c9cc5,
            0x7f79ac8242de22782b08ab00ea22e8032bf026fbb4962d43,
            0xdcd0a254646ca7b1ea726b0262423313173dfd7c3e97681,
            0x7c1900b6c50207e51e744254c2539e9626eddd1fd5a5d05a,
            0x1ebbc13175017b19033e421317f53e546054865b5367bd17,
            0x49eafc95a63af35d6afc2e33ad7c817fc69026395dcc94ad,
            0x6faac644975912f64a13bb36c924860ff0249152f2dba1d8,
            0x37d174634282eaaa8244bbe29383dc6949c9663c881679d,
            0x9e20de44f8e67bc3e6393efe3b06701dfbd52bee38a69a5c,
            0x8ba79309dbfac6ee79d537c56337d7d3f0f3a715b0ba7a82,
            0xe641a336097dac695c9444dc18a3d99c775712eb3468e265,
            0x823f130f3dcef4d986b6247df751a2e5b5d89aaae82a943a,
            0xb9a062fd3a5e324ef1ecf83b4e32f3221355990f0e58e419,
            0xd9285dc47fe75c2fa9e0a91514d03b716d23f683829efe2c,
            0x43406ac62f53afbc9ab1f10c36a77cf0bd6d3c2233b57cb2,
            0xf72181f80ae1abce63da3f608fdaf51d2e5593f2365ac309,
            0xc0e488780b2229803c7179f34f08c2577fceae86a5e80fbf]
        else
          carlitzDigits%[
            0x29d9420e202006b44759956b32920a5147b331f507acfe48,
            0xcd8a7a2a303b006f1160111464d62add4e63d503c59c0e29,
            0xa34e6ada2b0fe7042c401ceff5b4fad5a0df07435277bf1a,
            0xa7f120f8fce044233c008bf666f7396136ad574bbf2b520a,
            0xe2e68a5c0f7e6b38b97977e351307e26015393bcf884b566,
            0x8de00a7e7eb8bb8a1a252f8190c74e9a7a254a0ff8590763,
            0x9fdcf50c2e7793d2361a1cf87f025fd5a45833f408405f91,
            0x3288a17ebcbe68c1b86f362ab18478e2f301890191129d0,
            0x3c6417ff2eefe34912d4dc3b696d107e649340cd90241aa4,
            0x73baf564f136be2913b6ee7c635ae2f3369f5c2562050065,
            0x8a0e05a2f289a3ea060517eedc19d77aebe46b1e827bfde9,
            0x6ac93409ac7c0cbd08c45f54f852fe94e6f6132849b54e7b,
            0x22920162fdf48af2e8db95d8fc44e9368ab1539417793510,
            0x8f657105291befaa4b126013f13c1d7f7e9191d43215ffa7,
            0xb9b295743122be011347f59e57a43b0e88a8004bef949b46,
            0xa3e0567ffad3b35a12c53e412cc63699fa224b18ea772adf,
            0xe4a405c8cffed4beb8c24488cfe84be18c180e7473bb0867,
            0xae0d305c98d4e0b22aa8913ecf588f0eafb9198709bf0892,
            0x3fe0107101f3bcee5d9a4b6047db78e535a530f37059230e,
            0xe888600b11a1672daf4a4f28520ce2ea6865cb09e7d7a0])
      else
        (if k < 14080 then
          carlitzDigits%[
            0x6019d18e33d0215ee36cdd1949f6fc9b8426b71d2a7caebb,
            0xac6ca24800ffcc6a89685574ec1d5ceba235d9afdc1abd24,
            0xc5e3b78193f776f5348f2d713a11659c2c5c1e434f9784c6,
            0x75c884080501b6f6d9ab4d1f8b24dffd7b95e72cdfe66a40,
            0x927b6d27c18bcfd3f014e738724568cc27d19eb8cab5d104,
            0xcf3c8fc670c8a762a1d458737b2299a84e41200a8c53efe4,
            0x2ed3969ee9524ddd8a06a02906a028314bb26fa0b037017f,
            0xbe96d16b5992c23e42a4412789ea026b3aea332212153fff,
            0x5c3ad7e4c8d82fa22302b37937e99a4ff0f08ac40436f9c9,
            0xb56941c39864f38d8849458334d655ea591e8326e19b8758,
            0x5445b9364ed8db4b0e27079fdefbd2e5dcda0664408e7f31,
            0x6f793d3e3e13d7f4be5758daf746b05c7b62e501a5cfca8e,
            0x299d977dd6373d75bf073a616cf7c8519b8f71ede60ad7ca,
            0xdc51d745d39a18989577deb50c71ef031a69956c3b67562a,
            0xeaad746bf30b5052cf15973a935c7afe0e31ad788c80dd6e,
            0x4b43873b350a2ce9d422b39b16724353efb662c269c2286d,
            0xc1c06bcc93f6ed24cbf7b1a325b53abb6eac2e9c32b12073,
            0xff092254b054d1b27753aac85bb9a6cfc3bbc18489b80891,
            0xb767016111d39ccc5dde43adb6408271c08c008510b4c5a5,
            0xcdb3bab66e93e0e3ae9e862cb0a6f50b1bfd46e147bccb16]
        else
          carlitzDigits%[
            0xcd948a9547a6c9b484d812629d815445059bb7aa3b128cf4,
            0x48f3596576a560f3d05ae761883b7307fde97c1697990c23,
            0xa4f5b5ad9e490d89c9b4d706100731b3d58bedea49c58844,
            0x4cccf6b30677b0358c2de649dd8877c42be76d35cbd76f42,
            0x9873ef16c5dbcbf3f8ed7ccb4488cd576743ff9c0b39d21c,
            0x9f782f4db4272eb225755110f8e59e7661fd7c69ac95ab44,
            0x679306d8c9de0ba506f73e3a3a86745df35523ee28916633,
            0x72127862057c5be3759caf566b25c7f6f1a1a5ba2b054de3,
            0xc303e95255b517d03be682ca348fa7d60bc35af5a4553cb6,
            0x3f9ab8a46a91d1e7cc1279354fd04be66e2d8d40e3cc03f7,
            0xabd2461a24700e135ed7a65a13f048cc8088bc81c54578cc,
            0x8082c5ec4fb7183521d60b2850a305d7105f73fa88e67cdd,
            0x47aca31fb45ab9aeb7e0abaea1be52c320e20738a120599c,
            0xb67d03b00871ad295e144bcda6809671e88cf19ef2803b7c,
            0x300d8dea001e71788db7687f6daeaf1babe986c8e84c14f7,
            0xcac8842e26480a6371d7f85af3f18889440337eedb9b44fd,
            0xb8e094376c010e290dec8e255ab30ab70ea1a60723af124f,
            0x9b6b629038112139aef0998e819c1286e4c98f6821c1587f,
            0x3dba1459dba208ff95b9d1eb72cd0a7e5093bff46e54a43d,
            0xe844a398f9818745f7553fb1a93616031113339a13e8612])))
  else
    (if k < 15360 then
      (if k < 14848 then
        (if k < 14592 then
          carlitzDigits%[
            0x8db80acd47d6c9586361dd26878960b42279f8b2fd230512,
            0x3b3f92a76121be0a6da9b6ef2b2d920a3fcf5c5ad72aeb44,
            0x68daedf32e120d3fccd4ddc63afb6448f8edb726dffca436,
            0x4028ef0a8d04a51e467a7ded2ac1b401ac6c3b41673deabf,
            0x938c7809ebfa5ab0dabd5c6b07935360526f35c589fed792,
            0x9818218d33d621520155196ec519e54d378bd27498afc5b8,
            0x5a6b425a40db35897aad7e4eba696063db295896de5587ba,
            0xb0ba1532d5073b158ec959fd4d738b5a7418aec6c79c94d9,
            0x4f666dde0aa7dbad73359e142d9794db6f4ac3c49c6a841,
            0x167342f79e355f2ed12c11499d90bf678246759704e9cdbc,
            0x875a1f084884d7f3a49652f15326c9136d376616286aa265,
            0xd5d044bdcd14f6e2fc7b85634c3caf48455c057c654a0f85,
            0xa1ca07d2f7e53ed19b70f28e208750b1de7ffa05edfac00a,
            0x71508d46739d595076e615dedaa665dd8fd4e326d7f32e12,
            0x1ad36517d1f5032e696a55c517e8b39793cb368da5f60f83,
            0xd62abdea95f96d09bfc2644fbb5b19a1545317f453ae5d31,
            0x4b796c839d68b28074bec1c1c57b3f0765fd8d3f752df34a,
            0x5bbb8331fa98c42a6fe41ba71ed32c187894b7de572db5ab,
            0x712619dec2a6565568c53d156b9474dcaf46c3dc9c590cf,
            0x676ea1cc5840f3c588767dfd475042e67a42e59e3a91314d]
        else
          carlitzDigits%[
            0x7c49e92d6dbe9d83c456935b23f2289f442f365238e285f4,
            0x5af356ab6939817613523078260db1aa788f085a7f5b53a7,
            0x1b170a68e119d3286182876a6399d68f24c20f735f17a5e9,
            0x8d1775dce8a86f455acc44af9844e2758084373d7fc570ce,
            0xa76e43ed9c04f7cd807efdec45633e8084e7d8d4768ca976,
            0xb43e79c38b1350d414b932aeee99b2783be1cbcf73d81f62,
            0x8fdef8e235abfe88ecad62ae83a79a1e2fe02d0435312d73,
            0xe4ee2d9aa787fe143cff3d91c1d492163bc831616e13c7da,
            0x6370a971b3f2db038241fc8968092fc79be01c2329f87694,
            0xabda0b650d1df6ff825effac4078e4b732b0947aef1d1a55,
            0x6ccbc82a7d90bdda3725758c8fdd70b2c47436c141c47840,
            0xc19a66d389c8c59a9a8b7f1ab8ca19e5283ff13b8de768df,
            0x6e6ac0937812e13e1091654dfc8ee8a281f1451750bfba9a,
            0xa0f12e36877cb0629c83c4e418d3c8ed55b5c92c83e7ee2b,
            0x9aab65c7d04b73d28817673f73527ae20a6de5c03a71308d,
            0x8850011e28b81788b5e0703346a2e25319b78d2f36189cfb,
            0x28eda7b08b0e299d428620a007b7389f6af06c24b7b92e63,
            0xe1319e25cec9ec882a3f1011f9d4e216034040706f11c5d8,
            0x4374e9fd6ceb64aacd136f8e0e07f1ad2735af0e4fa0528c,
            0xe3e917a33492b9611d47ad9ee49d557c5ad144b94883d568])
      else
        (if k < 15104 then
          carlitzDigits%[
            0x5305b7b616d86b4dfdaae09bf9739defaccee4593cf485c8,
            0x1a8bc7d24bcb6d4dcb2489dd554741ff9806c6c9e2f202f5,
            0xba15806df1371375d2fc619736357dd78f4358730d37019f,
            0xcffbf0e5fcda46bbb13199e6c2d647244a27e6d2dc1b7892,
            0xb7d2b51471dc8bfd784b5f87000ce45f38d2a0bea75f8ad0,
            0x95de3a00bbf5311a9d44215c72fc8a3947633209e0553cb2,
            0xa87e80d745c1baf664531fe279310cd3027decbfb690e030,
            0x7ce6358a980a810effd5bbc42be3467a25600c335cd7a257,
            0xecebb6a1fa524b2062063bdee6a607e8cbbe5861a17dedc7,
            0x9d7b4c8782c664c8a6082501f6292814abc8268ba5e70fa1,
            0xd60abdaa4a08d2ef686fcb35a12f2d9072315bd41beec934,
            0x373d2ed61b536157d9750b2e795da9aaee5d58fc4d4dab8,
            0xa9bf9710de38adcf94ab6fa6247d532e9e1953c5089bac4,
            0xd34dc9b27675512c9e1fcfa9ee4831f1278de94ac32a2a80,
            0x13f89ae02e33a6a32216dd3c064028c6a0ca108ff66ba8b8,
            0x3f816ebca5ad0da737ff740eb9d91cf040f13df65faa4282,
            0x741f332f2231d9f6a253c76bc820eff0c43bc8b3fe14bf38,
            0xc17c06bef5a8da4a6da29f2ae164d374cdcddd60d070bb14,
            0xd06dcf85961a93a09b07c029f14801f1478d27695f6d524e,
            0xe265f1daf8653d8e14a6e25c78410cc4ef542fb3a4d80ddf]
        else
          carlitzDigits%[
            0xfadae40b1f9279ddeb6acd39f6b78261c7d233fef3bb11ec,
            0xf2c23417ac40f51afb8974eeaf25bdda6071cca7f6121d35,
            0x870f3a588b85e6100288c17e729df486c0a1c7b7dabeaeb4,
            0x682cbfb1ae72e302e243306cd1c26622882a807e1140cff5,
            0xd910ff70e514306c0fc0529118cf85d9fc18c92a502a643b,
            0x31757357d743e875febae69be873bfef8ccea486cd4b631f,
            0xb724bdc83fff5c6ba968a99515d344b792b8a8353f7697fc,
            0x9384f34f1fd28ebecaa4d126cf1c8f86af3918847679f709,
            0x6156ad9968236c2ac4137be166d928f0158fc948832f315a,
            0x244ecdac80aa371001ce288defb6ab2baee98cc8d40aec7a,
            0xf57efb41ab9f11c015b1309088657fcb52871bebeb912f01,
            0x8f18ecf31d890fb30ed94386c1ff7aefee17a6eb2229e542,
            0x75c63fca839676372d611eada6505d1facd31f58bd0061f3,
            0xfaa39a5099b08c382436b147539557746a876ef1cc5e78d0,
            0xb75d2cab42b051a4cc4279954c14246ebdd6eab61b11724d,
            0x9d942a9683c941677fbfe49a40f0ee7343f73b0d825df8d5,
            0x20b199367603df30afdd6b2690bb6aa7ceb5a62f235e09ad,
            0xaf95bb6d86267d57236102ada872415bec939fd8350171d0,
            0xcd65f5baca6428f9fdb506ddfca03bbf331167f7de52bfe1,
            0x393eff4ce5760528657b15e7960c505e54315979634d82f4]))
    else
      (if k < 15872 then
        (if k < 15616 then
          carlitzDigits%[
            0xad9a4a8883fd4108e380dcc50c4e775df1aa5d64368e9f34,
            0xef720ea8d93ef060f17d29ae15a455d9b049355605e8d0c0,
            0x1fe72388b4eab8ce85a64f23902a31e8ed759c1b4d478175,
            0xfa2f9b184d2125edb79d97ab3e4d827ec092f902e3b931ee,
            0x25222e55476e25182508f300591b8671f98962091381636d,
            0x23955697fb43b0796f03c5d78d6b751ce9286c7dd4bd594c,
            0xa38297d96bdd6d51cb1fb0332696477d953a8f3171343379,
            0xd86c1c9ec3c79694e5420eebe256d512370028fa852411b3,
            0x362203ee2acdeaad711c18bec0664d9b5f592d8b4aa85d1c,
            0xfcce362d77b2e921bd01ad12e6e5d98d4823c15c72c2a1ea,
            0x34a178ff5e32fa92f914e9c87ad49affa0eeff42d2c35c03,
            0x691d010f46719b0a27ab16ea6b2e83ac1cb339221d17ad3e,
            0xe7593af4892a234fb05ea4d2bbfe6641e06f862c42099fe6,
            0xd489c60be1067f3eba3b850b9b0cce7d5895790fe3a2d6e1,
            0xeb35fd7ae125898f7c929e3480e3f5811c6ec9c6585574c5,
            0x333777d0349c2fc64bdd8c7a3b3019004f1120cee5db30fd,
            0x70e119cf77f1ad284bef6e229abf0aaf0e922ee0327121f3,
            0xfc31ac25adb7ea7402ff419101d512150346407c8d2801af,
            0xcf9bf02bdf4601c37fc0048df80011bf671156edbc6579b6,
            0xb59d2b2b4d8e38581f08970091c4f7cf1c210959f2c5a1e4]
        else
          carlitzDigits%[
            0x421d9584cb55d0587e81e6fa55b0c444db980a671888c3fb,
            0xd6ec743b2c190e6d0d648ea55bb07571f13af8b19e477b9f,
            0x4baffb190890003bfee5b9a47827e1f0f69dabce640dd3c4,
            0xabcd3838b960cf1b3270956a9bced7936b49e54edb21566e,
            0xea2e0fed041006e462ca0285ba2d081ce0361177d0dc65d7,
            0xbaea6468260c0ae00a510f41a5472556d1bc1e9fa979aafa,
            0x4efc86bd4b8ff80eebf9d237cbad4c4b27b153245aa2c45,
            0xe736a22bba86e4160d57dec0933837cec849d667cfbe84a8,
            0x6146342d79410c015c6db394769707a249b7775ff55afcf,
            0x19670c3f03a1a9073d5695bc969f2978a985c21053356205,
            0x17e93e6f59baf58a55e5b02b00126f5397b69124f60f1cc3,
            0x289db6c1a9ecf25af5092cee1f234e578775eb2fb9186d21,
            0x65324622717c93e2f864b4a6c82481f511a665b62b1d4dd0,
            0x4be4f88c6609708af553176cffc20bd9d3dcdabca4c6db39,
            0xf08e144d334123c628607dd146eca19fbb4b078df80d3475,
            0x42cb942bf9fbb50a3fc5644c33dc08b1447337d653ea55fc,
            0xbae29617684182f61453276a08200dd1007fccbbf61c3f29,
            0xc34f7ad80b0de70021bf071198ce20220178440040119bd8,
            0xa37529b8a860efc5d3cd53bf3665a0760483b912639ad781,
            0xe9f918c32a6c6c9cb60ec30c385a94f3d69adc2e5193e748])
      else
        (if k < 16128 then
          carlitzDigits%[
            0x565fbd0294696e2ac2049fd91af65a24475930916d642ea2,
            0xc5ffe92394b0b6f0763357a2c05339b7cdf0c7a77a2c854,
            0x2ddaaff3a18bb20ca00e847233dd7604e02d86a3dbb6ac8a,
            0xed07202c71433267a0a000fd1047233a0087145f334eedd,
            0x9b481f8124e3bb8318d89aa089e79789d809410941b44707,
            0x56f1bc5e4058c64c2da940b271a08ccea68cf3bd6b3c2ed1,
            0x8cb8c57bce982eb94ccea7d109546379dd150f6e716a11c5,
            0x9fe8339690b4f0723ea8b93e3e436d3a5160e4393ee3661f,
            0xae7b3358efa061e6078afb7487f2d715ea44d3e2b6792566,
            0xc3fbeee66206004af7749ff2e49d0d550dd10a1e7fa8b9a,
            0xa18252b8c6fdcb0f700ffbdae5f1a4471f9f83708aa7ed38,
            0x6b6b1fa17b2da168536c124c626ae064db2ad011cf45979a,
            0x90981576ddcaca8e745dacd47d05ebb792b3639df54af15b,
            0x4572e5ec2cc9e54e2edaa87461f33716aa422a2145fcd1ad,
            0xe5ad55cbb046fb499909550317303a268228154be3d203cb,
            0x5275b5570fca59641d9920ddcc7ff76bd3c6191cfe7f0ebd,
            0xec602fbf1b1196ec3c664138c480c8108bfb94b34652fbb4,
            0x4b040a4ee4259950ccbd5d15b014719610b0679acb248daa,
            0x38101f37af7ee242e0c33f7d6fe129cf17f1630bd7a816ec,
            0x6b226195d8c4b5cd04c11e9382308827e229d548504ce4f6]
        else
          carlitzDigits%[
            0x79f9e24d3bbe31816b93cce9f597845627bdf172f6a31e6c,
            0xedc20417cc403b3967ce0c205eb8d6e0b627578ac0a22255,
            0xf90e1e5ac41bd92c503b64193155731708b25793291749e1,
            0xf2078bdeaaace8a6850bf71aff2e03a6c322d8fea04138e6,
            0x373da12a59a0f0858e8fbe0ec2a4890fe8a9c0485c0a7c7b,
            0xb38876ac3e4c3a6671ddf866b50905b6f27c58630c80e799,
            0xde285e4cf8f64c3f89c08b1550d8f680f6d96276abae884c,
            0xaea6c10b746179d918f0758f076b1f684994d5d3a69656fc,
            0xac3d377e17ed91b78f29e177b3f486b9491db6b67cd0638c,
            0x81e4e618d7c5124e4ba45659104f8cd9e877a1f489775681,
            0x5733bfd8b4952fd224b552a36602a36609ddafad331c9727,
            0x7f55214106ed24ad58e445dccd4b32677f0ea7d92009e702,
            0x70dde5fd35c13a99b4f0ad8e7ea5ecf65a50f2569e9c26d1,
            0x9be7589a66257136162ad6651dd1c945d6e455e3ba786564,
            0x8c30af50456f8d9b74943c39c690c9676243f59c377f2a91,
            0xa0ce502239f03511411399da837169347779506c9c9fc0b8,
            0x506b7e1cb8560a3f05c2f399a1ca040513e323022917913e,
            0x9cbf2538befb0cedf60d28754ce9886fb9bb358ab7c4746f,
            0x41a675b17a793178a69e26615d7fadc31d78bf0065fe05b,
            0x8643de36a7b998375f25535b19570ee8e2ea54cf59e3f7a8]))))

private def forward4v4 (k : ℕ) : ℕ :=
  (if k < 18432 then
    (if k < 17408 then
      (if k < 16896 then
        (if k < 16640 then
          carlitzDigits%[
            0x559dba86982976a9a5c2507cbdbd14c10493b412b4639e8b,
            0x2c0da238001fce6a8d6aadf91d0032317f816946bd5751bf,
            0x1d7036a69a28a54a8c1fdc50f500fbbf56d2eb591f232583,
            0xb8431f9e6a2d69699695d3c9568979b437076117d391d78f,
            0xe9ee09cd084c4cdcf64ac38438da95f3d9068316df627aab,
            0x596fa362099855cba626579361e2acd962a379ee979bdc75,
            0x9f1d8cd75f5430f97a016e46b3992a23e9319625d53adb6,
            0xe7d93bf486b67c773eaf39314f0b8fab6a0a92ef07af14b0,
            0xb9251d8f720f5bb41b2ec64a7d8f1818f45eca60857fe9ab,
            0x95a83a016fffa5bb2429e34278ddedfd2e320d7fe35c02d7,
            0xec16c993b3e32132013519bf783a9f97703f5e974968611c,
            0x332383a9433d9e4a2d29b6672a351efb2603ae43335031b1,
            0xddf7c7a97a0c8502f222202bce568d114be6d137e31eddc7,
            0x3aca1aa046513329e2153cdd68a105cf4ff1a5f65a537fe2,
            0xb93e72adfeb7192a5d6c95c8945f2cf8a5ea1acfe5a58f24,
            0xd6dabc08637480108d50014dfa5f9b2fab4eea7a60b2358f,
            0x5a057c43bce87d67eb725610ead5f95ae9743cac167f25ef,
            0xf5b5cf2d664c3d8395efefb090e63071fde7bd35aefa4631,
            0xe8a7be61a5d2f63a503259e0e2da1b6e72b36613dd998f0f,
            0x58eb858610d335e204a8da400a237000146a59cf662d8834]
        else
          carlitzDigits%[
            0xf30cf7a5f1dfa541ddb2a087f94b9de772df5848fcd704b0,
            0x187be2e581a470f9f04ce75d884f1c0f23e19c0757250d5b,
            0xa775b2ad9d376b7530c9a5fc3241753c365c2a420f9504f2,
            0x332009ce768d5194176ed134b372bd20be2e9160337f09aa,
            0x55a8d820abbba1b32c2163537aee919bd0973035af419aec,
            0x95bc3ac57f56b852915439730b2279aa4e4522f201a2f28a,
            0xf40e222e0033003111de33a821a9f7e2f40aff5191f810e1,
            0x9dec5f9e43c2769f0769cabc1f852eb4a5a50dbcc4c89259,
            0x15764562f3d4581fec79261ddd205dccfff6d4e0b87c6634,
            0x8a9796de3671242627df16af90af0518f01971290181476d,
            0x25695b6faac313789f0025d18d6775eb0ec7a0d28de3e68b,
            0xfc0c1c48fcfeb358770e1730689994e2321eee79b3092b03,
            0xe9cd77dc1b22875ef0e225ab074d1f258db75d98d540b148,
            0x8b557905771b5188f7571fcece8674552cc5f5cafa2b5d92,
            0xfdda58e5aa0997d740adc44a36a14104773ebf66ac261c23,
            0x39ef6263c603caf7f97ee925810f6d1a51251c2cd41f5bc3,
            0x669d0a87d16072dff403dbf3f119010319e10b8678138136,
            0xbfd94bf46a51c5b87ab53105be2c6de472cca366e1dcd87b,
            0x7b3299518bb2a8e5958dd0ab704d3e38b81e7987e2b3c6f3,
            0xcb186101d9fac5b1e4031f1783f08ba7e2a434539150e6ce])
      else
        (if k < 17152 then
          carlitzDigits%[
            0x4ee98c6d4136c497d91ea9dbb4f30616fb3c4b840b4eebb9,
            0xc668424cc0f644e1987c9ad573598e8206fc55bcc4b33c77,
            0xc6c841d67c3c8962ffaabb3ad064b17529a615bfa6ee561e,
            0x99f95c7a63e57a0e905bd07511f1eb4592e49d3c2bc74c2a,
            0xdeac3469733f16ba42d3e4b6743eb43b921a952eee5d18d5,
            0x3d0f6ba256e0eb3a6125d9ab78129f666bdd6a699095df2b,
            0x6f4d0e38d81eb7a47ef4be3d3a850a3b0fac5e9cd2b32077,
            0xfdf1afa5ad3a0b6fc3e343a916553d17503ae68d566bb729,
            0x279620ae004dbfb6d32b59fd02e1c7bc4b1796ea3c6b5aea,
            0xf32d6c6bc335a9af3c18bd20c71b3a708e99ac28803fc410,
            0x77fdfe44bfdd394a90443b7ee539a5c7149f958c575e574f,
            0x3f859a30f00e7143f339f50face5bbfa6c2d869f6292dc34,
            0x5f8a7b7b2b574710d36de029118338cef35989c76c9f666,
            0xac89363e1d6d8473dca146e3dcdc768429673cf1685f4432,
            0xce93b91669fc3c3c1739d36218201c06c028514b63d283ca,
            0xed46cb327500acfd36ab76835742c1222955eff2c3a37e6c,
            0x8dc2d5aaef3ae17ed342eff1991c7289fee6a4892609e102,
            0x7dc637ca986541d17acdb1f434e3787a4560cc3c22a95e9d,
            0x197e5d5d8faaa3997b74063e7d671d98ff5ea5585b0fabd3,
            0x11589d0021dc727c8b86741d57732aa0a5999a28de4c78f7]
        else
          carlitzDigits%[
            0xf854e115ecdf9f40bdb0609c377c01f7ecfe64613c848c45,
            0xe9900900566f9b48272e0db85d805811abe65a88dab5827a,
            0xbb829343d3173735acc91dfd85ac1ae55d56fc5a5ca5a289,
            0x9fd7509a3825cf14aa6fa9b8226ba06f84b031fd7246c751,
            0xc85862c1de44a44d277e0deda795b36d9dd54ab174cdadf4,
            0x3ac1643e05204cbcaaa84ebe2eb832b7dc7e0758a2f7b1a4,
            0xd2527153a6c8ac5e49036ce29f3b4ee7861a26f022bf186f,
            0x8d6b5e904c7e29e7a610884e3d9d6a8564ce8f6b5fa7a486,
            0x40c8ee7b9de6871c427e79ad2241bc01bc6cc28494b505a6,
            0x4db337577552fce196890603b2f589adea260557c154c6c6,
            0xac0649b0558cede937a374bd31be0c9140333fd65bea4e0f,
            0x8d04c1bbc71810453136ced9db4492783f112f6631112933,
            0xecee259abc74c9f26b5392c85367b773d27be205f1baf8b4,
            0x80ad6e7ca5e8f4a2dd034bf046fb652b0e39d78abea9a597,
            0xddfbace6e71d527c59af2245b1fea792affe4e42a4010ef,
            0x25315190f8659fc9528319136660326f55c55843f4e8425,
            0xf9501d007e6f6a53c51af361a03e6f4dc56bcb13f99c6c29,
            0x668ac9536303f71c0339c21c66bddcc55b3ef08d6a2bcfb8,
            0x5eb4d2423b95c90f7658130d57014e72d88a3fbb6eca5860,
            0xf63d42ab9e86d749c14d118b9fb0bb278ecb8c8cf67d2895]))
    else
      (if k < 17920 then
        (if k < 17664 then
          carlitzDigits%[
            0xacf042005144cd3369776e16206ab996e2361311624d645,
            0x1d91e6cd09f5830e17a32e6a1a247199f8e6b5890409c102,
            0x3d19c6757eb2ec7e00d7c5c005c51a3665288ca827e15423,
            0x778280d91aa38a080856e8dbe0ac05c04fef5c71a95e8ba9,
            0x51afe64ed74adcd1d6fae0e47de25f82479e3e27b198275f,
            0xdc96a891b81736dda50a51f145a6e46205d5b7f2b3a3928b,
            0x340d91b0e70e1059310df737a89594fa322d669ea2d718bf,
            0x8e97b9698e844c135cedfdb487041fb66a38928c79a9e898,
            0x79749d7773ff58b41d2ecaa8444b6f941b471cd3281a8019,
            0x46c339f7681fb7fb00d000b1bdf6d7ab5a0e8506ffdd3bd5,
            0xa32c57e6ea419274f178f9053e4e13e012d198cf0dd8e494,
            0x38339cd87ddf4baf86e2fa69b221e032dba51e8e521b2127,
            0xfd35c62d7223555d4cb2dd0af6a0fcfe9e317a9274f5f209,
            0x66d6a2e820c1fd11ae65add82aab87e74ba11ed52c156346,
            0x8073f356fd653a0e1bd7aabee97a66b2396d63c10bcf53f1,
            0xabd446173fa239befaacee942eec3286c61c309ef57b1270,
            0xb5fa896ed6b2dfdcae04a4450e735eb7a68baed33216c73c,
            0x30621482dc68e9ca041f4c51b3f67652c301c0ff7b4fed75,
            0x852f65e3cad62ae171841b5107b9cb0bd278229b54881f1c,
            0x78c985a2108288417fcdae8ae3ba6b322ef18cf8eaf31189]
        else
          carlitzDigits%[
            0xadbc4ac547dec94390563b712b263926915c9d5b4ef0618d,
            0x9200fc44bce6b31c778617b0699aeb24cd85b0cf0ee142d3,
            0x3909ee552ba3a65ca0f70581fef6ec539fe3793e908c3af3,
            0x1d22556415d9966c509e5b4f2785a9b8171faf704f5eafc1,
            0x19701d31218189477d129534961f2878a6199d28ddc4ffe6,
            0xe31cd785d3dfe14910433b7d6dbeb4d704bfb5ae571a5f82,
            0xce1e60a40527413593d413a461be892c09afc71be1a31057,
            0x9d0c5e5e4320575b436dc2b417053fb696d96b4261f5d815,
            0x8ee7e1b59270ed359e0468dbc0091bfe710e9dec200037c,
            0x400400191bd0a36529416d93672aca136cf068fb08d055cf,
            0x8d480b2fb15b244151f3b824c68de23add64053cce3f6dac,
            0x2a43826740a171edf265213e04835457b346edc9b4783de1,
            0xc6d4a1efb2c6f49636df29d1b4ce78217d9ebdcd262b57ac,
            0xaf9d30f6c4fc364140c477dc9ea2e822142b316f7361f57f,
            0xac095c43a3699c975663fbd64ae061863b5307bdc6f4c986,
            0x4fe18e7fbebb3b8a97c434408cc5768dfa0a485c84fff6b8,
            0xdc6a73e423a7160d3da46954945f2f2f458e30d80e805811,
            0xd0bd6515b8ca602a0170441bb3267d8f0fda702a1b458a2,
            0xc601e37209f5ace95d944b40479b576deab4e61edd826800,
            0x96fc56a9b69899755d32b774d3db03f0f6997c293e4f38f1])
      else
        (if k < 18176 then
          carlitzDigits%[
            0xf788feacbe4d3a69ed82c0e84494e6420795b2e9699424dc,
            0x78a30821542dc8ac80e401b4459bb766750f07da601de72a,
            0x73998b75e9a60257c2dc41d7bc166990778ca9e1fa52ef47,
            0xa54b25a13653d230f027153d5b6143fa439b218952ae3a20,
            0x32b5075b155f747a8797343fd697c9696263f5dc18f7f580,
            0x7623fdf972fea3059fda2453bb6319a98a42abe5938ddc49,
            0x498949b45707af344fd6af41187362f7de1ad7f1c0fafce4,
            0x46dbb1f19698bc2a8dd1dfcc1aa724f3c18bc5ef558fb0c6,
            0xfbc998b6667d724af0d31b03271dbd493efd1b8f26a1e1f7,
            0x8514ccf88227d98bdc1c41293db2372292077515328f2171,
            0xcdf68a50830540fc88c80a4de45fa7d60cbda751dae542cc,
            0x1483fb9c3357da34a5d7cb2bd0a388360b9e6ff8b0f1fcf2,
            0x45ffdfb94581fa183108a67e2461597d554eec65d1dab84a,
            0xb55105700ff1a30a0252fb8ae60e2de01fafe1b4d2d6e4b1,
            0x8f9f354f716c8b1d793a4f65220ee05b3c92a83eaf5f9ad0,
            0x6c1bc98854ecef25d21abff4d4adc60d1d0b876f3a9884fb,
            0x98ecc87d54958ee80c6e79b8b58a3a256fae18185f4c9788,
            0x9144f6cf13bd56617c343c070e2f0de195f76d1eaecc466f,
            0x9b1b59e554db177452ae52ad1441e272008b46759d544ba4,
            0xd1b87aa1eeabe093aea960437f312224b9d922a9b981b76c]
        else
          carlitzDigits%[
            0x5dafaae3468acbe0e9d0c867828b6a947e39438b9b51cc98,
            0x482b621c805602e1147ee259824b7c07e3c614c8460a2505,
            0xf4d1a5e5b6a6fc561157e6c09be62672d989f5e6b7bc748d,
            0x31de0c5f63af78ae951bd364b7d29720ea2ea07a5148cffd,
            0xd90b0c4703439cc35652e1b47d26360a988760153ec9b9fc,
            0x3c636978761caac2879414d104e666242559f555ceed66ae,
            0x1c47d1ebe7b898662173ce9bdbcb0bc70c7df53f85180f21,
            0xa0f6e5ab397083fad71d6a555b2da7e5ea47927813413d72,
            0xb2a10a36a17cfda6bf0b8f97ce347cca3dfbb24c7527d153,
            0xe455dcbaa2b99fb750541bb9886c649e34d318bdf6f4a986,
            0x81c21238c675ca17fcfee21617e8403dc56a365da0fdb926,
            0xe356215786c055c5ba35a147047bdc86a2dbaaf33aef5ccf,
            0x6afb1199cfa88eec5934f49e3b2d6d907ee492fffeee416,
            0x6e8623de56a768251425ff14ef95b4df2f464e3d879810f,
            0x44efd9cea865c40fe76bc9c62f3ec23b721f1525ddcbfff8,
            0x1a9b2488279409d884a01280a8453f4171935c132460bdf6,
            0xeaf63499ad5c4b79874dc8c7d773a176591378e29eeebecc,
            0xc0848d4fe4243953ae9e99527a3be5c937fe29020c55034c,
            0x52dccab3647775f12fa4ae45cd9058bdf514fe3cedc794a3,
            0x6fbdd74ab57932b60a57bbbec9a4870fffb8ce6a7c2a3c3b])))
  else
    (if k < 19456 then
      (if k < 18944 then
        (if k < 18688 then
          carlitzDigits%[
            0x3f156f968c515e5bad0641edbc1f17a7f05e5c9cbd7f8eb8,
            0xc6bcd94df466b3fc7c0d39de1c689fc0811b7e700de22ad,
            0xf9b6972bda868416dceafdba497f83422b9811c36bd7cc69,
            0xf51785e914c394083c568747df945a8cf17672c3f438e21d,
            0x82c8078114dd427eebd5b0badda0d70758a140594d0b5e79,
            0x6a4fc521ca8fd3ef69cfc85782eb6a5a5da504f355a051f3,
            0x72fd3487ad60b2de7400e37d8004e238df94a76d2149ed82,
            0x6519b675925555b144cdcdf4f4e2f8797deebd21c19298e8,
            0xb5950407e31e795986f5fe3aed6e23e003afef96ce92a4f1,
            0xf1fbd4e614fbcdb16d01cb186cf39d88b08070bc394c346,
            0x651ddb8493dd614601fd183280216f3471795d774ea86d1c,
            0x2b23b021a42c4079914eeca99fa0b8306bafa19b2cd078b1,
            0x4e1048666ea06c5b22d001cfbc526918770ca8e2859410dc,
            0xfbfd98495f8302f469ae25bc7a6313ef63b1d832a1d82874,
            0x161342979ee4e20dabf656fd11736ea026e21cdfc51ace5a,
            0x2c99488c80ad47afda0eafdba5f32416db3c0b5bfaf10d6e,
            0x6bc73856b4c275c7fa30ba9d33cd8bca0c423b401937a97e,
            0xef5932f492d914a9e7f20b8b294d432409dc5548dda0a088,
            0x37540106f71c509fe5793272b5fe8491cd4cb2a674f305e2,
            0x4d304cd18249aa573b5693bc9b84fb4f0421b9589d087e7f]
        else
          carlitzDigits%[
            0xe8eac0691aee732e9fec240dc8dffe2d7b4b4aab9111d704,
            0xbf12b0a8253f8f520f1b6bea91209dd0206202806afb46e7,
            0x33c9e3d53c3f496541cb47f9ad764b514c9edfc0d790b4fb,
            0x4b266153f3bc2939961c57a7bef29d697c2ebe4c674063c,
            0x4a831b972cec7d1c95b1d0721dffafb9a96643d77512ae4a,
            0xd546bb324d88ddec37a97481774681aef64c505b8cf1ed6b,
            0xebcc0bc053ef5253b51acbe9d12f6e4fc769eb17b910b330,
            0xd9238601f0049112dd537ec9d590ba9d7f26b8be76edf637,
            0x112a4d5b69a76deac7937b6c87c2e9ec17b7dec8ac2d6226,
            0x82bf16ef362cdf1dd14bf78651c307c0f39976290209c07c,
            0x35797b4f88c3577052f1be2b19925cdb78a74d34262ebdb9,
            0x2a699e09787d82941496e3c9816801c11850b565058f360f,
            0xd3b49b2fc535bb70834642e3220955af2d321c98bb206daf,
            0xb09b0ed058b10ecfb9d98877c1f458ca75fb8d740b545744,
            0xe87680dc1a62950145cdca8a2b651a8ccb59e7a80bb7d300,
            0x211b5389080e56e439d968724ca0f68ac2043be21b82c4e5,
            0xb8d0aace91f2030317b8c965d433a2b65ead191e5d93ac36,
            0xe4e1b5859b5547b14b03d26815673b71aaf71317033f1d8e,
            0xc1d9ecc5bc9ac6bb3930816a33cf8bd653c39c0829ae55b8,
            0xed86ab9c4ce27d0095bff26e59bfef3929ee42c756256825])
      else
        (if k < 19200 then
          carlitzDigits%[
            0xf874e155332e20a66a1dcfe62d0835c6ca9c284174c41840,
            0xa19ab76eaab21fdd2e079ccb7f6ebd8c60fe02386b4cab88,
            0xeaa2e903246c79c33a67b0a0f938e3cfcc23deb85b01ade6,
            0x4b88f8b5a27afb5d62fc35c09a9ad6d369c9b48a78a97d1e,
            0xbcce59eda837f12b8d1ead2ce685d94d475dbfa0b8373401,
            0xc8d48017e72b88af198f28d20ae07a0299148d04c64f7fd2,
            0xeebe1b19f25c155b3b0a4ce8df20d210bfc892554b32ab74,
            0xe8e2ed83279ffe240206c062ccfe88427c88bfe1c61297d6,
            0xdc69d74d0d8ba48955545fcd0e81ca34d00688d8000f38aa,
            0x37a5299b48ec0a9c7ac298948e3c483e6231d5786eb51905,
            0x4f378fd08c155ed8d680b6f6eaa9ba7865e175edcf9d60bf,
            0xb06491c867ff9a962493c09bc7cf578fb4cb04d266db1ca7,
            0x85eb5790581141397f4dbaf45bdba60a071848cc85a810be,
            0xceb9f2f218f58c37bc298d95ea302088857eba426539e9ef,
            0x952b418798e4f30d89f676fd51ac9f1fc035b170bf00ba6e,
            0x1dbf2ac0a0e5073bdf46a565cb0ff9924e3522ca89d3e38b,
            0xf60c200e04738cee08619ae7733af084fad495ed444b3d87,
            0xc5c847d670deb0a68826542306d71c104014c6d4a51851fe,
            0x8bb978838016bf25aa0da4499988f7c4abe6d206b5b21588,
            0x6deac424938550cecea48658b266f08b17929e3ef12c2637]
        else
          carlitzDigits%[
            0x77e1fe7f86334a9b96c63642acc136012513f7f5cbad65bf,
            0xba64ad8e9f72a5205bfc4d4cdc6c33e97c017f4691990a23,
            0xa9ee679a33ed76c10789cb7c5a41a53fcabbd380f5f0f008,
            0xce55f374eff8629ae1733612bd3ea319025d9d8e2aa0a1f5,
            0x51bdd46a168341407ff34efd56b2e90a0999028e20a807a,
            0xccba88ca7c08bee2b9d4684d82df6aa5645b744dccdd6f4c,
            0x2f839a21f02c7163f3792afe13036c57c3579ceb56a3fa56,
            0x49d8eff726b03c7bb35822df158d3aa57e46ba7293543d7e,
            0xf43987c7349fd553a6e1b198922ae02a843a40659175d547,
            0xec71beb26693e863bf16493d2c69d4955c50e9ba156e6eb3,
            0x6831c1ddcf4fd86b0d8700f002246b428994aee2a983a4e4,
            0x78d3195076cf136b376b0dfa5d0fc1ae988a80d16ebca468,
            0xf79a537256137d3d1087e5608de60a73656a8c27be5e674f,
            0xaddb34d03cb1c610c8676ddfaaa4b98eb772543bb9c8b395,
            0x21d204b5128ceeddb2b0e47074e63d8a83f9b6e8a879149d,
            0xb950631fccd3df57c37e9d390f3671acec4864813d448ca7,
            0xc8544d045e6793c8362c3ec43b7efd2ce1aa4710e1cc2889,
            0xed4e26dab387561560ba051bb8926099381e36c9ca628f28,
            0x18945e0443193891656435513bb9a93e961299dc2206dcc9,
            0xff61ac3243b1efa7b0afde4e027bf0b116f29cfeeae211ab]))
    else
      (if k < 19968 then
        (if k < 19712 then
          carlitzDigits%[
            0xa69c5c86bc413e765ebda6b7e82bbf2971435fefc3997f0c,
            0x8f02ce64d8a6f1e0f27ec631ca948778150d415eede250d5,
            0x1f2cd21f57215f597d0b3e79a46c5966b241227202f51e01,
            0x19c65cea62c57af271a21e6d4dc166340807f116f3912b6e,
            0x1020119138c13d461526e95c6ebdd13d55237b5d214986fc,
            0xac6249788afd530c9fc8245c757c85480f81a3328a23ea8b,
            0xe40c2fc01bef6d6bcb694dfedd0c32297fb2e1a1ac896203,
            0x7a2af8130f8e6e072010044f7549fb2cb15d244db3ca7c53,
            0x4a62fbec6ec960557cec06afdc4462750085880e01a00a04,
            0x52f768dfca5a6cf0b637077fb38d035cf436b9768c995d5d,
            0xc3ac96e725da0d48ae2047b3dea3d2232157fd0d4e5c6322,
            0x575f4e92d94a7a7fe541377e28017393fcd70c6a775b0da7,
            0xa535b62d9ec4ec9208a8d53e07871eb186f74b1b92863ec2,
            0xa4c12636d97c0e4020c6bb392769a1c707e1ad324bd94c1e,
            0xdec3a8564b605a04dbfd56eb125700e8f5fb5aed79c3b7e8,
            0x125f350214686e255e5ba757eb6bb9d0b2b0da1b0870ede7,
            0xaad4a8ff95908ffc0e47bfdb3946727dff0969d6bc11a732,
            0xf0e5e58d3c4cc9827a22b02a88a000fcde35fa9187721531,
            0x7a660dde6aa70a10504f4453991b770aa8ee67add4ab771,
            0x2819fec2e679ddb7d4ebf8c64f3fd239521d1521d034e406]
        else
          carlitzDigits%[
            0x7df5ea55643e8e84c7d8945904766762d3d418c01dc6c0ca,
            0x708f27d68bc2e5c6da30467cca0393963ccf4adafa5b83a6,
            0xb93e763a1efcece219d9f7dcdc40a93e8ab9538fe44ed347,
            0x23ca28979a3e8a43f8c1048c5803739ca3569cc2283a5ef8,
            0xfb05ec5ac3685294ca8c5c09067738a88d19ab2883b74301,
            0x67edde649ddd7d425db5a08471cc8cf762ff786afc930c7d,
            0xe9e01871748d408f90a101f645142ed94663dd83d414c138,
            0x3f814b446ca2485f7e92b94ab45c79064fb0d99c18a92a81,
            0x974741eb32c7db34922fd15ad3ae5a1b7059444f99204ee4,
            0xdb3f612fd9973eea1259dda205e4478e7c4f0985c4434ce9,
            0xf5b2fad8bb0d30eef60cf7d49aed5ab2ba74c83c0c3ee14a,
            0x538f75e3afa890a230f9fd67bc36d13cb9aab6110389cc02,
            0x26fec9bb6961c3d84b7b52999fa82eef9d5b7c4dc04a9b68,
            0xa39528c9b882cdc7d7c957ff3ee5a876148340d790123898,
            0x37c6579db4c4cacdfa3a99648d3c4e3e6ed3ecbc1939f61c,
            0x998422b5e5a78db3d576b116f8e99e818612b0c6f5cb1483,
            0x381d8d495efdd5acbae699397489a7c2547142a6eaac7e49,
            0x43b31320dd994a29603c84168e3e0dc14b16d0d87b61ed18,
            0x7e7493b90863acf5bdad85ba3a6f9e18785f82b414d63c38,
            0x3e8ed66cb72aaf1131be106d9f94d36f5130f37a3d28be3e])
      else
        (if k < 20224 then
          carlitzDigits%[
            0xcf1a8f8bb4eb2f29d202bfc75c4ad7d32eb7e035f42d115d,
            0x53a164728c8a0ea10cfd9e377a9e96cc367eea39bb3e936c,
            0x98781cb6c6dbdcac67f50b85e736dfd0487cd607cfde8479,
            0xbb37199890209c23c4017f9d2e21b189277ddcb6a8d167e6,
            0x893b72a7fe8b5fd2d05323b7fbd2fbe3068e7c072fde1bd3,
            0x94cc382466448a7b7167f9353e2e132e314ddfb7c32979ff,
            0x2e5ca4350e9fb90e69cfb4db06e7e0de7f7ad2b3558e9a0,
            0x6cfdd5bd56d0fcba1928f63e99a422f53a56325502db1e6c,
            0xe29daab0a070fce6bd8b808670173327a2205139b3cf084a,
            0x5667425f9f691a165b5557bb129369602ae204dff692294b,
            0xf2aaf4ebda63f23a7cc5e277aa2b3b96923c98bc753e19c2,
            0x829ee8a4952607c31e3986774a18ed40c159fa779bdeb0ac,
            0xde84b94f8bb8066bf1d227cb5489b8af5e4afa65ed9ac0db,
            0xcc73f79c3429d5b3a721b17ab3eea42e8c3248e58077e63b,
            0x8a8f1b8f2cdff5fb846fe3ce7aa5610c3cc0889ad91d7655,
            0x550fbba1aa0712f89b402d51856765dcf2a859676688380d,
            0x61011001646dbb4a672b16626a360f5d057fcb3bf96d77cb,
            0x527410aedd34ab728ea8593f4f538f185364e03d7eebe617,
            0xae6b33a12a53e9091e54c43bd96c7fb3bb08e7b8decc43bc,
            0xc187f7def468ca15fb435797132f8a19ebebe6cc340e2c73]
        else
          carlitzDigits%[
            0x2aed4465c13fc483b6767702e9c1bc70bdf0c4e7dd894c63,
            0xc9dc7ac2b1eacd648b77b12b24adb64a7760dc85d6cbfa86,
            0x4a24080ee44a598f49a55725af144f9670b0a795b55a7160,
            0xcd85f4cbda860afbf9b1029df42033bf23119e322dda50f8,
            0xe701b0127bdea379294f4f8f236a8a93ec7869eb2be793a0,
            0x671bdf8b7082a7f6cb5c8d480dd47433db7609fbffb10e7f,
            0xcde44433cc08488180bf394a346ab3e47c3eb1390db6ac7c,
            0xe641b0c59844e1923766aaa2282141fe292014b03b116df2,
            0x4ba0f844b998cfa3bb018bf7c6f45b42f2ea9d642b747544,
            0xac7e4d2d819801f46cfdbceac683b141906b31cd89f65783,
            0x10d73011fcf7bf15acfa423c17bc400cdf08019bf7711af2,
            0x84fed96af6ba26475d3269e09533ccd6824a22d02a46839c,
            0xbba6fb0b0cec48c3679c8b566dd9ca0ea02106bbdb06ade5,
            0xc30fe9a5b25adb7f62b83d0d6b012c479ce084fc18449bb5,
            0x71956b3bcdb5b0af0e2f614f7e7120a4b6c89c8af66c28b7,
            0x4ec98c2d9ec77b710eb306a1ae873227dd5e07a4430e7fbc,
            0x8e62fc223c2bc07491550ba651b76b1fcde40d0c754a1585,
            0x97e83b968b47c79469041667acf0485fb8d3375da14a5971,
            0x4da6f455f9ba4e4758c84c0da9009df97f9d184b2128f665,
            0xaa3a0f45054c43dce8b34477352ede1b4892603f22a78120]))))

private def forward4v5 (k : ℕ) : ℕ :=
  (if k < 22528 then
    (if k < 21504 then
      (if k < 20992 then
        (if k < 20736 then
          carlitzDigits%[
            0x93e8366ce13584982a814ed05d64d5fd0eeba16e6e9a2782,
            0x1e1fded4f9c63c0769b0a96d14272fff44304024effd6aeb,
            0x69b11f24c22a754f3f903b4fe548db2c4dbcdd83ab964cde,
            0x3bf818804411363238228a8a240f9c5efcd27d03ebba8961,
            0x54305131b995786e9fa66a5d69511ee4c2c8548b7b943347,
            0xedc8ca2e7ec0bb7d0eab0692266023f9eee260fe8dbbea1a,
            0x452f502de434403d91c6ec299ea3c7f69434ff2d91381161,
            0x9ed4d1ef5e214d5972c521e545e99a6e65588c44c0589b67,
            0x6d8ab4283d41c510ce67613d9360ce02586b828814adda27,
            0xf2b90743156cfc9d96490783b1cd07dcf7c53e91b4f82d9f,
            0xf66afd6a95716c1133337d834942fddb8ea6a2d979f4092f,
            0xc34452756085462d9de772caa36a03e51c0cf7dd8087381f,
            0xcd8c275ebba8864ade2af83a80641176edc99d6c5d89a0e6,
            0x4488e64c2589f6a92914a45479b32b16924222ff5440c06d,
            0xc62c2dc94063cc83f614e1387f5ebafb8a75e5f00488cd7e,
            0x857a1b4a6ff899081de1203ff9bb9c6fa7cef2a5e10d3fbf,
            0x4e654243c0e8bd666b716e9e9bc81a612f0190474f25495b,
            0x2f7532ac9e48ad8aab971341da28a5ecf2c5a3728eb406a2,
            0x26002337cd7e2786434a77717ff906b6c902f002f1b8ed0d,
            0x9cec59c9a8664c88f67bd9e60f1cc27f7ad2e4be275f0ad1]
        else
          carlitzDigits%[
            0xf2d2f4183cfc3f0ed22cbfaaa7112189ec02662138048fb6,
            0x6e77316126adae8e4ca3bd133cd9c50291d6cd69f54d2d8b,
            0xe456a4ebb91aa32eb02ea432b9fe624318e277312cd34252,
            0x6460a7460d9da7ad3b1c8cd448b376eda9b4b61e7d81ac6f,
            0x1e2fadce40604404e704f1185f7cbabf82b8146bfe1c3857,
            0xb50c7ba7895354532f3745bdb83f1f5e6bad6a5118e4ce2a,
            0x6d4f0c18dc5e3b7b674b177268160d5d0172342007000d11,
            0xa5d5b7ed9e26cd564cacdd360f070fb3b58b2de537bb748e,
            0xb9591d4f738f588c955fdba946496db41f07900c31a52956,
            0x14503e9166c1dd47d5632dd7e5d2cfe36912433f7092a54a,
            0xba7e65420ff0591c90a83aa2a0812e0161137ff54bac66c0,
            0x7c9b36d029cf4d498b2c89d5555cb2c87e516a66bb60b1d0,
            0xdffc33be95a8ba4abc1fbc503b2367f82e1c1ac47419f3d5,
            0x236e292e554d1768b2979c5769b52b07926022df54001f9c,
            0x79cafa64ef19d6f7c225c75a337ef2bb1e70adfabae631a3,
            0x1ef1263fe8bbbe6f87ceb27a10b2d968e3ca3859b4dc8c4,
            0x93d4ed6db5c1f2925bffebb92a1dc5206e4418e70ad304,
            0x1b3cfa3f0230157bdd2bfe385f5faf03488ad7e4b59870d1,
            0x736689576dbf6696296aadf98ae8ca4c50f7021715910f06,
            0x58ffeaeece0a68d0bece9c8c8540a6c7b4a4d8524d155e45])
      else
        (if k < 21248 then
          carlitzDigits%[
            0xde8caca562a683bc6929c9b781ab6ca39e5681079e49c318,
            0x572b521ce056ccc288399a9773d6173d35908fe570ba1a65,
            0x8ad081e7f938c36a43e443a7d82ea1e3119a65c2441593d8,
            0xabf538306771730af2531412993ef2a4a126f8fae04938ee,
            0x3726521dbff75c2ad71d0d2ba74d3adc8c36697732e9a1bc,
            0xbe9e6c839f1378d108f30a2c599cdc7d5beb09b00f26e228,
            0x754b326f20b1883201dbec1b9ec0b9f0681c3f7c11c01091,
            0x9dd4d7ef52c3749d0549cefc935a370b0cea5f2fc3ae9c87,
            0x7fca90d1deb2003bf43115011b19d2836169cdb28ad88385,
            0x41fff70ef5d6bae91a3e656d7795436c724d3581ab89137d,
            0x238f56a1d97ff405cdfa8025f98f9c909e30821b78700100,
            0x131bece59da47edbec08a71d08cf940e33c2abc138cf5e8f,
            0x3b46b2e2aadc4405c02fc6a3b476730f16da421dc72a334,
            0x67aca0f71aff8b8c635e38d300bdc57c4e975ff1ae5f9cbb,
            0x7f825a35afba18305fbd8c6aa5ba2f32ad8a0a0ff1a5a724,
            0x27c15e3c9dad7daeba0c6fc06bc4b806451d37723aa2859b,
            0x9a2cd3b363099e762d525078e602cfd48445fdcf94a7265f,
            0xf3ae131adcf948e97bf2b38a9ea02cfd62d683508e9006f3,
            0x9ba35852b9b4ce1f58784afe24e799def7d2123b35cacb19,
            0xd0c0f630f7b6afa93009fd0246ffd9b94963c3dc46844967]
        else
          carlitzDigits%[
            0x313773d2cc11dedb250751ce8bd9784da38af85d64fc3922,
            0xa35ea15f86d06239d5cc14ac6fa55a1bafd7e36ba9e74edf,
            0x23aee31b336137d9a4b60d0387ee1e62be893be9e9c2c868,
            0x4c94f675fbfa4b5c82fffa5ae5ae0468ccbec0be90c100e6,
            0x47342cd9426e22982a79bbe2c820ec072fb02e7bbc963d43,
            0xf408f9ada95f144451f9b81880756f056b1b6ab11924cec8,
            0x4c8b481cd45633fb7649240e0ee8a8604b3e29b83c79a7e2,
            0xf3190274feb6ac7680dfc5d0323975cfd0c3e776a17c592f,
            0x3e1a13d108b3af095a5447405f9b64e50da5382d61e532ce,
            0x2369f062fb3496ad42b2fe74403c8c3fe2359570eebd1915,
            0x78cbe02939fe3506501dbbfaa331297077f150ec9d9fcf24,
            0xf53f0ed25b5fecaec2879fcb50941a398b54eaef2930237,
            0xb835842dfdbaea6e206884beff86eeb286f14b1770bffab5,
            0x282e3fe06ad16b299215d03ad16e41d547c554d1b81c6724,
            0x88b794de327cdb3dd9b26c75670ea25bb30b170dc385c364,
            0x653ddbc44c2cdea0d650b7489a555b05571b115706e8f919,
            0x63290e4f58f1c4ec98677ddabd4e5dada0b7f92b9d295143,
            0x1f30322699db22adb47eac92c0c69032e6798a0082301fb3,
            0x2fa23066c5dc36bda13db9c4c29265538ec85d45ab37923b,
            0x628579bbe897b76b0196f63c50630480fc6ae9ce09e057af]))
    else
      (if k < 22016 then
        (if k < 21760 then
          carlitzDigits%[
            0x52c1b43df9c7b57e50cdba44d3cdc80d450b345654ea5682,
            0xdc1e6f6a1abba0b050dcc4bdcf884b818cc9b35709614fd3,
            0x22eee19b3c7089faeb5b92d8649bd88a679089db7727f5b8,
            0xc935fd74b7f8d1a38f01e46bf9cc040e4c73b3d676121cf0,
            0x7f19ace2420f9f5b51d2ecb466c139c48f544fb375652ea5,
            0xa60e5da18e6f5a27603fdb9ad0f1ce348778b29a1172d98a,
            0xc20e7c5dbcd484c0183f7daabda2ba146ff3e323a9d876a1,
            0x5028f417103d51617fbcbb161e3f2dc1b7f72916633ddd95,
            0xfee70d522bbfa92f963099fc2246033840877b9feccbf5d,
            0x3849ef82c4e5bb8f182f7d4f4548ced767ce1e87ca25d024,
            0x88f8004fe75b8843fe36e79610e84ef3bef6c21c007ef634,
            0x9d72d0dbe5d8cba286f91d667c36331d7deeb2190b814c13,
            0x24cdb5dd97c4fe920766caa2e602ddb951eee52d502bbba4,
            0xd08dcef486f8b1a29f03c469f9c809f1578ddeacace5bd57,
            0x3c5abe8466cd9bdf5892b834cd27d609571d1f21ec721c8b,
            0x485781100be45138f2a0fe88d755c1433397dbf0fba70e43,
            0x8d9cd54aeefaa4ba58c980ef472043b19cb77faa901ffd2e,
            0x47433ac0886a21cf84184c5f7d8deaa682a143b06931c984,
            0x94c7d7dadeae65d50fc56be9c66fe1338494c8b88aa7d18,
            0xbcc2bbd46c407dc494c81e8183ec6b9e2c5e49a758257425]
        else
          carlitzDigits%[
            0xa89e408223f00110011119eec599e4f204f5b70e525a5c93,
            0x683d1cc17ded7c73e95b90736619b10279d34d62f5221555,
            0x9414dc6f49bda26093f9639d16693d6cb6252aba8744156f,
            0x741a875917a391ef0798ff08cf0a4e6cd8b6c61c9d8773da,
            0xa14a01e5180108c67eea42c53a2d801df8bae06e1c2e7c33,
            0xc03091dd0b2650b414d9327f53bac8a27c55472ca21fbbc6,
            0xe6963911364d554bbb29aa8713fbe486d2cadbd1d8349b78,
            0x89a3ff01088c40034014444742f1945d04364e904a918ec4,
            0x5d4cd50c15099590b76799b54271534562e515e93a6da137,
            0x4973b3f6d9fb0fb0e1e7b2d49b77728151cfb220e5158cd,
            0x3d4b6b2a5660ea391ee3263026a4228e020dbaad091cefaa,
            0x4e4f5e2df8344e1f8d82ac691e234ff78417c8ebfed242b5,
            0x3a15086ce9bbe26c1e0e78734cef8862a269022713bf3ca1,
            0x39061d1151331f08ba5788da20afb65ea8d24c19898d4f36,
            0xd8938556116d451ee5d5e8ba6e99b9758ad804abea1c1057,
            0x44179993778aa9ed186b2b3029a43c7785feb75942f47e3e,
            0xad66a3e803bfd86aa16b111a64c13bd36c43f54385d80ea1,
            0xa3ce6bda2493b83ca2b1810c0141133f2aba138017d1344c,
            0xca5dfb7c6fe960a99d15c8b78074ef049a66e424d9f66d40,
            0x9c7b4d2781a4470ce1c20a95a90e665a330f5705438dc374])
      else
        (if k < 22272 then
          carlitzDigits%[
            0xbaf0645e04304e9ca8a84ab3d1a3ccdaa6a4f0f905b4f2b6,
            0xb476b35722c1ec0ac9a88a0d52e307b7148331c20c5141b3,
            0x3ceed59b53ecb6c2b4172c414a2985ec0e245abc96e8362f,
            0x579ac05be7a671e10784fb5487b2f89d3555050f1ba26e68,
            0x9a2b6027dba95816dfeab4c4d5c0dfc74c2c0943d05264cb,
            0x48918ac9a2572b616fd362311024daa724559141e6ec55b,
            0xdbac647d8c94f726fff06a7c920f022f1f832fc230a8e640,
            0x71c56fcc24aff84433c8a3feed7acb49931f60cae784d4c5,
            0x4ce66d53ebbc1ab1710d89940295c7a7c9bb18872aec6c1,
            0xcb7b1f0725d205e064fb1ee780f08da7ee460d97e6dc09d7,
            0x832e17e3f19ba5c2a634579caffd3038e76071398e35eab7,
            0xa474beb9391d8150131ff45bae46c27c9f3b2f3231203351,
            0xdb2872161fa0ae5a936ee2b220e550741adc734de1ead825,
            0x88e7ed57abb49ab9711dbe686d6c724ca2659e1a27e0258,
            0x424b9e26278210c04e02a514f6e2d9834803c11c5d4a7efb,
            0xe24cd524153c6c8627dd544142c6ea625dd504cbddd140f2,
            0x70ff36a7a9203e016dbf4a32d297e55ed14acdd1f4fac0e4,
            0x3d3dae3da1499388cb82536bedb0cadd985f7649a0425b4f,
            0x2b5a39e690dc9e63c0817c6ea9c689e857bfe970c35cd74d,
            0xe862efb4c4bbc833ffab8c46a406cc4b6c83e81c3339a21c]
        else
          carlitzDigits%[
            0x94d0381f5faaf9aa77e5f40977d680e800c1bdce5fda4b0f,
            0x8704fdfd3f952ff34e59430ec0e7f61ef7db54f2c6533fb7,
            0xc0eb1590d788fe0a1397e34052fdb4461fd8794981e21802,
            0x80416ffa52e51a0f8059f07711f5e6ba891af046f130ed8d,
            0x9def260f57fd123e4b93b036dfd85bf64a53c5bc774a2afb,
            0xd356b713d36be025f3bafcb97fb69011df3203037a4008e2,
            0x20dfa72f8a3097de3e024378c007f39efce8c215eb74abf8,
            0xea9a6172356d7bc13847b4e075e7fa70656c8c2b5c67a338,
            0x21342d068f1ca3797ab406dc5ca3599cf756add84a0d98af,
            0x77a6383d6b906fe4b0ffdeee01bf9f39c509fb08123f6011,
            0xce328dd994976fd24b758d267e08937909e3afcd33dc9859,
            0x1a9ebb49306d8d8a00cfcc5bf76d2fcbe14d7edc0f4def8,
            0x29bf1711610bd3aaee619a3f0f4f05700524658cf2085aa,
            0x30900ebf606f7e8dc15d78d0c0ba7b1db25422e3547bf983,
            0xb5fd2b4b4d5f857b65d2d0b41d272608b88560113336a202,
            0x5119b38fd7bbe98195f2301300626f6471d95eb32120bee7,
            0x4cd548fcd596763ffdc24b10d0d49958296ff29b8a6fbbce,
            0xc99c0f7eeeb9cc687e0a387b7b57e713170268faeae4ce36,
            0x2e2833f12af3eacd71dc17c0be9a876ecab2d1feb240e405,
            0x8ef3d6b6b6a899155dfc94e894a3cd016bf246ff68d415c7])))
  else
    (if k < 23552 then
      (if k < 23040 then
        (if k < 22784 then
          carlitzDigits%[
            0x6d81cabd994f7469a2425f42d441c78bea0669c267c23f7c,
            0xcfe24becd3b6a92443f731a225baa6e45622df01d145d59a,
            0x1583474073117739213e0613df2aafeb491ad4c7c85e8b47,
            0xd2cbcad27eb541f317a0de6acdce585df4d4bbf8664cfbbd,
            0xb181e672d728e995bc41a792f3218a05efb7ae7482ffc190,
            0xbee66c70798cb5e5a61a57f154a6c66225d5f72d421c745c,
            0x99a2ebaa933a217f5341d77fe80191b2389308627f538db6,
            0xa706ca4b6061d1d844b54d057e2dede74a42d27b02e71e0e,
            0xd7d9c00be7067225680c28afe044004044ef3349772ec9d1,
            0xd55f414f99690b16795577bb524c98dfcc35a9708c885d7f,
            0xc38c96a7fa2bb2ae798de8c9c4d7e6120735b12d061cf727,
            0x1f55f0fc2597feeaec68a60d0aef960e37cf54dac6a22455,
            0xf415cc6d69bfa2649e0678637b13e79b178269f9952231ad,
            0x709e8e1943233a09e85527419f98d77bea9828454136f651,
            0xaa55937a3d130f62719df62a53476ac82f73affcb5392e1d,
            0xe04ad12bf663aa36ed7cc13bcf33f165f7da50476cc82391,
            0x9638c2b5c10436f97c4e9fd1795dee8ac6dbdd73d59c1429,
            0x956c569e57ad1e41de34f80679c3e23bc673ca1b1ec72661,
            0x9b0759eb76c75334122ed2251551c145c6e4ac2649f08a7d,
            0x520fe00edbc72bca38a0665173f613aada0ac50e7fd53bc5]
        else
          carlitzDigits%[
            0x3311779df0bfa78d380b6bce1c58577b2fe7e0f19da5ce44,
            0xd93eb231229ee54cd14503ce681b452735eab793978b3e0,
            0xdadf61f832fef4e627ae0b336f09cfae71d0a55950e3ba29,
            0x28963e5787beb24298c3c869e1c83a79b09c009f1082e799,
            0x89cf184f2b6194074712f1345ec059c643b1f6783c803d6f,
            0x3a536519370e28ed942a3393166243aa2a45ea2d701c1722,
            0x9f5ec36ac2bad97ea342d779e80d738bfce4848d66853e1b,
            0xc26f78980b6227dfa4a70d2187ce1e226178840f3e6f6712,
            0x56e0c244dd98077ccabf6e5fada4ba063063442b99e89195,
            0x65dac94489767a289b80921099009647d8cb608d2a38901e,
            0x889c0087382a36a6565db777542ac72af1445ef8d1b752b0,
            0xf47a3ea0392fb68c7ca69e417a7e934c3d4d7cde96190723,
            0xb2096854243e59674c255c25c02c91e632c82365125b3f43,
            0x1a425b644dd925553eec893663770eaf5931812813ec12c4,
            0x63726c95c2e622082b3f4d6f25b53f2c89d442b34aab5139,
            0x89a802ee21b8058cc9a888aa3f901046e79c73798ab5e944,
            0x239386d849dfb496789244f0cf1f5f6fa50bb8d31ed89ca0,
            0x84fc45be75ad3a418f895b7d1cb728d25f68f826919c38fe,
            0xf33989094f0321120662fe8aec0e11a6e722de02adb96966,
            0x943c5129b9a6f0898e7859e10e0bd051576e9fc6d79beb58])
      else
        (if k < 23296 then
          carlitzDigits%[
            0xf75eff038ce35f3bacc6425e22f82ab7987e8f5822f6b2db,
            0x14adea0d1075443799d3a87b160bcfc6844a33d00846a39c,
            0xfb790ab4ea3be56c1d86ff625cffa8428069462fde4ea75b,
            0xadf334212753f2ee119ad3e8f6ca341f2c517dd5ea15bbcf,
            0x316210753b231e025353f5b654e0558654cf388599b8771f,
            0x6153d319d70fe8ed760bf7d7126a4ba2aa54e81e0c7ae987,
            0xa2148f775a81a0d450141bcc716de3eadc28f79580b80061,
            0xbe0a305298f4e0f205204e2f19b522d5e4b78f93d776b51b,
            0x7f260ecfcc84767528857915e394f4ddaf495f83a4d7fd6,
            0xb951ee92c6e85594c4422795f236982bc20bd50c723b2019,
            0xf98ae2a821fc050fb22e7fb16926bd9972235a08f8570743,
            0x9f9cda84f166453f9bc157f6e916811c19d10be678dda2aa,
            0xf8a18505f73aff6e2c2e1c330e130d9a73e8a1297fe3e429,
            0xc897fe124335392d861df458d9aa6ba2932a16833cb86294,
            0x83df172f359f41faec5b9fa682079849cffa6eef25900f4f,
            0x1a71255cf325a0bd14cb32709da55443f9964ffbbbb18d04,
            0x4b135f657aa597143f964838d684b4587362ed81b447059f,
            0xb552b6e3919a922eedd59fc42d1f4b8274e0af32acd44251,
            0xece7b6561dbd878f3b588419b9288c795c9d86681d6c4ac4,
            0xd3749f1825e2058064353d7bc7884356732d3741b04724e1]
        else
          carlitzDigits%[
            0x5985a2b6dd29fcae364d77635402c7dbeaa66a06084aec87,
            0xa814b331a20c9f622f7b961b6ace878c14e28c0177fa16e5,
            0x920f0058f308d70a7de43fa7182f21e0291414dfa72e55ad,
            0x71e616a0bc5a9ca0fd2ec160937ccdc5dd7b23475d437cc,
            0x29617253ff64928d4a4b658776f129a4a2a7f4542f311a0d,
            0x288f40a2fd11bcd6d4bcb29920f62eae584d0c8fbd598b84,
            0x461360ab0539b8b260d9e7ef892f1dcf205202e06a35657b,
            0x74b12d24a15473b317506acf1d492b2f4dbadd8f49af88a9,
            0xb7170156f7bc535b8af1e189d2087c4cbcf684e0187fa25b,
            0x2446db9c089f9579de950c31c08bc578438196bc1d247cb,
            0x9aaa24e826840bf886a0168d575ec12c0b49abb28323fee4,
            0x8cd2f69d29550b2d07e62e281aabe826cb8a6fd0b000e710,
            0x71010644fbb6a676bc993d5d0d8f0aa05d14fcd5c51a91e5,
            0x458ee4931e37830c6a5e2cbc68631c217c2d39b762d0ff6d,
            0xb825803a1b82964143340979ae91d16559b2c27e6d2c9e36,
            0x5f07afb071e4a536ccdc82766428a77935e3d42b2c10af88,
            0x2e0bade71fa12fcf4e22a5110cd02731559d077e61a42859,
            0xeeb2c123717d33e19a4770e1020b15aa36e82b2eec6cc336,
            0x21282d08ad00e7393a3486545db37aab3139478b9ea95976,
            0xf411a2925efca4bd26f6d8fc0d78aeb7a6da1cafd46becb8]))
    else
      (if k < 24064 then
        (if k < 23808 then
          carlitzDigits%[
            0xe622ddf98e1f5acb878614decaf9fac5a09afd82d743506c,
            0xb1c2b79fab505a39a5cc2c241eb45b19add5c36fe96b91c6,
            0x9c07ac49a06651d77adcb1d634c3783a9a9173daf504f1e7,
            0x30a696ca9c8efb93334923b356da3f6038321cd52263aa0,
            0x33b6789deac42acc3a7f5def065350e052e2d4de48e2d5aa,
            0x8f980e8f60aa87a3da16afe82d1435c8e8806c01344498c8,
            0xa08a94596cddf58efaa35d12fcd927235592c961fd45ad9a,
            0xe665d88d47bf9e64fc333c09c0549115d457ee51bcb2629e,
            0x1778417b33e7dbc873d61f428f9ed76aeaba2865417629a0,
            0x15b344d79269151645acd0481f672288bb76e7f60b57d2c0,
            0x64dfd802671088d808e10a239783409cde2801671688d4ea,
            0xd8ce541b6c594a6d85640ea45bbfe92ec9b4092c7db38e76,
            0xa1259e0dcbd5a6b0a888157ffcb4e8d47c3cbe8d25eb5012,
            0xce61f38bd6061224780e08ade0400dbf5f115e33add96876,
            0x961c5329bdab0f927015233bf9aa7712147cf9e2159f6f51,
            0x2dd54a167fa0b9b1eb12cddbc373e965b3dad847ecc920ee,
            0x50c759eb77b9de90ac9e5b48f06d6fabc48bc853ff65afda,
            0xe37e02baf1e8d2ca65a28f2a18a120fc22d4035f9f2e25bc,
            0x763c83b1cc7226c641ca7860c1da495b56d9137737503414,
            0x2edec72c95b6c929fd7a95e495e3cf8164e3f8dc27398a1c]
        else
          carlitzDigits%[
            0x31c1723d214e046fb3ee7c02f7c180891a0389cc67de3b20,
            0x875afd1d3e556a37c5d22c101edbc726958a8fd17045239b,
            0xfa6e189ac7879e14ed421eeb1b93269ad819f6c5ca7a8f1b,
            0x90734fda70a55fcbabd1a0f7f0f405314e0d199522953b46,
            0x307500db1a611d8654dddaaa0b471ac8c3941633f1232629,
            0x116d3364eea59bbf0b0f0df00d2475bb0e67a316e26b3570,
            0x9bfae4958d44851e1b82b08927edb58a70debd7915b6e87c,
            0x6e4130c49b3b276dac381c1fc048912eedb99d80ba306fa2,
            0x5e80d2bd026bb9b1ef252db20a7fe0d485c6fc06e9b391e3,
            0x653accc48245eccfb6a7065fb371e2a53a2ee54601e8c7be,
            0xaf864eb1429ec3c48bd80c4df55f85d62cbde78e2b5aa41b,
            0xb92c81864763eb12c79beb6390378d7e012001046d7569fb,
            0x6c6eac9bab6467d3295016cfdd48ab2c7534ac92aa944edc,
            0x1bfc580c9b08899b7770198d420142344007ce2e8de2ad79,
            0x1c034df7801a37f000bf386fcdb4af2faaa98448dc0afc7a,
            0xcbb08c94486cfff5aefae382e3433ff08efae8d315c9748,
            0xbf8aa4590cdd3bad66e425dc0d444c1983c4524ccbf592fa,
            0x9864fc8f0821a158ae80996e839c16841c447e754f1b85cb,
            0x8d5375143739d06c149ed834a172b2eea1b270e5f077deb3,
            0xfb9e1a8d2eddd5ffc4e33cd7c50c2e5eafc7ee940777ca80])
      else
        (if k < 24320 then
          carlitzDigits%[
            0x2bc54637e14384782f0145e3cb83f8da9aa48b1f1a78c567,
            0x9bd4f504ae661b1d2786d3d9e145f27aff0ae151ad01b712,
            0xd0c7e5c93481381980b64503b8d66011389e37cab5a470b3,
            0x4622e3ec2ac9e855fced05d01abbf92bb6386067d170ce9d,
            0xdbc7e9fec80a79d09ccebc8cc59f5778527375fd370f2a71,
            0xa2ce5420c17dc40c2fc9446e339808799be288ff1db8c967,
            0x83d4c68c4977c52e9be1891754d054b1b2a6ee89b281fe12,
            0x43206a06202dd140504464e7cad2841804744e1fd32ebda8,
            0x87156105331bd98877561cb10879ef0b9a781da32afb990b,
            0x74ead9c4a85982f76a547fb940b31520d17b73ed17b06b0f,
            0x588da0a422a403b37897eaf86c34b740eb9069de87fbf186,
            0xb2168299415dcd8e8aa3659a8dc826215790e965bdc97283,
            0x59cc97dfd4b8f86a225980dc7379f74df04fa662a0745b11,
            0x58e6de6261d57f2dc21d77235f5d70f42587c916839113e6,
            0x613110933ac31d4255aa3645d1149e6fc6241d53ff233a29,
            0x1f4f2f20aee51b3f830e1dd33ae21a515db307d73be882ea,
            0x34cf885ed4d28c18098e77b8a98e666dd718e9f5bc8f840e,
            0xb45944f472dc94a2d464eca60ed90c0e78a8b7aa38256ba3,
            0xe703a121ed5266e5518c50af3045be30b80e4e7b8d4a7318,
            0xa0c6e79cd4f68c29770b0d07a6f1d9a54d3f8b64f075a484]
        else
          carlitzDigits%[
            0x7a89e4aeda21f2b5e57ad11b70728f9fb42ed4a4b50f9cc6,
            0xc89654ea6dbb0f890eafbe4b3a650fbb049fc87bff94b438,
            0xd780db474fdf8ea4e8331409314f73212a8e13ef8bee0c13,
            0x86e36252ddb406c029c6af564fb7789a355bcb7487562fc8,
            0x19647259ff58d475c774d3f8197cfebf01c3929ce54a8efa,
            0x6a99c48ef821b6bd288b4ae1e487a6afc24e39421ec2c7f4,
            0x1ef3d6abe9383e456d374ab2d3949a982ed193674912a934,
            0xedf937b491c8b28a9b977341140b39ab8a0b52efe58ed0f4,
            0xbd2d1587f21e5987674838ef40c554056c65b3ca7629251e,
            0xcc8aa604f33d6a3c214dd3804b8a537bda4ca5242db41d9,
            0x726df564362c2aaee82ccbb629283d3f516f1e8cd15f58d2,
            0xc0be76e2a9aa4f998e8c5824f6be392d699d81ff6c928434,
            0xb6c1c9c560cc3083aa21902cbf406f3e5230e29e076d1501,
            0x7c66013c53637d9cbf5692e0347e1eb87b85645bd34b655,
            0x2a5660fdda2b6e12b3a83041def7c1a976eebcc685aecf32,
            0x18e520742254025ce0e8da27288a3e59a5a2f602d84348e1,
            0xe0d8194e76f3eaccc42626400a7882e01e0d5f5ed11bf726,
            0x52076848206211dffad4b1c6033f17c32f7a18047399fceb,
            0x4a92fa64bbd8cab861363da08a5ac2d341c945919a9d83c7,
            0x41706eb1c6ba60b0ae37437f3b8d835df7497f8917c7ebe0]))))

private def forward4v6 (k : ℕ) : ℕ :=
  (if k < 26624 then
    (if k < 25600 then
      (if k < 25088 then
        (if k < 24832 then
          carlitzDigits%[
            0xe9a6c2f3e5e38d30aef0460dae5f335e13ad99b78729fa84,
            0x8412d115e644240559b58a3f528079b1e8abf1938ca94043,
            0x3feed39b5f0e8f06c39bc3589c9a2889679689d7951e31cf,
            0x45dae4a20455b4ca3dd28f680fcbe41c0c574a3585d737ca,
            0x296d906a3b131e62539dd62a13989b77c9a40253cf235a29,
            0xd16cb367d62beaa2e834cb85a1cf2ce162d379d61feacd74,
            0xbf3daed71b5cfd08e1fbfab39aa95c4304d73de88e080d0,
            0xbffd23bcb5aaba4eb1e0a7ae5659bd0f8fbb5987667fd717,
            0x27ea206e01cdbc8e5d5a441e3927b210a04ecc8688b19a17,
            0x72d568fbca0bd153cd5273b55a14186ec9b9e26813f1638d,
            0x2195529503ce416401d918633d82145105b3b4ee559a5093,
            0x703d2f499afca240553ccabdd38c17c9347f42baeaa25c55,
            0x7f353a05d114b39430b4279646dd9658acf536fe1ced874,
            0xb52d05b00e71a0328c23e669ddc8584cf4f6bbd8660c244c,
            0xe6731df7852f3e1887081f0bf01c2457bb2e67e3c913d4d,
            0x3a736559e8ff970b43879ce90c16779b0c27a60d385c8327,
            0xd7547d043e675debaa6b460acae3961637fcdc3dd77c17e9,
            0x934f02d8fc1969293209a07cfb5ae708f00da6ed39cb687d,
            0x82bf6a6b47c73335022cf2271555ccbadd1ac15c93072bda,
            0x114cf268ff052f4e31e032d1d810fc670243959ce6c209eb]
        else
          carlitzDigits%[
            0xd5d4ba157fa6b9bd092b09ac4f9cf0b30077bd2e5e1a4bed,
            0xa6c0b9f9379d27735f5b7072a6195323bd97496afd2a9544,
            0x9627a009b7189f2adfe4fba66fc3ce3a7a90b3da172535a3,
            0x702616429d9ed8a4f526c9e0827efeb9bb85867a170f615,
            0xaad6e8fcca0859d4dc4263957a36182ac17413f3e96596a4,
            0x11e33278e5658c3f330f7de17c069760c9d02c1aac73a106,
            0x53176112864a245d5906b351205200f51a0ce6dda287181f,
            0x8d53d6e15d7f2be5a4308c0eb142733acd81ddf858c1aa58,
            0x2a743bc8b080df385a364ab1e478334e22f3dbd6a611e017,
            0x86db5687b6f5622eab6875c155cfcfd9687241ff6b5c92d6,
            0xaae0447e26300a946559d1494556e5ead0c41d1fae79a984,
            0x62133116a642ddc6aa307ef4bb1292943ecd6adebad75cbf,
            0x69739688dfb8aecc7b34b096f6dcf66aea11bbcf888eac8,
            0x6c54b78ec80c2ea6490a6ced88c0d4026c6b7db1eadd64be,
            0x8f87b81e6bc25ac0da8aba04c804844ff04b518d77c3abe8,
            0x1c7d29465428eea5d65ab774dcadd63ae1647edad1f35a7d,
            0x5e1c434cc0686fa1c4b78eab725a19a58cf3d5a1528cb40,
            0x2afd91bdd5ab7a4d027e409346319ddc4b24d0bb05671130,
            0xbe2513410993aff5bbad895803abe99497465407b9b3558a,
            0xede5d59ab0cabd511547f39e5abfe939250c7b0321a9873c])
      else
        (if k < 25344 then
          carlitzDigits%[
            0x7511fb9f8833569fca8e8ef45d2cd5c23695d2e8799604de,
            0x78a705de4fd3a5d65a13a01306d8a50051cd035e695db3aa,
            0xd87f64b831ef52c55bcb73f9524fb521f207a2fe68cdca55,
            0xa2ef2ad682bcbb5a1af2c2f414f3eaed11b501f31258c765,
            0xc837fefee61be8f3be50bfb0c1fc07befa348572e35302c9,
            0x15913a9e47a8c9a395d63042bdc114010513b72a3a128368,
            0x17cbd794eb46940639b06d049cf836a176bf11ba4c1d9f2a,
            0x807f14b8dd08eb0a1fd17bcda368576eeac193778ebe069e,
            0x60f8ae087b01480b9451d4151931cccd5df5b2147594e83d,
            0x9687a5fe501e88f97e7a43e53ad161e436a2bc5e915fe6d0,
            0xac1a498b6c629e383121798178469f5771bf5dafc7197cff,
            0x8e5f605a864c42699f3769aabcd1a6b2f3dd6bfc21aff24,
            0x40f8e5b73d2ccb4261ec87b6983e21c0f7f5a9197283feda,
            0xe271ab36577d124be0d13b012719b0b6250376f5fc564050,
            0xc657de9ea6e5dd0fd55c15a99654d8ef4a4e2587ab98135f,
            0x23af56e1068e4be31a572f5fe3fba8a1b852ce3b30309505,
            0x5b11528b6179fa4ee521366e2a217193f8daf3718936777d,
            0x5294116eddd68ab6caac513747d39e1a601886c3dbd6ac5b,
            0xb3f308d880a0bfc5abcda4abb84cb3c0a3eeda86a4b026f4,
            0xb146119d9c94d56f5dd2cabe4aa45127702ff1e3d5f3ed1]
        else
          carlitzDigits%[
            0x7291fed52c6e37d7d2be1a9cf97f0dc38a9cd6c269ebb4a,
            0xa78e9a2ef03288e40074deb5fb92f8b4eaaa5910dd358f7a,
            0xa0659c8dc4c41893e7658aa41fc12e3ca5250cbfbb0e6dc2,
            0x4bc0f88a9a0488db75f0169cfc220dd9dfdc2d5b4b0a7460,
            0xae31d312bdcab2510bbe746d574ba2d1b498982adc6c7cb7,
            0x7fd3ee1a5890f7d2dad4ae5993f748545fb9006ce49f37ac,
            0xde426daa1f3b69abc2e802ec43277ddfe04602c86ac47e99,
            0x404ff4d91f632fdd9ac1f1ec34a778f245e0cd3f5d6fa106,
            0x47c8e0b5e67a735de2fd36bf5c654d8ddf745ce3a879b987,
            0x35fed8ccaa67e40ba7e716df90978d69e118732b03a1432d,
            0xa9b642d0038c41eb98662b0fe7dba05823a1f8f695abd597,
            0x3a3593076261aa0a45aaf281a3f1f532f1b970b68ee858c1,
            0xef731a89976c3f65aea71bb01ab12ebfe0bbae587ba14bc,
            0xffbd907ee7ec734102c4f845219184f84d9f3849612dedbf,
            0x9d8c5809abd5d26fcb6bb1c6dcd85df646b1fc7800c6c5e2,
            0x5e51a76bad9334ef04cfb596df6b4e83cc1c62840167cde,
            0xa8a6bbaeb332d8e4a0771ada734103d31c5284616703c916,
            0x2cc225c2b0e570d127368a02a00251bb2962143fa2ae5e9e,
            0x91f94c4d9f8a83bb7b300ef38cfce70c0a77952e3be24d78,
            0xdc03afd6445e33f808b7b87ecf87d349540cb90290176441]))
    else
      (if k < 26112 then
        (if k < 25856 then
          carlitzDigits%[
            0x55d9ba0e98a977aada04afe7e30ba9296d4364d62deaae0a,
            0xd0ff22d203537d17e1cbfad39a677fdf43aff319136337d,
            0xda94916fdea94c4951f2e78aafba4ecaa4810ff35af7ae0b,
            0xa6d322213b53c9d7ffe902ee74c70856d4c2bbe46677c253,
            0xc250e0f0da14a06d2f87961e915816f6dd472b95b541aeec,
            0x6a85c4b5c1cfc56c2e0947ddad7f3569f3c25b3b8231f504,
            0x9b12e1158644ea26c5f2f2f1a31d128b3efd6abeba197f23,
            0x41eff7991090b03a9128663fdf52af18af8519f366b7d69a,
            0xdff1d0cd008bbf6e5a9a481e21278198475f12b534d6c0d9,
            0xc740ce3087a7de8bd2d23ab5c9f397a1dd150b31c3034269,
            0x5391b69c3f2438b16753d578fcb596b81c618533de2149f2,
            0x62ff3969b6bcdf84aeb79d2b7ca127f3542cb99d1c389f60,
            0x82df11f8de194d2963b403079e2e2de1691694d0b69076e2,
            0xea81ba897e0341131660de88ec0a1c59fcdcb378774ec8c1,
            0xd77f434f9d64f40d87380d61a5ed3f9c8f27cf544e8cd976,
            0x83d8160c1cc47f7630dd7a50d3e5c8fc5ee900a88d17e8b5,
            0x8070e2fb8198895e0301cce7df385f41a5664388e8825e15,
            0x2e88997eb460797da9af15abc98688c7c4cbe61c2529f56,
            0xd469c77af1e45d3cbe3f814b938cc67d489580ca102a39f8,
            0x350ab2247f8d2fde30a6c45c35852f4ca427f95410ff6591]
        else
          carlitzDigits%[
            0x4ae3847805644c3fd12eb9a5780e9f6849c12e29d0155fa3,
            0x6e5d2d0f1e715df7aa507fe4b93290943ac095c544ba2665,
            0xf1369e2bcee9ecc805b7cf002f394fcd484ed664b1d87851,
            0x7b66996091d09f23c201737f17e5c605c8640a0505b40e54,
            0x5a507151f96b4d92f4aac0443ef9c1b572b2f47e335f22d1,
            0xdbf6a6513fe6393d812a198f785a9f5953a319ef8799fc77,
            0x9f5d5326e0b2e754d57b743287a80c41a511de65413f936,
            0x4c3fd4395eff2ce5a7b80b1fa152531aef8199f0953031a2,
            0xbe8112f8c6e032def1fb1183321db10fa670ea1ac58914ee,
            0x6f2ac3a49cbb39321dee68cd6fb6232ab6657dd118f8f59e,
            0x8fa40ef486b54b940b390dae7e98923fff6e4258e0f73e3d,
            0x6d611d89ff7ca5785b4f7422aebe4aad8ea66808bfb7527f,
            0x1b5362e0319cd2226022842a7799fe8c60ac87af382f6b9f,
            0xa1fb2c1e5b2d09688697f3cb568d744b2cf90c6d09667628,
            0xaaad1bab2c8e4858ff0a9704933c7a3e014fd38446754885,
            0xb7367fd38c135ed434b972816646a3aed64c10847d4e0bbc,
            0x466371da27db6375d756eba191bb6b07cdd785eb64942639,
            0xf0b2f5231ee10cd9c50bce782cb948cc5f5cf8490da300a1,
            0xbf871027fd5e477bb2b1996b23cd8638481ff152f3192bee,
            0x11236e57c75a63f0a8ce808cbe7948b465a25a5f715ca6d6])
      else
        (if k < 26368 then
          carlitzDigits%[
            0x5c4da9256db69d983761750c8f5d710df70a53bb8b31e16b,
            0xf3cc3848b4fe8c60097d912764bac8848ac5e4cfa690fa30,
            0x4ac409cee4a8784b0da15f2da7945e9443ccc16b10673b2c,
            0xd01dcfb270755c374c28620d9500ffcc3bf7a30c57a635b0,
            0x2d9226d5567f243a27d134b3d4ef45987091703922b68102,
            0xcf3a8fcb6b1a90cf05af10bd463ee3e208d5ac15bc6d8558,
            0x1babda1c70578a3405d40f4458707351fd66b2890ac7ba9e,
            0xc95866f631a0925af15ba6d89ba226fad909f4e5c87a8b16,
            0x6f68b1b70a7fa86a0c92e3e596d0c735ca0459c1a23edda9,
            0xfdad498b88f80ab47a338376bac291c3dc068916e3248226,
            0x66d9dc0d844f4e68c2409f591a765b9b742755eba791b789,
            0x3e09a009047d42959495db47f075e2fade25198e5cd55abb,
            0x97466ae3d312b79bd3ebe1268c7c032221002df9b6e2d3c,
            0x7e3c9386301ddf73aaa1a6e65cd74512ce4a1b6527753546,
            0x2c715c93a2d7ec6bb71ec92c2e5aa8f3a2f5d4f05973f688,
            0x119b328b03fa410b9de6203c713c8d7fb7eed287e1493772,
            0xbffeb8d735c18d100b9c8835569328b74a83d1c3cc148538,
            0xb781cb456fdd8ea0e5cc0ff75c35a9d68b2950ac998828d1,
            0x82676b128934ad26c60b771f1f25e18d0775252d5be7aa43,
            0x127be0c6da4ad3d1c80367177016146ad60add0e4c5ddcd4]
        else
          carlitzDigits%[
            0xd8c4a037c52bcca7d47eb3289e155332ef7460e26d8224e0,
            0x38db995876df24975892b81136d147339586c949fdb4b678,
            0xd29b0170f988c20a71a2a72ae9bac2c8dc0dfee1a8724b31,
            0xe7a7a0982221fbce1bdac87401f3e6ab8938f066f170327c,
            0x2209f1a2f887084a7fa2965493f813b6de568db6c924d626,
            0x57c3be3a4218c2cb162737a1270621e8f6c052230000ff99,
            0x6e293181276deb4ac728d20de2e5f43af387164a435b31a7,
            0xded3a9e1a915c3304efb5999f090f09fdf23f8bd674bd54b,
            0x745287662fdde2691094dc54a9b295666ea35fcdae247aa4,
            0xb3b58b1a0dfc4bbcf84a9b848be3fb810b7fc7e478753485,
            0x7737ffd0b49d2fc9d782b4f4caadfaf4baf8ca4480cff3b8,
            0xd66a4fa2db2a29bb42cbe4838ffc4b498d444b4cf9c24e95,
            0x210ee65b307091fad8d375c9baa864ed3d5e3c4ed1ecb814,
            0xc6ede2f4fef8424400cef0c71095d4fc6d97c1d2921b201a,
            0x6ccca688f145e6cd33bf566571cb27f96355d71634502e5,
            0xdbcaa62ad9f9f50a5005bbc92bd638ae444d37b6532a5a82,
            0xc41e5ce2fdaa7e83ecbb9e737a1ded4ac165bc8f16e106d3,
            0xb1096e5428dc60a33ba9b33c169f3c835b7af00e11ad38a3,
            0x8027f9dae2ae07e04bafd0aeb0e122e6033ce128d994b66,
            0xd0349cd8225c647ca7482f81e3ed7b9c0c5c49a355da6fdb])))
  else
    (if k < 27648 then
      (if k < 27136 then
        (if k < 26880 then
          carlitzDigits%[
            0xf470f95e4fc0d970ff10e5c58d4f751a1525942c541e58bc,
            0xa06291d967dd9ab624d31f6a782980221bb11ea652ea3ac5,
            0xc9cb1fd0cc140933c1234629df4eaf23966b6a226035dba6,
            0x9609430b3107dd17c6697aeea4c6b6262823c6d69c13789a,
            0xb7c94623978b275221d9eca265e5578c5c4d0981c9bc5717,
            0x98c8202f1aaa73ade46ad3169e6953f2eef463dae3f33903,
            0x31decf49d867efbec4878ecb72943a39cb8b1b50cfe78ed,
            0x4f94236ebea88c4ae26c00b7bfd26e19601e86cf39ef682c,
            0x3f1c110e330ddaac191ecfa84e4b53d2e3ca236557750dce,
            0x5d605d91a0d5cc6ff792163591f3e7a131f2b2fe87194a5d,
            0xa2b654d327e20938812019b33ea21266e5dc766250825f13,
            0x6f3d1f49fafc6c63c97bb27322117cf3e229d997dc126335,
            0x79f277a2128f740511b8e71e27a55ef442dcc34b12673f21,
            0x2f0631df0aafab96eb6b211ff3243dc8bffee358d70dd35f,
            0xe04a6f85c4e63308093f6d6f656ace936f03ef1c30b1250d,
            0xb88e60a201f04518cce08214516ccdc272955ae8f99707a1,
            0xbe589e80f96e4dbf8ac3648a8fe82421539d167e43a40859,
            0xae6d309c97aa9e4ee05d04d5332d77e616a06bbae924c988,
            0x4fd4f08c3809cea8491668b1c07862f38188bea26cf8790c,
            0xb4e6d9dca86a0a107b8a4c0527e9db9544ddb8a0bbbfb310]
        else
          carlitzDigits%[
            0x6855c115103e668ea5ec501146e6e29bc6263206784a0060,
            0x11dbf72baa386e45cd348edd5b4761ffd8294e16f324ef58,
            0x615e8efbe5e9dac85bc473e7abc8462c064c4a6ffc2ee3a8,
            0x6714a140f79052e769882080301bbed0b9ce0bbf06c11c06,
            0x7efad6a4b6a7570ac11d112b9c74d4af5d30eb7a0ea0592f,
            0x78afe0e1e68f8be3f876eb1be7f3a0a93843cc084c566ba0,
            0x665b1e96f94283e41677fadbb341e1f2d81680696f0b4907,
            0x2ef159a44e404d9b6b2b1239d9a8a2ede5d78d5f32cf7e52,
            0xe2e1aa70a1f0ffde33fa9d654bd1468b49790b550715c8b7,
            0xd79f46cf965762eaaa1f992e8f9c4b7e6dc24a9f655c8ed6,
            0xa4c2583a66708a14ed58c16a72908a008310b9de77fa1e1e,
            0xcd265dddffd4d4c0b83cb9c535714173990b3e5213ee30cd,
            0xdc8f4d58641c3923bfefbbb0a1fc52463bb031967a9deec9,
            0xd5d7c4122735f1f2f7a311f0b2fa8ae651a3cfcc8e248645,
            0x4a7b93463d713a261b26b15cdd84bf4f875a3faf865ec8d2,
            0x823a15ca37f8290eee6cc73bde33d365d7da10989d77c546,
            0x3b97b8afb53007df1e02bf9939c9ebc2cc65b38f08188120,
            0xbcfd25bcb948838ac66c48b780ea106ae6098aec6589d0f7,
            0x35aa0497e23e79a5670c3022b15eae91994c83bc16c4c3b5,
            0xc19398b62ab197274125115b9c4c5cde4c31e9780c805d6f])
      else
        (if k < 27392 then
          carlitzDigits%[
            0x76d1f655246e27e02ed1e3291214d3451791da8bf178bcb,
            0x868cca3bd018715ff302cce1df34bd786111cf67f154edb8,
            0x67813b448045f1903a88b17e457b9b495776e815fedae64a,
            0x5550c535cb7a28651c8cc7bbde6c7c3b3c19f7a8feec61bc,
            0x858f3a2f6f925ee0d27321f7fec921d4b0d930a9b64fa8f0,
            0x4c3989cd90c7677552fbbe175f6ad1e4ced822b9f1351edd,
            0x4ca15472ec8ac08290bae6f98b03fdf6e02871148d8eac0c,
            0xe67938b48945e3903546aee2a4fe5841806f46233c77632c,
            0x211c2df794fe9787a349b8eb00cdd40d6c75843619d090f5,
            0x67162cfd423f9f3b511ccf2821b9f735123f756523fe0393,
            0x16313ddf8f4b5868fe00e7c86354a9774fff235202e2fd79,
            0x6be929c797e0ebc4c634d9cdf565cc3a83966768a180f610,
            0x51dfe7f93d630bddcb7c529751d3b21bdcfbff02d234bf99,
            0x2ff63057dfbe017bf6b11a10a53a9d6efeb22ec74c305a9c,
            0xf3cd69ebc8063f48113f296fed6a4e926c7c29e3abef93b0,
            0x50e7b072c569cc284dc18044444ce73bc9662cfaadb3a1e4,
            0x72d325168e422cdd4804802d46aca5c85040fb4599feb2ec,
            0xdb9f63783def4ac5684394e88c7c0946a8c9176bce0687f9,
            0xad373556cbbc28bd953dd658fdaa3a1f305173f7f651fb8f,
            0xb1e298742b0029c43cb9a662f0218c05e35597b0f5732e89]
        else
          carlitzDigits%[
            0xec36c9d36c129ed4d698b6c5624eaba6565d12b70128f519,
            0x7b293dc7bfe01adf2400271408dbfb66ed1bf6f382a91843,
            0x8cd7bde98d77cbf4648c8d76b2c2743bda93f3d5e4bad2a8,
            0xee95b28fdc0e07602a86a0a5d0507373a288208150bcc5ad,
            0xcda8498188c44c4cf70c3509d54f46d87f62efde295f16d1,
            0x24cf5821817f44033e776721de07d39aee246026040afbf9,
            0x66e91609e87cc462997b761aaace65add0a688097ff296f4,
            0x903c7c3e0dadea4031f9a79c6185d2b6e5a18dbf374f7561,
            0x7406875735bfd5af47187f80ce1a6d5b1ed92c4f4923b203,
            0x22fd9b4a2d6dc39fe8e344d736eab1939b6907c9da7af09a,
            0xf95ce3071352605df36afd070f4a716cedc867b9b3359144,
            0xf39238a8b53ec9a482f6fe39ba86f9bce8943fec1086e61c,
            0x704104c4f4a71855f374a286eefacc48840d4ee75bffac35,
            0xc02fef92523519f367a0328d74011c47fce04adf8403e37b,
            0x800800011be32b82389f5e2f007004a6f956a3b6a4df8dd0,
            0xd010bbc56d4eb55fd1ae1f434ac0648d9800c002446b8ca,
            0xa08e99a6772398f42054fcb5bf9a35457150cde5f405f91a,
            0x4d8337409ff6cef665240e272e0d4da451dce54e2e2d478c,
            0x10dc4e0c8708b2a29903c88bc00c7e7db894081f0180d4e5,
            0xef31bd72612d899f7c6b5bc7080cec5f23219758f0f32589]))
    else
      (if k < 28160 then
        (if k < 27904 then
          carlitzDigits%[
            0x5847a13029e415303f51657243a0e87345f73616506a5571,
            0x5bf9570b6a7995763b517416aed1d692b6f924b62699e022,
            0x7d3ad633567d1de1f7bc2b1758c9a02c222402b007511563,
            0x32820aa88240b91a1e72c1079314d28c6177343579d577ce,
            0xa96e63eddc2b7f1291a810419e28301690391169ffb4bb06,
            0x29c34238021c42c8e5a0d0994676e3dd30abdf93ab61a604,
            0x7d130116c64213e53677063a4a8ff9aee89bf1f38c6763df,
            0x78961d6ac265b5d09500ee6e2ca548f766b28b980b210d9d,
            0xf67f83e1ccd225022e42ab9ba62cb186276325315bdc93ad,
            0x61aae644d7769a295bc5569b126f8899e4fa58ef7be3b3a8,
            0x9e802cbdbd273cb6593da98981d76c639fd6823f1038defb,
            0x6ced27b00b0f96ae3ce35a6af22e13ad3caef71981f0d4f0,
            0x17dfa3f9be188d2ad02ae43a8e460d32ad891decd588b0c5,
            0x734e89a6765d5268f09713ced68647ddcbd42bf9464c075c,
            0x484ffe2ee7a5980f5f2d8d4aa546cecb6392563f7cd43dc7,
            0x4beb866afae9b3229ff4243e4038eff348f72df15fa442a2,
            0x745f1ca7fd200f1b0f888c655e34313979b2f0a18e894203,
            0x3af509ace959c3a85a0a707b446f9960911564d9b68276ed,
            0x249e2668fbc049c40fcee84a418f7a2db0347127f3f12a7e,
            0x120013913cccc25deb4b9386991c767e16311d79e34d02f5]
        else
          carlitzDigits%[
            0x7cdde8074442ce7f5eafa6b8263423c8f4805738da3749ce,
            0x2287a810944e33bf76c1248e0febd7a6b4a5770e8191ce32,
            0x23dd9bfdce378d74d0cae5facb8286b9c297c3d0e4b0d294,
            0xa86d3fb06a7168edfd9d03c1b698b908367f6297d490c09d,
            0xc7c3b5b670bc883d7f0daf0ae082e5433312b73e9f5ffad0,
            0xa23855cf2c221eb8b92069a24f80f0bd226bf96e1e9acb65,
            0xa7d09acef1f2cd208bffb1ab25aec98c88fb82336b239356,
            0x9ae09187d4cb788d19b0770f56afbce062e48333f096fadb,
            0x5bf2d8aab844cd1f5e78461c1d23ee5218cbc48898afa2ab,
            0x3abf5c6f056bde914f01ef183d4e3ef3d5f4ba55a057065,
            0xbde86a6d655e8c4822615f10e165adfe8eeca0797cb40a3e,
            0x65672e10184f7b6be768f11da4cd3bcb6c707da494063d1d,
            0xc494a56fb13573710ebe5913810813accd35dc94bb386d9c,
            0x387c1f0e6b0d6995776c1dd10ab9f4c5ade40d3d0bc7b0cb,
            0x27622c3543b26720a1bfce6e2259f0f51e3f6d651076e482,
            0xc80281b8d585edfd58cbaa646c8cb6f706ffb0b58d2de9d5,
            0x82b0f935b60499c0223de5278cb0aab04e8da65f2369efc2,
            0x60026c422402191fdd5c7ed72c1749908b6d502fe20edfca,
            0xd4d1c6cd1c8b8457b4e99918a32abdd1bfccd484b8b4b945,
            0x34723eb5669060e4ae06591d0c4bd4d1549d1821effa9b9a])
      else
        (if k < 28416 then
          carlitzDigits%[
            0x267b5d498fff59041df9200c715c8db1947295ff2fb8aa19,
            0x8528ee4c18f73d2f6be2891154dcb68876d16266ab574dbf,
            0x2649d8d54b2e2747b05624c3333177dd2f4e186befa6c4b4,
            0x62c634a0985acd1d5e55a414599554deef46ac1c43dc14f,
            0xc46f51cfb846f3c988819a128bff1bb8c585ba10b100a66e,
            0x139d3684e0a587bb5747b546fcc996781de1860b50505411,
            0x59394cc55de585e81a6d5dd6fd5923635d12c161ed7251f5,
            0x1fd033e699390369f07aa49ac8468130d505ecfe270d55ff,
            0x323a0b1f6f2f607114a4d954a3b2a920962e607bd14bf773,
            0xa816ef7cc53630280f088d00a7e6cb8b6083f01c00b1450d,
            0x76adfce5793eb485a7da5442ca41fb724df524e9dd95483f,
            0x8164cc335c090e770d52ac991fccd788b4c88c5577cb0c87,
            0xa5c957d450dcb0a285d94fdd6badc6e7e1b38597b77e753c,
            0x8f3d71c3d49614c345c07c00c91a6ed399c83c5f69039003,
            0x66f556bbb697576ac1d332b7db0c1a5ec05bd1ac583b7419,
            0xc890809fe7ab89ac6649d7495456c7eaf0c45dc05fc64f53,
            0xcfbc4b0cd276ece0c87c5ebcfb8697dc347304226753c9b6,
            0x2f064a4a631e1727dfebfbb896443d378edb5b4b83c61c5e,
            0xc2f9eaf25cf504373c288eea2ccfbbd633c3522bb5e92d76,
            0x1c1bc0a69ab4e62da30fcd0e27becb3b66707dfb0496cd42]
        else
          carlitzDigits%[
            0x3199728e182076bdcaaa8ea5e08faea7425f3b7162a43951,
            0x23b99ab6710347ef9e6186074af40af90e1de07faf2f974e,
            0x919c7f7e025e75a73a10304f8a70055c0fc459730c9702fd,
            0xec3fb72fd34e199cff7f0121b358a14e86f26219d58ccb5d,
            0xd0438db600adf91f9dd668bd6f8eab5ba7647fd31ad8f1de,
            0x37b174b2ffa19070c5f03701424478cd2081a7cf8bf0d21,
            0xab5892c661e3bc2a69eb919365d62b7d4d01f6c7825621bd,
            0xfc692494b3c8968aca2ad03a717ff342131060d26ad5ce6b,
            0xd513c565cbda2ba173041440b99a84e64da3c1ee9260c605,
            0xcafb1b472d520de074cce288794566cc30c0909aea959144,
            0x8b3c07c6f0c9a76d3d8b60fd8abf7a5cbba8ca80e9472ca1,
            0x8858c0f34589c94e83222a8813e369d7c8640a0c7b846e19,
            0x63a99b15c455b9b09888757f3297749304f24f104ed18644,
            0x554cc53be9666c255c0c4733df7c5f0cfa761dfb2a48a065,
            0x638a0805afe95b9447a27e5f20e105ad30ad70e701b2459,
            0x7555fb1788b3579cb548716f039a682a5f45022ce01f345f,
            0x59a555cb6ff95c6da965b247227ee0ccda769529453cd168,
            0x1f9bc371756ebbc68626482308f50054005446542d1941dd,
            0xbc7f1769d3c21be4738e13d336bd9b0ff270db00a7bed2b9,
            0xe38917c334430442679dea2a687e84bbfe752df18970d68e]))))

private def forward4v7 (k : ℕ) : ℕ :=
  (if k < 30720 then
    (if k < 29696 then
      (if k < 29184 then
        (if k < 28928 then
          carlitzDigits%[
            0x98b020dcfc35be994a838ecb935349ed90ca9d47aec9af77,
            0xeff435312e0dd7b6bed24388c1e86be1cc3786ab626de5ca,
            0x75463eca8c0a290fa390834e52a5b4f526b60b9bf8a6eaa5,
            0x970f41d40ab9a8b28523f206b5168111c64cdd9eaa83479a,
            0xc9c0ebd0cc6a7d9094f904e3b42a3c128f8a2e0fa018045f,
            0x42b594d504b64f933557715f03fa68e47cd945542eeea934,
            0x6373035042cfec52c91bb36320317ef3e624268c227f19ef,
            0x8e53d0e1519d1221d3bc631767f1de5fa4330e935b37adb8,
            0x38341f3153731a1360603e8d6c012fcf1bf194ec3864b9b5,
            0x359da6ca564f245a271f172f93978b69edfa4aef742dac34,
            0x7f05efb56a3e92809b902ceff59b84a1c0523dddaffda1ab,
            0xb24c8f865b63e530dbdfab2310b7057f110336c2029f3a2f,
            0xc8af75181cfec8e6459b4f59d44eb920b20522f17973e91a,
            0x4f70f135f77a53830340f06af1ce3a68b0be00bf10c23868,
            0x3629cfe2841b8e737323d75612e01186d7b4be7282eec1b2,
            0xbec66c30a67d0a0371b7f88b4ed2f25303b7bb0d0a5ce059,
            0xd1a855c46fe7a5ea5a68460ccaef742ff38b50d2ceaaa444,
            0xf626b00b971a9f2ed21be05802b914cddb37f09905431161,
            0x38668247d59466ca09fb4d758b576fca996b63e7dc1739e,
            0xa1c97a63ef1a5e70d335d77a135cf2ff16bd5c614072c48a]
        else
          carlitzDigits%[
            0xb6f47c5578deb74a3da5609071e48c06791d4c94256eb24a,
            0xb58e95e0efae6961c37c09ac55a43a196fcc2d5c35f7d0fe,
            0x1f872348bb94c6324f53dac86c5fc900546cee26addc406f,
            0x8a1b7be574db57aba311b47ab9ee986874bf7753ff186bec,
            0x912c7fe9e4158e6f732df54a56a05106573cbf62a1d907dd,
            0x5495b89467a489b4eb18cde7858b645a05a5b7ca3bd2838a,
            0x360f9390e34e9c8628b25e78fa06939c3cf30c22776435d9,
            0xd6b3a121bd988a2ad3a2632b9e562d128f8959e418792b3f,
            0xe7bba096003dbf8e5b5a48fc00e3c59c4f571a3525d4f3a5,
            0xa1be6b0dcdebc313e9ab90469f3f2238bd856a110f705a8f,
            0x6eafcce05a6cf222f194f8d97bf69826675d72b6112ad51b,
            0x7b2d3038a41e77a5fef786b34b98e900c9d9f2778be94cc3,
            0x27315224553e9b66fd9bbf585c9ba88a5f18f8ca7625f7ba,
            0xe931bdf868e16e0ac053776c9fc2da64f0a600fb104a38e8,
            0x372ab0247b80d0c5cecbbe86c224880fe7359f70d2fbe198,
            0x477d9f46b4292ea5347b7330d8a5de3261757ce9ad95a4d8,
            0x38ab8829543dff50ef1db45f2e4531fb78034e42f315f53a,
            0x5698d977463dbd60a3f9039dd84aa12bceebdb27ec7ec339,
            0xef37b1e928c3efee239ab096f0361cdf7dd185d41a16bbc9,
            0x316ef24cff5492ed4a85461b3189e7553fccce8279aa373b])
      else
        (if k < 29440 then
          carlitzDigits%[
            0x8b640775c9a7d5bf44cf925a9df15472e3f4783dec3d2ed0,
            0x2cbba7580adfe496d891809f47cca40853f365a2a4eedacc,
            0x85bfcf1018c52034fda5bdba3745755d32fe0a6883c0ba2,
            0x29003dce4a8d2a7208a2e6e59cd0fb7332896677dd51507e,
            0xe60e2ded403271208d7195f296c7a1c9b7fabeee9be0f3ae,
            0x6743df3849ecd524b2187fef1a9a5a1d832abb46facb0c0e,
            0x69072398835e6559db0c935d60457e3be7a9de97d2dc18a9,
            0x8db3d7215d9d0a21e0348406b9c26238fefdbb06fdfce014,
            0x37ec00b11a7389f4efaf2a218558ff3d3a15e6e8dc6d855f,
            0x4c48c0409b54e56da5f60efda24a00d2f49b582d620d8074,
            0x2c1143e3da83dadabaa4cbc0ebc723b0367b8f1eda522a3,
            0xb45caf391a1d1f732f5b48fad7085221bf95696ebda64a5d,
            0x298eef5b241ff924018e4773dceea8625e88fbe90be30c2c,
            0x489cfe7d7beb496ffe9904ffd8e448755485b9146397cc53,
            0xde54bcb862a25180cc448598b445a4cdbc26e9561d117e4d,
            0x6a73c55a2c901fd8b8e06a11d167cdad4a4b2aaa8113f706,
            0xbf16bd573ec1e228d5ecca4dd2638fb604a0060463bb1267,
            0x982f0c18e47619f7d8dc75d7432f97e0c915d4df450f91e9,
            0x31669628bd4abf973b412b3347d80c1c5eccb9e8682fb79,
            0xb001e232dfa8e195ac765bfd0a94616e313133798eb65903]
        else
          carlitzDigits%[
            0xcc70895e7748a861fe12e7c7ad4b3596ca3c2b851b4ccbbb,
            0xc66c4fb3db08299b428b3b72301a9ce4223e5138cdf368f7,
            0x6d2eae1ba475d9f066bd89143e3d6dc4ac2d1ea03471730c,
            0x9e5d530dd70a13647a8e07bc5e634252c0cabd466b31b16f,
            0x242ecdcc807b8a337b146f3963557aec0a4de58015f9ef9c,
            0x5ebdacc563b6819c6b29cdba7eb092cee48c76a6390a800a,
            0x310f9018645f8c9608927c78be0e5e6da70998d75e5443b9,
            0x3b550aece6aa5c4f51e3e7a8af9a4e8a7b70b0158d5a0171,
            0xbca716101d3185f7b7a996eb3ccdb638281f3f716f5e5320,
            0xe0be056d110cf8dd9e7ebfecc0786cb62a3c656323ef03b1,
            0x16113d9f50bae78e29ad48b279209d46699d6f724aa2697c,
            0x23e397a96b3d6f51cf1d48bed78b29a7488e3fd81079dfe2,
            0xff9db9ca18452b5dd2ffca2d474b314d8edde0d590b0f6,
            0xfba9987845e135323e2286681dcbebd213cbabb046dfe0d3,
            0x875b52c7be756a2ebb5f89aeac7a24b2b6f4dcf267150a45,
            0xa2f2545b2762083bfee6e6286014af8e8c0ca6a6c90b6f92,
            0x4e3f4f5cdad695d83a0da02706b7393f69924fe0f07301f7,
            0xbe16d06b560e9d06cc55dcc47d1feb81b08f27e157b3b4a9,
            0x31960c605bd10b288217f038d16a4c2a5c3b39ab62ebc683,
            0xcbf486b816bedfb9d0f238f5cce84d966b42479f5a92f14a]))
    else
      (if k < 30208 then
        (if k < 29952 then
          carlitzDigits%[
            0xa2d2541bf893b7dd294b49527a609bbfaa6eea86814bfb97,
            0x635f132260b114d332431542459dca2a28a1750418a2805,
            0xef36aa2ba175d3f05afb7199018b12ab21fa05035017bbc6,
            0xe5c9a44fc18e3f614a846c40699b3a96b142bcdc68047ccc,
            0xbf62bd9460cd8adf7a9298348df827b6b1cab28e966868bf,
            0x7971e35c2bac11acf7e8f436b9a91cc7a69ef2618885e0a6,
            0x1057cd125e4b5d93aa98a09507d738ff6a21d107cd6369d7,
            0x6dd24fe26a6d85c0ebcc13f75217b592cb69d02c118938f2,
            0xb5a104f8dae009e71f88c085b0108d465ee32c2b49eb6d72,
            0x9c1833217d8c875d613a0b65aa0e605a3fed6ec134012c6d,
            0x8472195890756615533bbda4c18decf4a6f8f17d6ebc22be,
            0x546773eb23b9ef8acea99d1f7ccebbcc6c73f52385162d3d,
            0xe4b6a52bb9f882eaf42aac3ab17e73412b9e11cf89ee081e,
            0x79f89c3fa76ef1618e85ec442993ba9eb1528b2007fdc927,
            0xd4bc3b096dc1c347e99a8a24a8f975b41e510db9f74d2af5,
            0x1d2d2be792cb636ae1c4d848f3d5888fb80ecfbf5b38450d,
            0xbb0092376001f9cee220217c040ccde8802a379000711bf3,
            0x8acc61de37c2be9e8a91d14cbc8468b745a2cdb0c4d0926a,
            0x9d9154bcc0683f4522ccb3bb166df1c327e954a9b8ef81bb,
            0x45833a376fa1d607c3ad124b9993ef61257ffbe41a4070ef]
        else
          carlitzDigits%[
            0x6003d1b811ec6522419598eb3d121517f33e597b86b1f6f7,
            0x1cf5d974f686dfe0ae7f425ac2448f9804cdfd5f95e1d0d2,
            0x1e3bc0317a9d24218dcfdff0e300d7beea31929816c13641,
            0x244627113533d7d7cbe96d724bff571a6a5b95563b11abe7,
            0x1137013f19833ec212a8c640311a9e73c27855eb49d2d7ca,
            0xdc5ca905b357205ee2ccde7b6a32bb51abb2e83a6432367c,
            0xdde24422cc2a48a180ffe6bb8b8c6449d344ab4d39878a1e,
            0xaa61f8850c41a9988908567facb448d7b853365ede8ca6ea,
            0x131049bd906a9e83c1417c8c8802cdec5fb7e1f0d25ee431,
            0x8e9c4a898ef7d5abc4d226b5f2ca79d20c13893cff4abafa,
            0x95a03afe46b8cb8397d6344f42daea6c7fc9408b9d51c07a,
            0x71ef15906f4fd452b91b8beb51207ff1e426068862f3c6f6,
            0x31fa9fb3c29a742f0dd6dfc2d4dcb807802b46a047f19437,
            0x77aa80280141bef6d1ab56ecbcc28851d4cc759ffa8383f3,
            0x411ff28efee52c0e3719f1225de4378e90a8b04a805944dd,
            0x4951897a3cb0167107f3b1f58fade6c43c93b6d829df7ab,
            0x5e4d53c3e3e823455735d23fe2868a3c0fafd61bc3a33057,
            0xddd3afe1a5f7faf43977b68026235dfab6912bd664bdd2ab,
            0x6612a39fcc2e27422ac2a86821cb89e757a110f730512306,
            0xf37b57ed460dc8743df96a4dbbbf318ef7ccf467040a67])
      else
        (if k < 30464 then
          carlitzDigits%[
            0xfb50ed45854f652de94a6d99bf75863a3d6f9d90ff4e92a,
            0x434f61e387a861b9d2cd03be4188e660d727278a20a02251,
            0xfbf693abd97503f1e48b8d787cb9e8cf9b33709af6c4f659,
            0x62f6aa11bb32cbdc0bfeed4a4b8f466b48b94e918c9ea7a9,
            0x9a377f7f406b9c91c098502b51946747dcd2a819b89737d,
            0xedaccae6a1b10598a6c0567362a2aa20a150fc1a5c724e9e,
            0x2c27be5638c33d136b996f0e98eb67a7d49731ea0ca05a51,
            0x8100c66eddbeaac3986b76263c7d631067e4a0c82281f80,
            0xa74521b8f66051e76f882c6209dfc95c56d7dd0caba475b4,
            0xad91d552b147454ae5e4f2d8595feef9290c63031221602d,
            0x37957e94bf2d38a5083b0ba1a1872cde5aad0a5008e6ee28,
            0x6d4b01e7c7a05601bdbcb6d52b551f3b25b030a40e405991,
            0xe335820466f9dc4d5bbef18e15ed302300026faa524519c,
            0xbefd1238c76031e67f8a0c6009dbc4a34d29b0767153d413,
            0xeed2c734958541ceeca4a658f2b90134f14533918b365203,
            0xd9cca2253aa633ba9aa42eb3a62323a9ee42633ae23339e1,
            0x22d9a8f0958e767bfd4a4b90d1d7e69ed6f4ac2d3787d21e,
            0x195896f7de38ed6a2e1f185182ec146505564c5caf28458d,
            0xb85f1f9048312d29d615534157995a83f1688b4407351656,
            0x6a5993623d2087856043c596341da47dbad564b11936f602]
        else
          carlitzDigits%[
            0x53b1b6dce0d58757b0fe7a02e6c1a2893a03c9139661ddf7,
            0x2af587074a615b11a79e0c585e4fc26e9f34e12dadc1b692,
            0xd3ff6bb8296203dff51aae5ae2bad4cbf863b632b134798d,
            0x3ede12a6e45c755adef342f054fb6ae511a5360f7da1728e,
            0xa3e97863eb17a16b2d58ada0e4fd55bc55af3a4582764083,
            0x71cdf225fecfbb6583fa1c3cf7bd80491b838af4e9af26c3,
            0xbc9c88b1d50c305b7108eced9f23c3b69cb4f72d810fed0e,
            0x67613a8480a7d0547e8cb9764dfb8a4b640a8eeb5be7ac06,
            0x48c8fe4c61897ea9a915a72bbf4cb04824ffca96849004f4,
            0x4f1cace84233d9a3dced5acb094ceedf2c30297bbf1eba52,
            0xe418d98d8b5f504c9c0823e2148046351d7b8757b2e995fa,
            0x9aeeca5d50d5023715d1d0f7e7193d43617072a48affbaee,
            0xc960ee8720a19058f37ba298177d3f457046a676cf1c85c8,
            0x5d464042719f04e14dad0f950e9487a549b4093909a3818,
            0x36c5285b4b5f947b47d2f0b45df8d7b75e52cdbe492cd636,
            0x603fd1c3f7f3a91590ba3aad6e9eb2e0e4d0772252025002,
            0xd11e50a465278f160f936b6a9023e216dff95c36d7132f37,
            0xe30d7a5c0cbe686711de67d354cdb8275ecafb66925c3f40,
            0x92c54a745df905773ea881fb92ecf43bac18b15e7301f46f,
            0xae295e43a764638ca80e810cbd41c6c57841619904f04d8f])))
  else
    (if k < 31744 then
      (if k < 31232 then
        (if k < 30976 then
          carlitzDigits%[
            0xf28af4ab05924ddcab684d0db05f0fa7b45ed49c3d7e8dc7,
            0xca9456ca69fb83561710170468f608dd0a41a2c72a27995e,
            0x8fa4c30f7cc3489d677c8a96281d4185cf3fd887ea3ecfb4,
            0x182c5fb3ae76e1fa6fb22d020b1fd292614bcd928a985c74,
            0xfe1920a35aaca09d2e0f430f3bb50b2ce6487d8b15e7efa0,
            0xa71a5f88480cd6eb28674b3da13f2d69b7c2d33b0230f67b,
            0x5ded7a4b30f9024f152236682a2d93aa3cad7f9e90e0c4d0,
            0x37fda3bdb6d57cb12abe1113be306ddf4b22d0b7e75ed547,
            0x32ca0a97ba3eca9c097ee25bf5ac0986d762ade44a767eb0,
            0xbb91e912c9d63c681708c9002fe64b8a63fc36e39beff3b0,
            0x9ec42c35bda73db526fb5612df61d18bf60652fb89b1ee7a,
            0x4def77a52b256f15cf95483ed6885661b715616ead91b632,
            0xd03b0430fa9964290dc7dfe0d4fcb8475fdaf946905c3b4d,
            0x6ddeb4192723f2d699ebc2e9f4c8363f2811f10af3aa1280,
            0x63f1171335fd74be86e0d8d00cc44dce67d3febc16f7e980,
            0x7801e1bd32be238517db34708ca57643d9960f244a0e6bd3,
            0xe6bc257f0e91a6325dda68709610b11079dc837d69c39096,
            0x9cc3c5c17f7f0fe5f58d2f75d436b9d3549aefc5d79ab4c7,
            0x424aeb2a8944ad1e4e7a661e1d27e3ad0335a9f24258030c,
            0x40e8e7a0d494b96d1db04a7128320c22e5161b37c312424b]
        else
          carlitzDigits%[
            0x6df9ca4e7fd0b95d0cab029fd97bdd949438975f2af8a908,
            0x230b9229603d0069116d0ac6537b8ea606ade81fbfd648bd,
            0x2f515ae441b3d27c60c285ea325d75070fb25993091709ce,
            0x7ad89a08470133ed8b9de3c436938a9ed15245039bbab1e9,
            0x25215033bb97586adf2ab544d6f851b651cf3285a5fe8f92,
            0x5ee5ac765ad8f34e126d3f1d69febce0bcd0c41b3c70827b,
            0x95ecf7b32b09a14e5321d66fea2193b23c9ef779813ef76c,
            0x50a76d082373b7fc86b1c90c3e796d4cacad1fa34bb78c97,
            0xc0ebeee5bedac3a0e307373d7f611247e0e044fd9847a33b,
            0x8888000bc01c4457750dfba4b1dd254ecc0c83c814d446,
            0x40719b091e565362efd46326020af71b5f2d6185076512d,
            0x1341e1fa879a5665bd7469a495b0b7507551746687991623,
            0x92d789e9e2ebf4cc3bc033ef9c70295db32720b20575113f,
            0x703a8fa08c50a722a203bf9aae2e8fe0dbae96583d0cb735,
            0x289a854411628b0179346d79664ea0dbbc1aa92e8c685cbf,
            0x86481d2c95356c9248b58a981ff450041b198ba80b16e728,
            0x7f4b0e29d83cb7847eb461cc8563dd96a0d644e8e6820615,
            0xb1d1e7e5393f43657d8dbf7492c0343ec149c463b3f67c31,
            0x7f26915729bfee96a96bae864c175112e64aea7ec541cb9f,
            0xd1cf6bcfcc5a7df09437277ff352f2e312e114d9f6832969])
      else
        (if k < 31488 then
          carlitzDigits%[
            0xfd4aeb296eee9b24fdd8e0458a4f7bd46eb9606df49d17ae,
            0xde46605504c504d1181fa34b00646fb9c484064c63842a19,
            0xeba91b14c72a7f4f03d6c3c2dafea443c06bc620cff08414,
            0x406cefc252951a370828e17613f7e49a8d5a7c99e88f44c2,
            0xcf7c2169592378829e209d5087fc43be794f0385f805b464,
            0xca0485b736da2b4d926a3f1ee179adf0acf0e4393c348ab6,
            0x64770d27de20913833cc30c4277aa164591cb6fd020f3b0f,
            0xc85394e1d2e694d6c8ead5bab8646176d541ec7d5c8ba2e4,
            0x648ca6c0fa904900664637531fbdf57c2e9791d23218e475,
            0x8e1f310f79ec831d690db30adbbb0b30e2143533a3160243,
            0x6409d9ad55beed8a49a58895f1ef8c6941c33cd65dea42ed,
            0xb4c0b6372801c6f69c53a76b082f918e38f13d2615e8cac0,
            0x29c51fccc848418b77d2abca1c5d29068bd9514301f7180e,
            0xc6d9e20bc70632fa99b3ce784deb7a5a30db026f1562e999,
            0x95cb440793d765eaa4d1e2b27bddebfd22d034bb94d0edce,
            0x3aa564f6da51f25902c31e5f6a7abb6e93cc9bbc733e1520,
            0xbb5a9f287a3fd170b35cefc59973eeb6c6b9e837bf27535f,
            0x1baf8319ff848e12ed531ec91bb326da07e849231dd72061,
            0x8a077beb56c713ebe39134f2b8febb5fb2d09d002bbcaa35,
            0x129be546d1794536e524f3585a67608834ef58c5678d8b74]
        else
          carlitzDigits%[
            0x300371bbd583edf1baf26e13e063af21b552d5dc3ffe82d6,
            0x74b71927f6206023d1f8ce1ddac49638379127662126d55c,
            0x155bcef162f254ff671a0a5b5b75a756d329e0aa6a05cfd5,
            0xa5ef2418f9204f1bba718de66ad71b6172ad9f942e947b44,
            0xb07a1165392ef0198f3eaf6ce39e037af10af30e21a68722,
            0x102131fe11a865a13a136ff06ba4b8c86681700af45318f0,
            0xa0fa85284e3f2e494d2c515ce44d51ebb8174e6af3e4eed8,
            0x6266008af80ae10e2e6898bef1a4f2f6c6b1cb97f8beea96,
            0x1fe8500a3905cfe84b9667a07e5b2d1e1e535dd7aa10a015,
            0x6d4473995ba8fb1708b0007bd16d66b5aeca4c2bbd933dd,
            0xabac46e4d93df48a5445b34923d62899b822ce03b8418404,
            0x591350ab65397691fc9e9f2178b276f5f60499cd5c855a1b,
            0xab00926eeca4c8f45e3cfa85e81acbe85a94dabba066ffc,
            0x2d3c3539f36258ffedb926fffce419c8f7fedc60a97e5548,
            0xec6933e37c3d39be1ca6bc5cc663b08190891009cdf25f8b,
            0x18572113cf8bd9eb09c708700a247b7575fb575742e87a62,
            0xe5de1519ee5c1b79274e0ca85fa05a11afeba59324d8f8a0,
            0x4c233400900551116ecd99f4c5f89a4ebbb9318215f53010,
            0x88e57e7461f97e912164b62abd4eb26820bf46499d2fadbb,
            0x1d8fab8e4cedb31f095e77ad5168f6971f2cef42305124cd]))
    else
      (if k < 32256 then
        (if k < 32000 then
          carlitzDigits%[
            0xb13a73c92b1e10ccf628f785274e21d7cebe21a5170cdcc5,
            0x891ea8b9178729bf48bdb73f01a7ec5e67a5530c5fbe8e6,
            0x6f1dd27d5ad0e4ba2aa0112f47979e92609887c0a41053c0,
            0xed45b530e9706f013244942a994ee3d583c4233d57c634a0,
            0x2fb224d55272db21d9bc4e69234ee2db3383161de0b2050b,
            0x8f6e0f608df55d174cff8224510ccd0c51091d9037669aca,
            0x848ec81bd458fd80eabd65ae8da7ba1e6fcfa5db24e7c0de,
            0x3fa5230cb35937a9b5c72fe15c29a9edb2c7237d9f0a25ed,
            0xcb9ff8d4b8b8cf5f5af845ef9ac4d6336809f14ef3221200,
            0x62f268d5ca662a083b08b100dc00d4475752dfbe46e2c9aa,
            0x81ba12cb20ea07235217bfcb1ad25a22bb54c8c0edc72f52,
            0xfbff892354bfc88e8af9a2372baf4c4f2549ded547cc1e8,
            0x3c7dacbdae582dab846fccb00ec50c354146c47b3ea7669f,
            0xaefb32e7dcde049ccd7f625fb5a4898ed7729a18258fcb5b,
            0xd04f6f8fc4da75f08400db100ae71988cc6789d4facab1fa,
            0xfa98e48e04c04f7330d77a6c951d45c3e8966f255a0c4bd1,
            0xe6b82880156fcb48872dc9d7d553a3765d1e87f96083c416,
            0x37252a0ca7365f776c9a1d5b3a6f6562d111e4da450591d5,
            0x45eee45d3dabc474a4afb1d752b54aba511b898802aefe49,
            0xba6a1e0527d025e42477c1fe3f59c2f57d416b9938b6b502]
        else
          carlitzDigits%[
            0x6d33cbda7490afde4b6d8d15f6ef82a73a5fc897fd690dff,
            0xcae447bb4b195891a09f1b4a70627e15e7c425cc2486da1c,
            0xba71b08c37637f7b5272e2119ed2266ddd9fd41ae3247bc,
            0x10bc4ec2a494f5da57f255e0fada28e695a2b82061fed5c1,
            0xed7e234d5d7f3a3a1b28934099c4ffcf07d23ebfa5690ebd,
            0x6869c16ef621aab974c3f257156a456cd1c81c5facf9a695,
            0xdc307efb39993eb36cd8a7ed09200c71031def7fb1d610bd,
            0x9c68349693ca968ec7d5cbc41c0529b5b2b7239178b3eaa9,
            0xd197cc259f5a80479cc9cc09e9081df17f8d2fb74ed1438e,
            0xc1e489d808400a447bbb5667102f8c19e709df084382c36a,
            0xab4647300d8c5defc42e93b91636439b3027ddeb2790b4f6,
            0xf8f63b57b2c0aafc44451fde794563dbdc750cae762ce148,
            0x7f66328a9b74e7f206a8c93e09a502f5c6b7cb9b1a872ee1,
            0x930749dc8aa8aa81f9450ca3885ccd0c5e77a43459d58b2f,
            0x50a07bb1eca60e8872c43a99c84f74d81c1ce922019f4751,
            0xdccea8228179440fdc4ea35652e8ca4c5d89054fb6d990fa,
            0x90eef61ba8583d816abe5d20fcba5925a9ba09307dbdac6a,
            0xe565de8d4b5da7a08bbfd31016e73c70bde53d3abf44657e,
            0x5386582d0141ee349806b7e07e7cbebd3b8675fdf037002,
            0xa6f5b49a72d35362c9dbb2a6d93f66383efeece61426ec22])
      else
        (if k < 32512 then
          carlitzDigits%[
            0xf3faf64a1c807ff54b5b8d4b85536523cb5629d9fff506b2,
            0x3c7fbea7392178f7e052dfe1f931813219bcf0bd8e87601f,
            0x7eb5492c69d1c2b8793db614ae3c4dc450cce76e2c2d4381,
            0xefc7b061fdd245033e408b99a628bc793c9d484b812b320a,
            0x22e9f422f3b49ead5285021bb98967543cb3087de2f48186,
            0x70d9f00c38ac37a9cba28c9b867363142b39eb55faed0932,
            0x237f8ea75921b6d47c15a72f08acea08cfea6b90b8375f7f,
            0xb46d2e264ffd842b8e1373edf4ca5598df774adf84a4d4,
            0x75ec840ef90c4ea759084cef88c4d9fd779510cb302ac519,
            0xccc4aa784f005e44d3caee8463e26b822802011feed499c6,
            0xf224f5f7d1a3e5ba44c59266db09d94d558b17b03b268db4,
            0x4a736d239e28a6805cbd85af4da7583fab8ba1d32cef40cf,
            0x3d965f6a4dfc0ae3f9dab7da25835abb7e72ba1d0f6b0521,
            0xb8871ee986c2b33a1232d6795de977b42b076f35cfd597cf,
            0x696e81cc186f7b1a99a090509c1b4c706e9c2c23b3a9233d,
            0x5069b16ecea9dba875c1f055356e05e00ed1a3f6e3ab3592,
            0xba3ea091854c8d9e0a8083f5411310b73a92a0e12ecf428f,
            0x388d855dfbab464d604b04f9fd76eb5288f157132cf74203,
            0xd9c3dc2379574e34202eb15b13ade98597645427b9f38a7b,
            0x520302371fb0a7252176d5fc169fa179b10933099fc77be1]
        else
          carlitzDigits%[
            0x37ed7e6759b2f591a6d2567cacbd36c12493f4cd45dc785c,
            0x81a2d822742bff4cef268db15d943779753f07ba60d3c4b6,
            0x34e1458474cd388194476ce10c2909ee76a8abae646dd315,
            0x16ee42e2fed443f8e3b731cef286166068af4e8d8ca59e47,
            0x7a727175f93af0318fcfb48ed760da874f3daf60ac371c01,
            0x39cf622319f275112ed3465f9b7b592b7747500c9c5fcfc6,
            0x2e97b4e92dbdf64afd2a4a80d3f7e49ed2f95336c9eaa8c4,
            0xeef931b49d2a8b4eec1b9c58c2b894cee3b98184e678d714,
            0xaf6d317e11ed9cac5d1e4cd3c8bc48845567fcf0e85c7cbc,
            0xbf8e5a2daf8990d74e63bfd6c2e0e187382cc1425daa7f3b,
            0xa7885eaf7a22b2ba16e5361099e55c7441f93e4ed0db50fd,
            0x10e1c872548b776fff638df35d1baec64653dde3d4dae2a4,
            0x78f985b5f1c972892809947c046319784e94dbd3869616d3,
            0x24e226a8fa404afc81bff5a97a490f815b6d2b4b472bea83,
            0x93f8170135f2baa11a015d1304135460511153397083a568,
            0xba5e6502d001e6fa470595d8baf51a30477133d503ecf2c5,
            0x349188bed512c9dc820518a677b25755b54932d60a999822,
            0x8edc49fe62d3f4bc2ab1110d47b79ed2bf69382673bdfcba,
            0xf7318101cf1223217a04002fd1445dbb7f19a7a85eefa5d3,
            0xd5cc148996a83916845679b726e989bc4f858eb761ca856]))))

private def forward4 (k : ℕ) : ℕ :=
  (((if k < 16384 then
        (if k < 8192 then (if k < 4096 then forward4v0 k else forward4v1 k)
        else (if k < 12288 then forward4v2 k else forward4v3 k))
      else
        (if k < 24576 then (if k < 20480 then forward4v4 k else forward4v5 k)
        else (if k < 28672 then forward4v6 k else forward4v7 k)))) >>>
      (15 * (k % 256))) %
    32768

private def forward (i : I) (k : ℕ) : ℕ :=
  ![forward0, forward1, forward2, forward3, forward4] i k

private def backward0v0 : ℕ :=
  0xba7458

private def backward0 (k : ℕ) : ℕ :=
  ((backward0v0) >>> (3 * (k % 256))) % 8

private def backward1v0 : ℕ :=
  carlitzDigits%[
    0xd265434fd1a8c5b70ebb82e1b3a263cd978c47f12ada45c1,
    0xd675024bc1e9c1a74fbf92a0b7b222c987cd43e16bde5580]

private def backward1 (k : ℕ) : ℕ :=
  ((backward1v0) >>> (6 * (k % 256))) % 64

private def backward2v0 (k : ℕ) : ℕ :=
  (if k < 256 then
    carlitzDigits%[
      0x7ec13e79e7435ea40589ca91e369c705d443a27949cb5cd8,
      0x61129477106dd877ac3bcf3a85c239faa2614ef567fdfb81,
      0xa5ece4b5bc49907c5385b8ff584a2a072ce9d7f83bda2fda,
      0x91cba0602b55cd4c5932a0a87a66c3c721cd2a04751b5388,
      0xc367e2b157d34e3a3f0a02fac9eda1af8ad5dd40473e9da6,
      0xf8e5728c3515722a7b1fd358f397beab60db8ad0eff9fef2,
      0x61b426bf8040b6d9619efd156b09f74c6881dd52cc48deef,
      0x4026da4825eb98563b13db8c67b2b931c39216a169dc8788,
      0xa509371d242f8d68cdc8798d20969e361e6e0075cb03abbc,
      0xbf8176ccba594c02773a93d3a03408feddf140ec29332bb,
      0x5233acbc564708bd8e6192d294e917ab6c05f4646776a632,
      0xbc43d02f15972e1d75deb708fa4b88a6554407fa0c417e00]
  else
    carlitzDigits%[
      0xf56bce85dc4c907ee03f086a94d00afa23405baf34b28330,
      0xcef981e2e5132eccb62c147b990547429d6c61aa56450e6b,
      0x17969b2333b066aebc21613186c975d0fa14ae6ef7dc4469,
      0x431bf451b4f92a9330035c4f06ddef5182b88ef2196ceb45,
      0x450873289103fb81724f8d274618e95bb6d84ba3dcc25752,
      0xc91c6fb18ac6fccd1a2c2b05b4580958aabeb3c400d7a53f,
      0xfe76550e5dff287a6a56377055779bfbfe1c7cc336f92232,
      0x86ed5bc7cd8ee7c8a06d44afda6a42055f1ec862707126eb,
      0xd637dc03874601c0a5f222c29ee56bd3d090664e6645e0d9,
      0x2d277e12115893af1ebf53d640fedc59ef06d5f3a130ab35,
      0xeca44d2f833dffa2437e599d5a13fc9454aa20339ac35bc8,
      0xef9df9a1ef4cffca0afc0254dace91ba3a5712213af8139])

private def backward2 (k : ℕ) : ℕ :=
  ((backward2v0 k) >>> (9 * (k % 256))) % 512

private def backward3v0 (k : ℕ) : ℕ :=
  (if k < 2048 then
    (if k < 1024 then
      (if k < 512 then
        (if k < 256 then
          carlitzDigits%[
            0x8f5001e3a42e53be2f5f4700af912df263a2ec7da3758d7c,
            0x139efd4a6db28c74b301845c1a510152a5ce3ebfff774680,
            0x4c2fe6b4de8979c768f339e7f4eeba181b55600d6403f63b,
            0xbeef8a1117d5580a44f1fe4b36202619d339a5cd585b3f97,
            0xabc9589437b7cf289693de095000d44ffa7b66e1ca201c55,
            0x4802e447f21b7fe2fa2816c584cce8d13317b72e760fdd89,
            0x29bcafe64400dd51d10eaa2e1e7c23658cbc3c982dc469a2,
            0xb270c3d2855c8a94ed246962bab83fc3438025530181ad3e,
            0x81bd3f254300c35381baa83e2479638a84ecd2955db260c2,
            0xc479a33c882c659cbd1e6c220eba2fdd41d0e6540129acae,
            0xfcd88b73e77d1231684dce92806c47ff2fb47e21a4812e5,
            0x200c5466f1cb4fea7a5010d593ce08cf38979427b6abd959,
            0x5b2f96a5dd5919c338363027f1ee4a581a451107d4beff8b,
            0x3e63a601d65180b54f4febbf329e679d769b4ce884c3fe7,
            0x7756813eaffe52b5cf1a410001945d8c64b24a7db3138efc,
            0x759d7dec6da2f273a3af812c5f570153ae2ee3b42f8f4000]
        else
          carlitzDigits%[
            0x9756f1eaa56e72b3df1f4870c8974d356ac26a7d933280bc,
            0xc09d4d396152de75a3ae82ac07567151aa9e6db62f174220,
            0x92416a3db89bbc8e8f032672ce49a781f65a00ee49dfc6b,
            0xccefda4419b5980b348bf05b852bd65edb09fbc7c8e13917,
            0x59cc18df3bf7ad2646b6d089710b9427f43b86e3fa1b1fc5,
            0x40a6437f6eb9fe57a801e95f7cd083b3c778d2cd699d149,
            0x73b4df7a4900345231aaafae067dc34689cca89a1d2d6ed2,
            0xf576b3c9861c2b97ede561625db92fb14690bc588154a0ae,
            0x54b0afbc4880b156915da92ee571632b87ecc9961df566b2,
            0x2d7ed3a88a1c4699cd066dc2aabfaf3442307a590173a4de,
            0x99c1488d3cd73b2c76f7dd09800e949ff57b37e6ea041a65,
            0x1b0fc486f3fb27e43a711b95b6c088ad3647df2bf659dc19,
            0xe12916fbd7c95ecb08853bd78be05a981b354409b4ccffdb,
            0x9dec6aa01ee5780f642cf49bf02266bbd8e9a3cb88093417,
            0x1752216da62e51ba9f074670ae92adde65a2397153c08d4c,
            0x3290bd6a6d92357ac3c8874c1f587172a3deeab56f9746f0])
      else
        (if k < 768 then
          carlitzDigits%[
            0x5420a6bcd889b1c6985d3927e5e16a2b17e5c90614f5f6bb,
            0x2deedaa81a154609c406fdcbaa2fa634d2397ac9087334d7,
            0x9951418dacde3bbc7ff74d00809e9d9f65723776e3048a6c,
            0x1b9fcd8663f2277433718b9cb65081ada64edfbbff594c10,
            0xe1b91ffb47c05e5b0185abde8b7053988b3c4499bdcc6fd2,
            0x9d7c63a08eec789f6d2c6492f0b26fbb48e0a35b8109a41e,
            0x17c2286d3627512a9607d679ae02a4def5ab39e15ac01d45,
            0x3200b46afd9b35eacac817451fc8787233d7ea256697d6f9,
            0x97c6f8ea35677223d61fd879c8074435facb6aed9a3210b5,
            0xc00d4439f15bdee5aaae12a507c678513a976d262617d229,
            0x9b41fa34b80bb58e1f0a26e2c7493788f6ca09eed9d6c62,
            0xcc7fd34489bc989b3d8b605285bbdf5e4b00fb57c1e1a91e,
            0x595c11dfabfeadb64fb64080719b9d2764328673f31b8fcc,
            0x49a6d3766e29f7573808e9cf75d013bac7e8dbcdf994140,
            0x7324d67ad90934c238aa3fa706edca4619c5a80a142dfedb,
            0xf5e6bac916152b07e4e5f16b5d2926b1d699bcc8885430a7]
        else
          carlitzDigits%[
            0x812d3625d309c3c388ba383724e96a8a14e5d20554b2f0cb,
            0xc4e9aa3c1825650cb41efc2b0e2a26ddd1d9e6c408293ca7,
            0xf5d81b7ae7ed1b31f844ce02896cd7f62f24772134882ec,
            0x209c5d6661c24f7a735080dc935e01cfa89e94b7bfab4950,
            0x5bbf9fa54d5019533136a02ef17e43588a4c1197ddbe6f82,
            0x37633608d6c189b5df46eb2f3b9ef794760b45e814cafee,
            0x77c6883e3ff75225c61ad1090104548cf4bb4aedba131ef5,
            0x750d74ecfdabf2e3aaaf11255fc708533e27e324268fd009,
            0x8fc008e33427532e265fd709af0124f2f3abecedaa751d75,
            0x130ef44afdbb8ce4ba0114551ac1085235c73e2ff677d689,
            0x4cbfefb44e80795761f3a9eef47eb3188b5c609d6d036632,
            0xbe7f831187dc589a4df16e4236b02f194330a55d515baf9e,
            0xab595194a7becfb89f934e005090dd4f6a726671c3208c5c,
            0x4892ed4762127f72f32886cc845ce1d1a31eb7be7f0f4d80,
            0x292ca6e6d409ddc1d80e3a271eec2a651cb53c0824c4f9ab,
            0xb2e0cad215558a04e424f96bba2836c3d38925c308813d37]))
    else
      (if k < 1536 then
        (if k < 1280 then
          carlitzDigits%[
            0x1b2fc686d3f927c438713b97b6e08aad1645df0bf459fc1b,
            0x99e14a8d1cd53b0c74f7fd0b802e969fd57937c6e8043a67,
            0x2d5ed1a8aa1e46b9cf064dc0aa9fad3462327a79037384dc,
            0x5490adbc6882b176935d892ce551612ba7eec9b61ff546b0,
            0x32b0bf6a4d90355ac1c8a74e1f78737283dcea956d9766f2,
            0x1772236d862c519a9d076672aeb2afde45a0395151c0ad4e,
            0x9dcc68a03ee7782f662cd499f00264bbf8eba3eb8a091415,
            0xe10914fbf7cb5eeb0a851bd58bc058983b374429b6ccdfd9,
            0xcccfd84439b7982b368bd059850bd45efb0bfbe7cae11915,
            0x90414a3fb8bbbe8eaf012652cc498783f67a02ee69ddc69,
            0xc0bd4f394150de55a1aea2ae077673518a9c6d962d176222,
            0x9776f3ea856c7293dd1f6872c8b74f354ac06a5d9132a0be,
            0xf556b1c9a61e2bb7efe541605d992db16692bc78835480ac,
            0x7394dd7a6902347233aa8fac065dc146a9cea8ba1f2d4ed0,
            0x42a6637d6e99fc578803e97f7ed0a3b1c758d0cd499f14b,
            0x59ec1adf1bf5ad0644b6f08b712b9627d43986c3f81b3fc7]
        else
          carlitzDigits%[
            0x202c5666d1c94fca785030d793ee0acf18959407b4abf95b,
            0xfed8ab71e75d1031484fceb2826c67fd2f947c2184832e7,
            0xc459a13ca82e65bcbf1e4c200e9a2ddd61d2e67403298cac,
            0x819d3d256302c37383ba883c2459618aa4eed2b55fb240c0,
            0x75bd7fec4da0f253a1afa12e5f7703538e2ce3942d8f6002,
            0x7776833e8ffc5295cd1a610201b45f8c44b04a5db113aefe,
            0x3c638603d67182b56f4deb9f309e479f76bb4ee8a4c1fe5,
            0x5b0f94a5fd5b19e33a361025f1ce48583a471127d6bedf89,
            0xbecf881137d7582a46f1de4936002419f33ba5ed5a5b1f95,
            0x4c0fe4b4fe8b79e76af319e5f4ceb8183b57602d6603d639,
            0x13beff4a4db08c54b101a45e1a71035285cc3e9ffd776682,
            0x8f7003e3842c539e2d5f6702afb12ff243a0ec5da175ad7e,
            0xb250c1d2a55e8ab4ef244960ba983dc36382257303818d3c,
            0x299cade66402dd71d30e8a2c1e5c2165acbe3cb82fc449a0,
            0x4822e647d2197fc2f82836c784ecead11315b70e740ffd8b,
            0xabe95a9417b5cf089493fe0b5020d64fda7966c1c8203c57])
      else
        (if k < 1792 then
          carlitzDigits%[
            0xbe5f8111a7de58ba4ff14e4036902d196332a57d535b8f9c,
            0x4c9fedb46e82797763f389ecf45eb118ab5e60bd6f034630,
            0x132ef64addb98cc4b80134571ae10a5215c53e0ff477f68b,
            0x8fe00ae31425530e245ff70baf2126f2d3a9eccda8753d77,
            0xb2c0c8d235578a24e624d969ba0834c3f38b25e30a811d35,
            0x290ca4e6f40bdde1da0e1a251ecc28653cb73c2826c4d9a9,
            0x48b2ef4742107f52f128a6ce847ce3d1831cb79e7d0f6d82,
            0xab79539487bccf989d936e0250b0df4f4a706651c120ac5e,
            0x20bc5f6641c04f5a7150a0de937e03cf889c9497bdab6952,
            0xf7d83b78e7cd1931d846ce228b6cf7f42f047521148a2ee,
            0xc4c9a83c3827652cb61edc290e0a24ddf1dbe6e40a291ca5,
            0x810d3425f30bc3e38aba183524c9688a34e7d22556b2d0c9,
            0x752d76ecdda9f2c3a8af31275fe70a531e25e304248ff00b,
            0x77e68a3e1ff55205c41af10b0124568cd4b94acdb8133ef7,
            0x3563160ad6e18bb5ff44eb0f399ed796762b47e834c8fec,
            0x5b9f9da56d5219733336802cf15e4158aa4e11b7dfbe4f80]
        else
          carlitzDigits%[
            0xcc5fd144a9be98bb3f8b4050859bdd5e6b02fb77c3e1891c,
            0x9941da36b82bb78e3f0826c2c549178af6ea0beef9d4c60,
            0xc02d4639d159dec5a8ae32a707e67a511a956d062417f22b,
            0x97e6faea15657203d41ff87bc8274635dac96acd983230b7,
            0xf5c6b8c936172b27e6e5d1695d0924b1f69bbce88a5410a5,
            0x7304d47af90b34e23aaa1fa506cdc84639c7a82a162dded9,
            0x4ba6f3746e09f557180ae9ef77d033b8c7c8d9cdd996142,
            0x597c13df8bfcad964db6608271bb9f2744308653f11bafce,
            0x1bbfcf8643f027543171ab9eb67083ad864cdf9bfd596c12,
            0x9971438d8cdc3b9c7df76d0280be9f9f45703756e104aa6e,
            0x2dced8a83a174629c606ddc9aa0fa434f23b7ae90a7314d5,
            0x5400a4bcf88bb1e69a5d1925e5c1682b37e7c92616f5d6b9,
            0x3220b66add9935cac8c837471fe87a7213d5ea056497f6fb,
            0x17e22a6d1625510a9407f67bae22a6ded5a939c158c03d47,
            0x9d5c61a0aeee78bf6f2c4490f0926dbb68e2a37b8309841c,
            0xe1991dfb67c25e7b03858bdc8b505198ab3e44b9bfcc4fd0])))
  else
    (if k < 3072 then
      (if k < 2560 then
        (if k < 2304 then
          carlitzDigits%[
            0x1b5fc186a3fe27b43f714b90b6908dad6642df7bf3598c1c,
            0x99914d8d6cd23b7c73f78d0c805e919fa57e37b6ef044a60,
            0x2d2ed6a8da1946c9c8063dc7aaefaa3412357a090473f4db,
            0x54e0aabc1885b106945df92be521662bd7e9c9c618f536b7,
            0x32c0b86a3d97352ac6c8d7491f087472f3dbeae56a9716f5,
            0x1702246df62b51ea9a071675aec2a8de35a7392156c0dd49,
            0x9dbc6fa04ee0785f612ca49ef07263bb88eca39b8d096412,
            0xe17913fb87cc5e9b0d856bd28bb05f984b304459b1ccafde,
            0xccbfdf4449b0985b318ba05e857bd35e8b0cfb97cde16912,
            0x97413a38b8cbb98edf062622cb49f784f60a05ee19dac6e,
            0xc0cd48393157de25a6aed2a907067451fa9b6de62a171225,
            0x9706f4eaf56b72e3da1f1875c8c748353ac76a2d9632d0b9,
            0xf526b6c9d6192bc7e8e531675de92ab11695bc088454f0ab,
            0x73e4da7a1905340234aaffab062dc646d9c9a8ca182d3ed7,
            0x45a6137a6ee9fb57f804e90f79d0d3b6c728d7cd399814c,
            0x599c1ddf6bf2ad7643b6808c715b9127a43e86b3ff1b4fc0]
        else
          carlitzDigits%[
            0x205c5166a1ce4fba7f5040d0939e0dcf68929477b3ab895c,
            0xf9d8db76e72d17313848cec2856c17fa2fe47b21f4842e0,
            0xc429a63cd82965ccb81e3c270eea2add11d5e6040429fcab,
            0x81ed3a251305c30384baf83b2429668ad4e9d2c558b230c7,
            0x75cd78ec3da7f223a6afd1295f070453fe2be3e42a8f1005,
            0x7706843efffb52e5ca1a110501c4588c34b74a2db613def9,
            0x3b63f604d60185b51f4aebef379e379876cb49e8d4c6fe2,
            0x5b7f93a58d5c19933d366022f1be4f584a401157d1beaf8e,
            0xbebf8f1147d0585a41f1ae4e36702319833ca59d5d5b6f92,
            0x4c7fe3b48e8c79976df369e2f4bebf184b50605d6103a63e,
            0x13cef84a3db78c24b601d4591a010452f5cb3eeffa771685,
            0x8f0004e3f42b53ee2a5f1705afc128f233a7ec2da675dd79,
            0xb220c6d2d5598ac4e8243967bae83ac3138525030481fd3b,
            0x29ecaae61405dd01d40efa2b1e2c2665dcb93cc828c439a7,
            0x4852e147a21e7fb2ff2846c0849cedd16312b77e730f8d8c,
            0xab995d9467b2cf7893938e0c5050d14faa7e66b1cf204c50])
      else
        (if k < 2816 then
          carlitzDigits%[
            0xbe2f8611d7d958ca48f13e4736e02a191335a50d545bff9b,
            0x4cefeab41e85790764f3f9ebf42eb618db5960cd68033637,
            0x135ef14aadbe8cb4bf0144501a910d5265c23e7ff377868c,
            0x8f900de36422537e235f870caf5121f2a3aeecbdaf754d70,
            0xb2b0cfd245508a54e124a96eba7833c3838c25930d816d32,
            0x297ca3e6840cdd91dd0e6a221ebc2f654cb03c5821c4a9ae,
            0x48c2e84732177f22f628d6c9840ce4d1f31bb7ee7a0f1d85,
            0xab095494f7bbcfe89a931e0550c0d84f3a776621c620dc59,
            0x20cc586631c74f2a7650d0d9930e04cff89b94e7baab1955,
            0xf0d84b7fe7bd1e31a841ce528c6c87f32f747221648d2e9,
            0xc4b9af3c4820655cb11eac2e0e7a23dd81dce6940d296ca2,
            0x817d3325830cc3938dba683224b96f8a44e0d25551b2a0ce,
            0x755d71ecadaef2b3afaf41205f970d536e22e374238f800c,
            0x77968d3e6ff25275c31a810c0154518ca4be4abdbf134ef0,
            0x3263660dd6918cb58f43eb7f3e9ea791765b40e844cffeb,
            0x5bef9aa51d5519033436f02bf12e4658da4911c7d8be3f87]
        else
          carlitzDigits%[
            0xcc2fd644d9b998cb388b305785ebda5e1b05fb07c4e1f91b,
            0x9e41aa31b85bb08e4f0f26b2c249678df69a0cee89d3c67,
            0xc05d4139a15edeb5afae42a007967d516a926d762317822c,
            0x9796fdea65627273d31f887cc8574135aace6abd9f3240b0,
            0xf5b6bfc946102b57e1e5a16e5d7923b1869cbc988d5460a2,
            0x7374d37a890c34923daa6fa206bdcf4649c0a85a112daede,
            0x4ca683736e79f257680de99f70d043bfc7b8decda991145,
            0x590c14dffbfbade64ab6108571cb982734378623f61bdfc9,
            0x1bcfc88633f727243671db99b60084adf64bdfebfa591c15,
            0x9901448dfcdb3bec7af71d0580ce989f35773726e604da69,
            0x2dbedfa84a104659c106adceaa7fa334823c7a990d7364d2,
            0x5470a3bc888cb1969d5d6922e5b16f2b47e0c95611f5a6be,
            0x3250b16aad9e35bacfc847401f987d7263d2ea75639786fc,
            0x17922d6d6622517a9307867cae52a1dea5ae39b15fc04d40,
            0x9d2c66a0dee978cf682c3497f0e26abb18e5a30b8409f41b,
            0xe1e91afb17c55e0b0485fbdb8b205698db3944c9b8cc3fd7]))
    else
      (if k < 3584 then
        (if k < 3328 then
          carlitzDigits%[
            0x8f2006e3d42953ce285f3707afe12af213a5ec0da475fd7b,
            0x13eefa4a1db58c04b401f45b1a210652d5c93ecff8773687,
            0x4c5fe1b4ae8e79b76ff349e0f49ebd186b52607d6303863c,
            0xbe9f8d1167d2587a43f18e4c36502119a33ea5bd5f5b4f90,
            0xabb95f9447b0cf589193ae0e5070d34f8a7c6691cd206c52,
            0x4872e347821c7f92fd2866c284bcefd14310b75e710fad8e,
            0x29cca8e63407dd21d60eda291e0c2465fcbb3ce82ac419a5,
            0xb200c4d2f55b8ae4ea241965bac838c3338725230681dd39,
            0x81cd38253307c32386bad8392409648af4ebd2e55ab210c5,
            0xc409a43cf82b65ecba1e1c250eca28dd31d7e6240629dca9,
            0xfbd8fb74e70d1531184acee2876c37f82fc47921d4862e2,
            0x207c536681cc4f9a7d5060d293be0fcf48909457b1aba95e,
            0x5b5f91a5ad5e19b33f364020f19e4d586a421177d3be8f8c,
            0x3963d606d62187b53f48ebcf359e179a76eb4be8f4c4fe0,
            0x7726863edff952c5c81a310701e45a8c14b54a0db413fefb,
            0x75ed7aec1da5f203a4aff12b5f270653de29e3c4288f3007]
        else
          carlitzDigits%[
            0x9726f6ead56972c3d81f3877c8e74a351ac56a0d9432f0bb,
            0xc0ed4a391155de05a4aef2ab07267651da996dc628173227,
            0x95411a3ab8ebbb8eff042602c949d786f62a07ee39d8c6c,
            0xcc9fdd4469b2987b338b805c855bd15eab0efbb7cfe14910,
            0x59bc1fdf4bf0ad5641b6a08e717b9327843c8693fd1b6fc2,
            0x47a633786ec9f957d806e92f7bd0f3b4c708d5cd199a14e,
            0x73c4d87a3907342236aadfa9060dc446f9cba8ea1a2d1ed5,
            0xf506b4c9f61b2be7eae511655dc928b13697bc288654d0a9,
            0x54c0a8bc3887b126965dd929e501642bf7ebc9e61af516b5,
            0x2d0ed4a8fa1b46e9ca061dc5aacfa83432377a290673d4d9,
            0x99b14f8d4cd03b5c71f7ad0e807e939f857c3796ed046a62,
            0x1b7fc38683fc27943d716b92b6b08fad4640df5bf159ac1e,
            0xe15911fba7ce5ebb0f854bd08b905d986b324479b3cc8fdc,
            0x9d9c6da06ee2787f632c849cf05261bba8eea3bb8f094410,
            0x1722266dd62951ca98073677aee2aade15a5390154c0fd4b,
            0x32e0ba6a1d95350ac4c8f74b1f287672d3d9eac5689736f7])
      else
        (if k < 3840 then
          carlitzDigits%[
            0x5450a1bca88eb1b69f5d4920e5916d2b67e2c97613f586bc,
            0x2d9edda86a124679c3068dccaa5fa134a23e7ab90f7344d0,
            0x9921468ddcd93bcc78f73d0780ee9a9f15753706e404fa6b,
            0x1befca8613f527043471fb9bb62086add649dfcbf8593c17,
            0xe1c918fb37c75e2b0685dbd98b005498fb3b44e9bacc1fd5,
            0x9d0c64a0feeb78ef6a2c1495f0c268bb38e7a32b8609d419,
            0x17b22f6d4620515a9107a67eae72a3de85ac39915dc06d42,
            0x3270b36a8d9c359acdc867421fb87f7243d0ea556197a6fe,
            0x97b6ffea45607253d11fa87ec87743358acc6a9d9d3260b2,
            0xc07d4339815cde95adae62a207b67f514a906d562117a22e,
            0x9c418a33b87bb28e6f0d2692c049478ff6ba0eeea9d1c65,
            0xcc0fd444f9bb98eb3a8b105585cbd85e3b07fb27c6e1d919,
            0x592c16dfdbf9adc648b6308771eb9a2714358603f41bffcb,
            0x4ea6a3716e59f057480fe9bf72d063bdc798dccd8993147,
            0x7354d17aa90e34b23faa4fa0069dcd4669c2a87a132d8edc,
            0xf596bdc966122b77e3e5816c5d5921b1a69ebcb88f5440a0]
        else
          carlitzDigits%[
            0x815d3125a30ec3b38fba483024996d8a64e2d27553b280cc,
            0xc499ad3c6822657cb31e8c2c0e5a21dda1dee6b40f294ca0,
            0xf2d86b7de79d1c318843ce728e6ca7f12f547021448f2eb,
            0x20ec5a6611c54f0a7450f0db932e06cfd89994c7b8ab3957,
            0x5bcf98a53d5719233636d029f10e4458fa4b11e7dabe1f85,
            0x3063460fd6b18eb5af41eb5f3c9e8793767b42e864cdfe9,
            0x77b68f3e4ff05255c11aa10e0174538c84bc4a9dbd136ef2,
            0x757d73ec8dacf293adaf61225fb70f534e20e354218fa00e,
            0x8fb00fe34420535e215fa70eaf7123f283acec9dad756d72,
            0x137ef34a8dbc8c94bd0164521ab10f5245c03e5ff177a68e,
            0x4ccfe8b43e87792766f3d9e9f40eb418fb5b60ed6a031635,
            0xbe0f8411f7db58ea4af11e4536c028193337a52d565bdf99,
            0xab295694d7b9cfc898933e0750e0da4f1a756601c420fc5b,
            0x48e2ea4712157f02f428f6cb842ce6d1d319b7ce780f3d87,
            0x295ca1e6a40eddb1df0e4a201e9c2d656cb23c7823c489ac,
            0xb290cdd265528a74e324896cba5831c3a38e25b30f814d30]))))

private def backward3 (k : ℕ) : ℕ :=
  ((backward3v0 k) >>> (12 * (k % 256))) % 4096

private def backward4v0 (k : ℕ) : ℕ :=
  (if k < 2048 then
    (if k < 1024 then
      (if k < 512 then
        (if k < 256 then
          carlitzDigits%[
            0x6de1c5105a24f02a812c5df16799c7a27e05dee72ab7b008,
            0xddfd92436db87bc53f904e04386d89af07e2e58bc7fe2e73,
            0xcf800abe92cdd77d9bbe5c5438b932990a85e60bdce21deb,
            0x2aceda472f21f1af9e6f5c85766079364560cd9b099b9b7,
            0x24883062e374eeb59b939a904fa6f8b4b7539625009a642e,
            0x3b87546d8f1fe89b27c07d38123a4ad1408c1271d1fca40f,
            0x7d5049e7d1771a23fd1ddbde5fdf81c44b30be20f2be58dc,
            0xf2b490180448f13f44fbd51f6aa7de341f0ec0bc3c8da7a8,
            0xfb040a82f4005a4842a6c199b2fdd6eae145519b7a74afbc,
            0xccb8c209de26b3155084141bc264839d014e78add6ddd891,
            0x8502fb4f8a798dd72592f0056f5f2a3b594ab93787280b6c,
            0xe78f71bea3038b1af4afe2399536bf927a02a24c8e25e9a1,
            0xe9ac05a08fb567effc06aa6be09e0de71d6a11902c96de96,
            0x1593c41851fc07b747c2d412f6ef9d9912bb39e0e67692a,
            0xce100691ce985351f4727ddde06f05742d97ad83f4bb954f,
            0x983c7eeb96c34081627b36d4a3f9896bdf1bb459bf9ef836,
            0xd3135891fb8f314651b32e350a3dbfec8d86cd5a1786f72,
            0xd4969c9a3a030cedacbf13bc81e0ca631f713be50e7f2149,
            0x96c1af2d7bdccd748fd89a8fc1be2afe33b4cf68801aad10,
            0x5645a83bc748d0d5fb12bb469d9e3eb35951c00220020000]
        else
          carlitzDigits%[
            0xe89c4b3b91e229c2fd7b3ed2caefdd4d6fa8a4ce9d18bde6,
            0x88ceb7bf02b8f70c275aef62bd22deb528d168e6ad7013bd,
            0xc4584e3278a3087f34091984ab889d3b97f0c326857f364b,
            0x27cf9b2b974d4d1f3dc6daa245712c74266890c0f713b070,
            0xdf05ea39734982ecc3100bcc4d505d6ddc8644bb2cda393a,
            0xa742d1ff7df934f48ad916071155c2339125691015a28cc0,
            0xe400febebdc389c2eac6521925159dd6db0d69723a0b69b6,
            0xe9b3441f0e7b679df8a4abd1be3e3aa7582bac5029d63d9e,
            0x4964307e1d7f305e47876ff6ac09e07595c3820e6f471a0b,
            0x2530f4da3c9ace681076b5fb00ac85c56e422be9649782b7,
            0x20f7fc4d609d43de9cc43f3ca4393cb7d087b335718a45bf,
            0xb8a54f97c7ef0bbf7a8da58dee1de94062b662357ec668dd,
            0x6a46119867dafba043b2f27f5d8beed484ef01fb91899abb,
            0x5d0162dfbc2bb32fa37f80337591db5ac7397427da64a53c,
            0xab79f38ea134030adcc5d40aea4a426e80d9f090db55cc8d,
            0x7499bdb01d35f8a903a9a36d95866bf49e01b78f6b2cb326,
            0xd85195944ca46a8545e0feb53aacbd2b17619f89bff15e14,
            0x87b8cb48308198f59fe14f003e5131e907a48dceede11ae2,
            0x9cae41b70aa80f4898fb36a919660f6758922e3124d9b475,
            0x520a21e55a74daa48591aacc96d8f9b99435d9b00aa95c52])
      else
        (if k < 768 then
          carlitzDigits%[
            0x69232fa46ebeb27f998eb0afb91272a4a427eb6003b000ca,
            0xb8cfd301e279485726e4146e88bfc28d1f2ba91d3ccc5c50,
            0xab3a030220117137d1aaf8ed2533b90df06c0ad94f40ad33,
            0x663fea8100979a4a714bc5d9303a4727fb2b24f7c0cd043e,
            0x5398afc79d31603522b7f0ecca0ad1c78481798145f7c3eb,
            0x282955491fc5a8482ae3ec6c32aa1dcd6acd769db98e771f,
            0xd6c703b444d20f390729d9061c4a66e01ae1c0abefac7ad8,
            0x8ef558cc97ef1e2b01f67e2e6b7deb201e64b5eabca920ef,
            0x4b9b7f92f61d169f6b557157114d90f2693c7939eb50baf6,
            0x722b022b16e8659f71ad9e45b6b1cbb45094920692fc44d8,
            0xce30f81333d108253e73324799d1c72ee3bd6d897c5add02,
            0xc0f7a36a2e16ecb8967394513324d47fd14297faef0b4b20,
            0x2d427c735bc5c77030ec39eccddc648a5e83d563abf850da,
            0x9cd94d56a703d4bbdd59bb590b6e350f047ea2643aeab5c2,
            0xaae37c7d4fdf36f5d97a93a384f33d6bff50089126e302fe,
            0xeab6219fafea0a92559acc92936b485c496570a1e598299b,
            0x2ba3ffaf8a0dd5c60877658b26b0bd172c9f9450d45f3d9a,
            0xc1c73aee1a2d7b658b9455c00af1c6a159c4d63d506b05,
            0xd74a2e32fd5d69b7e6078eeae467eae4a783beb2c37fc9b9,
            0x9e56ee5b36058d683a2561bed94257664f2fe7b77b52bd1b]
        else
          carlitzDigits%[
            0xead6598e0caa97f05f550e99f55ef86f0141207b44966a29,
            0xad2be44b8cfdd25e21b77d4a5212039eec9bcc4d0c4c492a,
            0x101d8772e881ae8467378969fdb2b3dfea59d597f55c9f0b,
            0xf87cbe3b0502590d34da8eae67cb6ec0a8c1ece2cd0f0759,
            0xfdf7c810900f585aa2342927b9af47cd098be0666d5aad61,
            0xaa60942b2bf0fa85eaf46242a6d7d3309fabfdfcff605e86,
            0xc2c1b9c03fc69120bff2f1304d07bd74d44855c2d3069b05,
            0x7d732db81b97c200af0c2d6ad4f4266389020b630879aad6,
            0x4ae43d53ab2784e30e3ffd500964a6170430e3243e3b63a3,
            0xe404d3972d3e7dd1d40e7d124af0e763b9a0d0a35eb14de,
            0xe55ec92734d4c902e6546d56b91b86e2c90ef85903779f,
            0x5c53019c4d1e3b1d55d9939774c943e0e5ff22bec1f36aef,
            0x4ee799e6b4471c1305945f324c99cac0f8376eaacba8c067,
            0xc18b7be0a60daf0dab58d3d8de029f9e640c5f09c3801086,
            0xc5eed6af6e6a0d865baf2e0917c74a2253c31b2e97ad5c78,
            0x5da7f5046c0f1f7b998af9b5530040d52461fbc0824b22a7,
            0xf738d986e49148ef366474ded078d98904399b10f0e2d46e,
            0xc200a23e22bcb48ddadcd029183bb59d995f2618c5c67134,
            0xae3ec8ebc8e672fc914fa526b17246e8df231d03628d5b5d,
            0xd71c2ac21d311a2dcec8c0a7da735188867ef06044f7e9f3]))
    else
      (if k < 1536 then
        (if k < 1280 then
          carlitzDigits%[
            0x3f83481de68e121b29c6833f103962f878b8623cd11d47ec,
            0xf1cf4adfc22721b327ad186f7c1dabc1202b7e2504a390dc,
            0x8a53118ea6c23afb48e4c4e748978834f1ff07b9890ab73a,
            0xed1d52fe942f4b41039ee231bf57d99cdb7d466f15c4c80c,
            0xbc38778c1baa330300acdc28bbd782a9832dbdb1dedeebb5,
            0x5ded4d80b86502aba5a907e0e1846de22623cf0a4b8b10c7,
            0xdf1f96e843d07d116fd08794d36deaaf91f2cd9769b22e48,
            0xdf9e8a68f2075bb19b8f69f40e2d92490065a44c0e655ae1,
            0x78a343c7b2a8d60b384997d95e8703c45ea600851df94194,
            0xa5ccd8662b7026b011a062b17f251871b7a217c90821503a,
            0xfd04283b338219e01ffbc7de63ced5677320a465fd21b946,
            0xfb82b210c50d6946212eb43236001700ed02add516babec,
            0x94c63f887e4509e124b50ff2e180cc5282f14564e8b70740,
            0x26fc8718f76c5da63de7d9194276b41e3bce99408eca86b1,
            0x856780f7cf437dfb431857ba1d8b5ecdd8a4c66e22903d1c,
            0xb4faa23f14b989f75452e4032e7ba21345b269cd45f349d2,
            0x658a7502a66de85aa11fa4990ff626d95803f65c7a071966,
            0x19f61564cf3ae4e6eb24aff1dd065f269e2a89d16f9a4798,
            0x5a7b74609d3480ca56a669302ea1e98d85a1d61e0636550a,
            0x9fd237590399d554907239ca807344e32848adb5f4e98627]
        else
          carlitzDigits%[
            0xb182f08653983b94249ecb0ff4567e24e9d2290bb4fd8b12,
            0xe13f7ec2bc57bbf289061fd9ed57fd9e780b1744ee239989,
            0xe9d8277ecf4ae2e3f912a889d39e04bf820b17929858aa9a,
            0x6943ec5a713fa0e9f66fa9ff2debeecd9451a5561f37bfcb,
            0x45912517449a9260347635764011778eea2bafcce4358879,
            0x81142bfa16a2b32059be5ad814c6e17ddf7e04085e45b8c8,
            0x8cf5348714e0942c78537a22d6c27e7a63d38bd8f97d477c,
            0x44802e9a7e90892dae8f0c62afa89e734d70a245f4f04d40,
            0x5fe8d73c936dbd2e6ee79dce410ca8be35b4b7c8ff23e130,
            0xee06dbba3d41faf82b3cf3781d227dcedc87c5e322f023c6,
            0x543d29405da6d7ac572fd2ef098449c1f644bfa5eb0f126f,
            0x1a4f9e415a74611113504d77926b0629dee8939a9d89fe4a,
            0x8ed9aa1d737017489b8d760832d179a95f840bc8226708e5,
            0xfcbb95a4d2c52769581f77569615099244da3f8da0a90837,
            0xe30ca8e30e662cb6a1e18ae35faa18113501d6590fb96426,
            0x2a57de8d2abecfda1f414a2dd82d62e2a8a1826870f5e628,
            0x379c4ae3f4b31153af4d19edb49a11c130ad522bd88b60ca,
            0x1a4b7096a67836f7462ffcdb7e5f5294d03fb979640a30bb,
            0xf080ebdf4446ac823d2e25df1f9ddf0c40943ff2134d94f,
            0x763f980ddb3fc107d6fa2c33fb75a26cc3597973d860d7d9])
      else
        (if k < 1792 then
          carlitzDigits%[
            0x3239c9a98c04cc0cdee2d9ede6ae7194aab5265118f65430,
            0xdbf40b6159a63855fb19fb86084e7ae601736abe83dc2ad2,
            0xff73195ff51a130f0bea5dae75c9283051f786a8b4291b7d,
            0x4398fbdb8e4496cd8b38533e540f948253f04145559004d7,
            0x10683baa7475618bffb6be7ccefbea9b52d91ed995d24770,
            0x525b3bd4d17c9dbd038932a1ef12ba95b4583b9923afc3e8,
            0x74cedbead36552a708e4c11f35b89f0e1d30cd1b00aee405,
            0x1367a3a162cff53dd5d5f0b11df3b53d687f129dd5c5f422,
            0xf631a2c3709b4b2150274787b41e4986caab36b718dd33cc,
            0x961ffe41d020b6234ad730bc9b8870462743770349e9eb3f,
            0xf5b67977ae4b4a1222deb99f0e41284df92d5040e6a8e864,
            0x2a24f24585ed9eee3c57834aaed0ec12bc9cb9701851e121,
            0x907037702add28b6efb18c23ad52d5bee9f8a4754a1eef02,
            0xb76f6610f9d1f90d55dc89be67fbf02aba43cf9aa966eab9,
            0xa21590d86c07394fa212718d4987664b0d62e58ffc02be2b,
            0xf09883636090e00609779244f3e7532043953de12d959a9d,
            0x449b342c352af91894d3d31025e54cfd3b4d27fcb72a0bd0,
            0x6d9d2f801d7943b0b3dc37a4b71c22daaac260c02e3af1d3,
            0x96faad42c38185001ffdfb1c0dc027a7062aa95c6bdb7ce2,
            0xe7a3803565d13bef095d03920465def83e12891f351d1f9c]
        else
          carlitzDigits%[
            0xfdf889fb0c10da077979694364e8fb0253de9d67fc6d1a0c,
            0xc736aa6635aca8e8894a24f1b62786754a4127ff731707b8,
            0x1d6c6e47dc34c19c26282470fdcc08138e023940837dbfdd,
            0xb7cb2d63270b146eefd33d770fe0a4a9020acfa43c23a543,
            0xe52347fdd4dfded2e1565b0a84b12dfefe810e1fbf1d05d6,
            0xbba6225797ab3df2641182976f5f5041198980dc74d1afc3,
            0x289669058fc197b60717d70a4610a39d6992ef76f05f8d7e,
            0xe0b8e64c6cc52bfa7c638727a3fa9f7fd538d5b7bf5e5c0d,
            0x2353de07057e5937257dcac6671569c2af39d74ab5f76179,
            0xdff7fb117106da599e1909d89989e5214a33e580e6baa48b,
            0x74574a54817fe97f430aeea1e5030cccac5e1330838fa142,
            0x770cd353c0d96e9b3704155de1fdff8e782e0919aa821429,
            0x43cba29b0015bf17de83f8650fbfc32d774c069b41c0502c,
            0xc368083d08f2a1031c64465701c47e8ceef0d7f1fedfe8f,
            0x5b5f27c392beac3156b390b02a11119d8578f8e045ecf707,
            0x29e15089ec46100dcde110e3e4b077c1c2f7bf6ab8b0341f,
            0x93ce007970ea38e1d4493e47678c646617e440a769f56aa8,
            0x476ed96216e51ef000ab59d26085f96080b6b66aa02bf0f4,
            0x4b811d8c3e7eaff5eb72f2efd84b9e906518657d30d0f894,
            0x436a682a2f6d2f94b1c996337fec0bb551509f799b195274])))
  else
    (if k < 3072 then
      (if k < 2560 then
        (if k < 2304 then
          carlitzDigits%[
            0xd0a6230ee1aac3536bd02a9b514ad853cd4020480760afb2,
            0xa82170df8143af6e3396c1aabbd307d2f99bf364286ce941,
            0x60d4f79669b7290a60398461f8c29aafb6b998b772d0fa0c,
            0xb944f62e9169d99f35ca4984e39369e8a4c99bdae78f31f8,
            0x29554fd137057b416a089561696bc509cc706194f816b1a1,
            0xcad099ba74f06c27edb5664859f84b1d8b76fd4c8f245f6e,
            0xc79925022532f748a78a69f0fe648ffbd64bccd5571287d3,
            0xbd2e3dd29fe4c168b4be2e78d9cc4142a6e2ff2030bd75db,
            0xecebc969cb9da4937c367aef0d4daa49126ada5c5a7ae3e3,
            0xdf40f67fd0db81ea394ff73604dabde4bf408a7c25870628,
            0x3259f593907cdcea1e7f7736eafc59c1ac73679d9715644,
            0xdf5203ec625e3c5da3a95ed621c9efe21af098b13b9f62ea,
            0xaff478445717dd5a0bcf57da4a91d2d09f247aed0baa2fe4,
            0xd3931ff78637aee64a5c110216ac902275a45ac90e80ea16,
            0x172fbd2d2b7f019a45a5766187ad8a2f906bd1029ec1599c,
            0x45bb108433fecd3f910888aa591c6ee1fc314a57c4000368,
            0xf86cd5ccd4217fe32bd4b33c4afb290ef433f11f109dac7f,
            0xeb43a3cc22c830dbdd02eb65302f8cad44ad4d185d42de3d,
            0xa220faac28d1d35970ff4544f506430cfbbf1f07ce5d5c4f,
            0xae9d17c653b4243d1e99a0b1caea91d6a6fbf2874ff8d273]
        else
          carlitzDigits%[
            0x47178e94d2ae5a7e028829ada1087afaec33a227830a22b0,
            0xfb2bdfc2e3517393f514e6ed093c000f1bb01b081aabd43a,
            0x2a2ea288a28ef7d5d01cf70101ef54ada43cd8dd834514bf,
            0x3c2c84ad00817333b17567103fd74916fbbb0ce7bafd46de,
            0xf9187dc7b6b4123970aa18f162ac910e0493fdd54b4bc127,
            0x8dd9a799617f04b81e63965dabae3a1bae1de5b78ad9425,
            0xd7aa09fd5562218d0f49b7b5de4dac61d0e5f6b17fa9f2e9,
            0x660e9952746895b3001560824e65b210bb547de9142afb68,
            0x3d96c7ee4e074e6a4a4cd2ffd6189c1d503c660564204906,
            0x9f6d20ab16790197d39a0635e699ea86d3525578980959a4,
            0xd750b822c7d141c70e3b414e2bd9c73367feeda27c60d87a,
            0xc35fb62a23c88a1894bab0d0c647c136284007f973181747,
            0x6d12de11df89c306bc1638f88dc4686a15a3f562c0b923d0,
            0x26da0d7bb3d6a4a08dfa79ed8d6da6950e48c184538b3ca2,
            0x5d02ea3171d8eec3c95fd7d9445fde617d1b0cfd207d19a8,
            0xc8d6601f95eb7870a316df99c567d072c90960c8768eef6d,
            0x2fe774338203987e4fdf700a50f3aa9d11921b449c6d9908,
            0xa054e4a6e9022a74ed2b8d9f83ea95d69078b6949dd5f40a,
            0x8d6bb636650d1928373e0d2ae42a6820b87d9dbaef9f7e99,
            0xef569959aa018154ca37450e49fdc44e8b0ee099fc5ea46f])
      else
        (if k < 2816 then
          carlitzDigits%[
            0x9df40fc3efe38b43ba7c49d580d2517d63b45406ad58fb43,
            0x899da1671428f41c4b2a712389c2fc33bcd563c94d5fbfb1,
            0x64cf5e64bc798a543f711c76e5e0ab527c70c8c4ca3acf46,
            0x1efe13090f364d931d1e5cef44c2a8003ac08478d8eaca11,
            0x1ec6c8f53d4ea4e2bf0eef2e7d2f7ebf9da647d034e43fe8,
            0xbdaac03798d8bc161e9ff70596671601494c895715098923,
            0xe32e61bea59b992adbb6557917b4e4d9530b684bce390518,
            0x9d9f63e0b746540e504aaad93ae62c631eb5c32221bc19c,
            0xb5e2c5ef5e380a125846a5429caee2383dd8af651c78eea,
            0x77334d5d3a91594dc4415dcff0abd60c6ec92c127ce5847d,
            0x230f950d633c4799ce477f27ee2622c620daf272b1b9e6d8,
            0xfea941c9d0470c5f7e1d9e5ce1d921c070ae6c35e6ea00a4,
            0x9ac1315d2573b7744809cda7744f8024e53e413f7c0bcda1,
            0x9302f8f2bc28e2cee29c210bf35cdc86fbb15b97f3e4471d,
            0x6239e88895a98917eea3d419db9a0258017eb989da82daa1,
            0x43297ce02c14b1ad63aed4f3f59d8de78e1ef6420ac6f305,
            0xdfae934f57b0515dcb506a671aef75aa83fb21820fd6e677,
            0x6f328bf891935837930476e83cb1b7c975d5c00ba2e046ff,
            0x6ebcf9ca42cb47f5b891960a9697066a704a162d373929c5,
            0xe0cd2d61106b4cbf3bb3da98e6fcf8f495d318c807c35c76]
        else
          carlitzDigits%[
            0x46b12a708ec6472a452d27fafb997de15657afedabd7f3f4,
            0x5c1999336fb458552ef0e44538aca3ad5b6d91943bd0d678,
            0x26022bd6339219f2952673ac13c56fb9cbe4688bd063086e,
            0xc4b771dc5af19e72995996f7d9220a4441aa1d6dfb29cfb5,
            0x40ce0b658f7374bf27f6c286dfecd82356f2137c0e7c6b46,
            0x10afdd7dfc9e2f19abc3d8bc4635bca17880aaffb19a4728,
            0xfb98474bfad334fbd38d363d3f5e8c4448b27c23f6c71085,
            0xf3de71ae0791b6d7409ee1c360e7014494ecc6bb878fa026,
            0x504a29d645b63cfe293a2fcb6f2da98c5355f03e334e91e,
            0x22b9040a73ba8b03ea8524740a77028b616b7167d625c4d1,
            0xe5ca8cce17b90cd65657870781645e3d813f39da67a00fa3,
            0xe40b64dab99bcbc2e91e41b8de564bd1fe03a740123dc9d8,
            0xc9c4971b8884e1f762f4a4b1cde6425efa0bffb22950359d,
            0x69462c52cd3d80050522ed49af4164898873ce3e6c878beb,
            0xce1039101b922d6aa4660d9410179719ec172af16d2790ef,
            0xa43c1f230ee278e03cf91eda7ef191630fc18471bd5dfb3c,
            0xb3f34950996d8fc387a89c36062b2b0a7d79ede2575eb1d,
            0x849ffcb878068c6429ed0fa6cb409ce24811704620fa3e49,
            0x8aea7f37b7d19d013faf9a91409325823426d8e0e4c3c3f0,
            0xf1842d3dbf4db9f37f3d0714bd43cdf6d8df468f39ce2d68]))
    else
      (if k < 3584 then
        (if k < 3328 then
          carlitzDigits%[
            0xcee8d4b28c109484533904470bf547273bf77d950f1bdf55,
            0xc2382c9624d6cea8aeba2dd1fce6db39504aaff0a3082795,
            0x8d190d34d84bc18b2a842f12839c06bae9837a60c176a7d3,
            0xf6e92147b7db44b15da23c738e42b785143086ec7a83e5c2,
            0xcae0fc7773dd44cebd5c1b0634752cb938438db133d11f9e,
            0xc94e0f674a0b101168147898ac757c5a09b4e03ac7866c7c,
            0xa97b40039c25ae767446bcebf4d3151b449e8577086525ea,
            0x60cd65332d5aabf76c2b921fba4ad3afcd582816d058af08,
            0xe1557a31ad036928056b0f0ae30efbccb4ddc7329df6c558,
            0xefd50753bc0ad66de6061dea39aa74f14b2ce77461cca673,
            0x4f0fa924736fbd7ded0f37bd1d0600d16417ba794303e296,
            0xf7cfdfc6e511500b00f4d41c5f398a8e9128c71226825439,
            0x6b1263ebc3377cb8dfdad305180f0a1df71ed9d818421c27,
            0xd22128c1a0e9da8450c2472ab6934c3bdc1f1ad36e4d530e,
            0xf21ec2c40aaed23e2c8aa8b27380d190666af10944eee927,
            0x357d35b941459d4983608cfc96a8c5d59af59ef3988b37c2,
            0x93940a59725a2761e7c93b567bcf67e781e3f4ad5587eaf3,
            0x5e787852b4ea9c2a0eb35276754dc3b0110401eea12ddbf2,
            0xc99d9fb7be6d3f2aeb1f1023d9b9983e4dd460f18680d567,
            0x682cba2d277f758c498f4e13171d4a99922c9946966a57ac]
        else
          carlitzDigits%[
            0x2579fac930a5884be4e2eff75ca3678d32f9265c5856b7b3,
            0xd2ab04577b4a2fb14d995bf7478d61662be2a0b21bdd92ac,
            0xfee4d8219634915e01ad5b56740126f0d8159528ad2aaafd,
            0xf88e9f7f67d5eeb2a42115490de96ef6b4074e5516082f7,
            0xb2e9b2c11eeef956d8d1e602fe40a20f3d6d4a791a6630c,
            0x492bebd48a1fb2ff288b1b249305d8af8c13dbfba367c05c,
            0xb993dbd8d9314fb30c2427fc5979090cb3a971015add445e,
            0x9a9c82472037b67ad9f8e2ad1b37e78d784e3b5a1fc08326,
            0xce3e9ad1f8d03bc91133c7e6b9fa4591c46717237bbdd74c,
            0x785965c10fa5243688c890d6bbbb50e10794b7454463cfcb,
            0xc4ce120f8e6b16f03e14fc941176e05ce5af8097f6eaaed9,
            0x2fe47eed95d7d7de479e808ae5f31f9e32957c5a2c5d6166,
            0xa0c476886f342c1c6585950b9b6adb9f8399a0f6001eb401,
            0x684772172972a9f426ee48d3e04efeb0a373ad5abebe39f8,
            0xe6150b56f206004a360c99ad596745db0cfb62d6734aaadf,
            0xff58f18bb791f6248a72e1421ada3f35cbffedbdaf96da88,
            0xc38d234a248ce508e9f2fb3072868ab14b402ac13737df0e,
            0xcd9ebefa5e98c6f62cd03c46bea4040bb1625a02f1fc63d6,
            0xcddeb15237a644f08db0bc4a8bcea8390d6cf23c3f0ab962,
            0xb1e00fba3dd890d2014973f694b25e6a3a7c0859a13319a0])
      else
        (if k < 3840 then
          carlitzDigits%[
            0xa532b2477a792db613d7f008fe630e0a0987a990e62448dc,
            0xe5a9636ea925ba02893e0fd87f3794184f0ab759da3a29bf,
            0xc987c5b58a4b65bae42ea57f947e4a06b88adeb36d1ad09b,
            0x27490c46d1a6001ab6cee8342e636f479dfbc54e0cf6a30a,
            0x1db11d5ba4969253105575ed300e775ce8f7a8ddf95b82f7,
            0xeafc6debee0349611fbf04d1cdcef9562fda34944eceb857,
            0x8d37a0df12c8c224709a0162f883b9bda2d2c6cf8d657375,
            0x74e4ddb9faaf8cadb61111eacbf0990bb8508d47023a7146,
            0x7be3cb054bd0fd787fc15b51c33d3c1826749888c2ea2a51,
            0x2204d27da243b6e9c72aff4b1da70f819e65c23eb6f43abe,
            0x572559600ae652684aa8377ce19ee3ffa6606e02cbcb7045,
            0x1a2a9fa34fcc5345d9d0e6662aecd22976624782f1d50e72,
            0x87c4ca4ad3a114da9b45522c0bb5a3291f56668b23e68e60,
            0x8eb2b1b012863fa618365407911a0a8847f6101564c93435,
            0x1b4fec663c6b28bad19bb2b6c6fd188257d39a8c0f4d6aa2,
            0x2df384fd141db3de1f450ca1a82c28ea90c8b2ff3125a46f,
            0x3a20407dca9b2ddbe97d35ee7a9d244481afae39f4d64093,
            0x63cfb100e412bba542b0c6877a4fade4ef3dfc38890ba538,
            0x471fa0f584497b8523a0829a3906dcc7e7c96163dfc4b53c,
            0x89be718f2ca75f1486affc0b62e622f142e7ff67d018eb45]
        else
          carlitzDigits%[
            0x1a0b509d3dfe5edc4b44b6251c2f78cc40cbd2363150c503,
            0x707e4c4df3fb1dab2bbd925e2e58f4449fa7ac2ae08e90ae,
            0xcad171dd666d78a94018e3df61ab85b49b8f7138ee895f31,
            0xb11a6880ec5763124385018e31b6dd48ef05662311444b7e,
            0x987fa588dd3edd16ceedc47e42a0a3a681ae3067d43ee715,
            0x6801c970cc9700ad8a2f2d79379e57dd2e0217e32a9c93b4,
            0x1e2592a94dcc518dbfe074277cafb4286371b58581bc7e48,
            0x26c6cbaf103d53759d4071ac1375a459433527891660bbfa,
            0x66ae97ff1ab32f4419c355b29e7006255a5a32c9cdc96ab7,
            0x15ce10e63bf20ea607b8ba97cf4a994357081647005a57ae,
            0xefc44a531de3c483cc38b8db00c2914a9bf7c4c7ada8bcae,
            0x89ef290116d6e32c6bf209c38aa1d43113dc0ffbcd77e785,
            0x844e5e6478618c34a6b119a2d890923a4e10bcc6e27cfe44,
            0x97dc3b0d4f2b1d947e78dbd6400bb6a229ccb480c32b70f1,
            0xdb45f331b64d8df88b18d7708d262f345f29c35bb86c23f4,
            0xa6dab3ceac3889942559910c9f6c6e20d9944916179bcb19,
            0x663cec5ea737daea976f2ab8d454415708003051360c0539,
            0xd9fae4040d4661a97406a78da93e12cf456b9851ee50a39f,
            0x17548879759ca0bd1530697c2e0779059a3bd356454f9c2a,
            0xdf1b55cfd999869284cbd70b091444429dcabe5e2358fa5]))))

private def backward4v1 (k : ℕ) : ℕ :=
  (if k < 6144 then
    (if k < 5120 then
      (if k < 4608 then
        (if k < 4352 then
          carlitzDigits%[
            0xc9b8ff12c77041866cf18c4873c7432a83785de3cf751d36,
            0xc13ba44621c88680964213d06c6526fc944de2cc03370f73,
            0x3d8d7ff71d7cc55525942d128c0c133b1f42b2a37efefddd,
            0xdae1597b6395f4af3c2c3a068c6da29d014ac1cc3e32d962,
            0xd8a0d5781fd9fce94d43e3a9e4058c6cf9c88c7530551ed0,
            0xb15e00fef18a3292dcdd8e96027ea87f49ccd0659637ec39,
            0x29b660e39be5f636670f268a6a528411ad9c1173b45dd985,
            0x505707862eaa2cd47d4184bdd0328f8726b86bd6151db30e,
            0x476361a3de039f5670c8b5ae7586392b69bca6aa7d649f8,
            0x2a94d01a5e0b0d73ea0a8dd789d5d7e94b5965a0f5aea309,
            0x79fbf8b4d58c1dbd01093833990912be8c1d9ad78246a0cc,
            0x3597d937d28d4637206476de6d39eb8dab32d511f2d98c2a,
            0xdb8e22e6e3d931c6d7dfc67d06136a0d11dedc591c47833b,
            0x5e3da2aa80ec7aaed1f305befc4c45b9f6b71cfbeb1d1ddc,
            0xa21c1e4305bacc36b68288f26bca515fc70bf1bc4f0debcf,
            0x2d6143499c86b148d06418e9d8b775f96294978699fed42b,
            0x12b909974cb21ea5b3594a45f60f2b63ba7cc0b379966ac7,
            0xa65a585eb4f4555700b655fe7c316600eef56a69f72c7b6b,
            0x33890f99b660de41eaa572345fd59c90593861b55d604237,
            0x5c6eeb2e2ee03d97c1c3564abf516aaeb3a690019dc47428]
        else
          carlitzDigits%[
            0x35a990294526e6cd5061ba6b98a2edb76abd67685985d4f5,
            0x124c02f24faa2ae5c52961c6894e08e61174b2aea5e87288,
            0xdff7b94af6b3d55b0521619241a9b1707127ab2d3dae546e,
            0x6996adc47e7c17d50bded280d59c9f8d40ec7cd155d04c27,
            0xd7ec12af2ff6d3826ba4fe01c6e60b72d1b757b69e4a5d4c,
            0x4e7ff2f4717fe17c2b88a23dbf0f28e69c7abb1682fe6218,
            0x3a23d206fe25548750e4046d3839600de2ab030064e30c40,
            0x6bbe824880b9fd4bd772c58129dbf33da0dcbd9a89404da3,
            0xb2351c8b988693e8d08925d9746548d4cc770caf2a0d1b6e,
            0xc2dd3bc2a622003b9c8d58ddfa21f0d5851ab29f40bdd123,
            0xa09e0bf7f98aa65392d66d9ed37cf045a5a870fc25e46eae,
            0xaf32eba79337a29e76ff68ea275260d8db97b97f087119a0,
            0x50cef7aaaef62feb76a585ab997af557e3b901f4301de501,
            0x7458ea3cf95ad92cb7418a1c64126630a14db01af80e207a,
            0x1454d4150b2841b60789d96955b6f80a5661c46b76be43,
            0xe468d483813167c75db45b4253e01309ab9b2d816d339db2,
            0xc14ea6842dd6f9c0d1ea24913d06f772a542bbd8131957f3,
            0x2dfbdcaa9ba843e5a8fc2cbcc2fc52ea4fa292a1577118db,
            0xe2ee694f630564749c237f140b6f3eb70c2ecb8c27e3f902,
            0xd0c34c3579da1bff91720398b4fc6c95f9ad0ad6293113ee])
      else
        (if k < 4864 then
          carlitzDigits%[
            0xfbead6afe299841785d7c60656500239c5313958165c8dfc,
            0x67a9f1c2a8fdaff2fe066dd854b4165c4f061f7ce22475d0,
            0x19c8142d0a28e5ed7780aa81f1266d86218a07109ada7295,
            0x4354e055918600b2f49de985296a692597fbfb2e3c1e22ca,
            0xe633a95c8d9ed543604f65fb906d87602d94aee67f2f8215,
            0xc9f40c2ba8e29323003fcad05ef69160d370440dbc17fbe9,
            0xb1322ff1c3eaa8404fb8ba330a0793228df83ee394263e4,
            0xf4d87d027ea30f3faf4512a68570a6bbc470e7e4c5b8824d,
            0x4aec8f107b983da46ed65fd3426436643532d7e8b0220a30,
            0xe987ea385e4598e9072ec7079d1a3f1f5af1c585a606231c,
            0x7df576b0597580e90fac8c7d039645d3ce5b07646a4813bd,
            0xd9629c475c487af1ed901e3437ee55af3a694187b5d77e67,
            0xc7f94aa1b3f2d89f9c0c51502da532f9a454978aef6680fb,
            0xa0ad1dce72fdbf8f9916b45a9e7306d24d263cfd28298335,
            0x3b4cfde061f3e0aeabf6f28287c9d8cc7456941400ee43ae,
            0x28f7c05d97cf97df96473eb4d0320eb648f86bacf119c710,
            0x76634ae7c65f2b1386bdf7acb15cdd45acacf82a7299b8a9,
            0x3acc50a0a7defb074a66d2db7e87aa34001e003e348a2625,
            0x9b148a9e3c3813afc30dc01971edd250f5a14c6bd1f4a3cf,
            0x5fbae68d7e2ec50f54b90c24db0d6326826bb83bd97dc3f1]
        else
          carlitzDigits%[
            0x583945dc60c8159ee463321942a44e940d8c23570394522,
            0x76e2464bfdeb07ff3cdd0facf8194541deb8c4390e99f8dc,
            0x9a7ef0658641751441b0d23f645310d4cfff9b3a6289d03b,
            0x6d0ace8b9c405266232403d13a17d696d6116a03d444396f,
            0x8e7e6a0d41be3504aab9b453bb7cc358a1027d70d5b7d301,
            0x7b654f7064a514a9b7a93c70f7972df6d636ce91eba0f36e,
            0x993798c66a405e7d1820f435d7ed2b2e417d1382c788b614,
            0x6fae0ad5f2a85ce799454fc020d148490f9692cbd86707fe,
            0x2ab4cd91ea9b8e40996617619841098b434221d57ed9a7f6,
            0xe8ff967f4ec3cab05f1ea822e2199d575bc9fc70dc44b06,
            0x9d047e6a94026a0303f0cddc61e8c1418f3d34b21ccc7fd4,
            0x946bf6f1574852c3b033f63e6a0563ef9dbf0c6b1607353,
            0xa4d00d94bbe28bedba1d0cd6c480982b645176e43ef0bb43,
            0xd6e9473693be6d50cc809ad346b5b55a33e2ec88835b39b1,
            0x77854533f84c5ec5f70e5ff22d04fd6bdb76c3e228102fd8,
            0x87b28d2777f808948b962c0aa3571a1a4117a947d633ce2e,
            0xe581f9d4bf138292e1cf6518bed7f4d69409c751ee0ea1a0,
            0x692d37b289ede6c47fc4a2e38d8609cfe28b48f27d1a349d,
            0x6a7b1c6949c4302a449b6d26ad957a8f97538b365837c48b,
            0xe0b158dee097774914474d5dc07826536d8f2f99746d81b9]))
    else
      (if k < 5632 then
        (if k < 5376 then
          carlitzDigits%[
            0xd8762657ed6b7112b053859a9d4e646e814f60fa346d6bd9,
            0x2ed9e04380379fa6092fcd2b5ff1c19a9497506a2055451b,
            0xe079a7bcaa4dae16765f9245b6d2d8173b78c697cdded705,
            0x3c7f7a1529876959d4ac4eac6059e884bfd5e07ae4bf9f78,
            0x9c960c13720a2479ae0a619679c1b5a88d4166ea6c36a97b,
            0xe9e8d6ea8590c6e4103ddc4d6dccf7327393ddd1ec19dc46,
            0xc285a9ae375ee670f9fb9b118986a97ab64de0d3270b1f20,
            0x7d8fbe3dddde427c34ec396af8146b7a5a0330e1fd72e6d1,
            0xcfd1114cfb7fd4207e16bcc68ea5b4af073ce0ec74035543,
            0x2480f2f06ed0d8c42d6e1b3ac4933e5eb9aa0b8d28950dd2,
            0x73ddb995af7f60d0c626d6b82ad43d5e29a7680d9a375ca,
            0x1bdd05d8506a12ad8c79294448cd6a61f06548a759b5d2c1,
            0x4f0939ee17b316b70ab255ca6af52c60f77580686aaa1d62,
            0x5991b18366352f7d0adaf16391f39cae7d547e55b7c0d834,
            0x56a9029ee7ee3826fb77e2c567b4a4ab2c65da994c17d3c,
            0x5bff2f34c34c7bba838d102c011468a9dc2caae5c398a0bf,
            0x3723d0cdda656353d3a4af7c85b8aa0bd73cab1ce8fc8c44,
            0x3a3aa2922033b613d69ecc150a83425df6cca3d89043d127,
            0xc22bf6eb28ecf2785033a7467d2b479fcf9f2f8be37d2b3e,
            0xf4d80c40892ff03f3e979082b2d5707f04fe7ee34368f557]
        else
          carlitzDigits%[
            0x4b5b06a429aec4f9c10aafa23f0e50ea4c73dafba218a062,
            0xfd1cdd4fe49d782fc194b38f4cbaf5081933670dc28b4c72,
            0x3a47e260406877bfd66ec1853287502d289de3dc53c2fc3f,
            0xf63560aea8e5eb96f00825c8b1f54f8bd4ab00932eed0a3e,
            0x951c584495ae9a2d18ae008d5b5951c3242837ba422cd1c3,
            0x215918a933158c8ff6e422e264b659ab529166b7986a3420,
            0x1af602925ae20639786977e720884c6054768cbacbcc12c9,
            0x77fa78fa34fa1f740a5152f66a7dc6702a76d72ac52af079,
            0x99201cb86027fcceacf11c812e99e9d4c307721d8c07fe7,
            0x382ff2a8affbed87a9b2e67aff9eeb9831145c7e964b5aa8,
            0xb8c0ff9ac331dca531b842453ad977354b3ffdc73fc11db7,
            0xc6043f0e21e6f860a53b06b076a6d831964cdfc61318ff68,
            0x6d124e3c9e5246bbaf4c2f6a8704322ab842b14199fe71dc,
            0x8ae2215b0f650490ddd5bcff097eaadb0096c0dc0fbb7762,
            0xf0c091f879ddd0e20540fbe834ba2f817a1989c6b0330fac,
            0xb7865fb7ce8a09315a96ad9aae4ddc6f350c90416687eaa2,
            0xaeeb6b3d888dde6e0706876a02f3d65038951f4d5846fd39,
            0xc089d67c6e842d0b60819e4dbbd2a70793996f758351330e,
            0xc5d821301ccf99f67a5cd8664e0f21abe4f8262daee28d9,
            0xde57dcd9870bf95ebe210dd3f902c4898bcb6441e5b4af53])
      else
        (if k < 5888 then
          carlitzDigits%[
            0x97dc5b5327231042fcfc71dc13ea61477b35842e4f6fbd3d,
            0xc052be103d0ce7400b311234fa1dbb70fd888e7997293e5,
            0x34d13de23e408fbf20911d94ad90e2a25db1e8052d7d9b45,
            0xaedaf322678eed11ef465cadc0feb5e0383cbac0c323dbd1,
            0x3fc561f7d34d59c8231743b11de47d5dd841c143a83e3d7a,
            0x9d92bdde4fb97e362e5e4503a953d23e153d59b52459cf7e,
            0x67d3769ab02fb90295ef1e78e95505d4450cba414a09c5f4,
            0xa91d461c0e6be3eef814b649fe46775781caf7f1a45c0b93,
            0x2b44a46fd11b1086a404ecefafdf752d88f7b43e7e3ff52a,
            0x6c515f10f691ea6164694d01d020362ee892a994fd2180d1,
            0x109348ad797e969b64c5a62c443802c070fd13ea701186f8,
            0x32d3497dfd673f4ba8bd5c6f641d04c51f390c2bfa9e4080,
            0xeb7691d8a52977a14131c67371eb9494ef0e51f9d10ad9a6,
            0x6f122efe74732ada2263608efb27dbc9f0d5522fa324e49c,
            0x83ff628aedbf3d158af8342022e443f8627b3430d9c9f05d,
            0x65ad676085a7646f30a8b27b259f878ac647efe3ca729121,
            0x550b981d54946ac9ba403984a06993aa37ff999a6dd71e6d,
            0x9edd2a59912a5e9e9bed42982f3589092b149d4a54667877,
            0x18ada58822c3dfa47946f41912c405606a9e3695a5f926e7,
            0x318da3e444e534b8879242aae6dbb91796e093a104b073c2]
        else
          carlitzDigits%[
            0x559569604a6522684fac426bf79bc9b3c602cf276b56b060,
            0x9f7d9f0863f84871e250e8d5d86a91ac6c77eb823bb65e07,
            0xa7b3ebf2539c9e2f917a6a703fedc5693da6868fb1e6f7ec,
            0x78a16bfa22a19601b95e94e11caa0a8e57fa30e5bfd99c67,
            0xd98dfce37f637ebc7b855acfff1f5959740d5274091e5042,
            0xaf7521d5cffd1dfe1c7d9a4d42f409320ccbbc7b07da7aa,
            0x3a854718cf472933990da0ec911fefc7eca22e2046b2d888,
            0x2336f10ec547782245fbe2d36d931104245e5dffc08f6d3e,
            0x75051291ec5e82c162330011fef8d70edc2946df39d4b3cf,
            0x17bf6d8f61273d0690c26441aa46c3ff810c3df4d4b0c9b1,
            0xfa42eaf6b0597df63bd93f014d7b32107de0b9cec7124c9a,
            0x64536c94a8eb9282cad7d399d4760d503f08da54be00210a,
            0xe91c27e10d49e2b8e6beaaf1f2c6234e214beaf333543190,
            0x27554456e91520bb26c56905afc0ef1981cbf0a66de726cb,
            0x2612419c9990994d2c76bd8440e2c6bf6fcd2e29705d8cb5,
            0xf7b45212e6e2b9a269796bd453e96d47ffc23464efaa397a,
            0x89f93da30400fcdc4812a5a3502124b455d74ded0d48cbc3,
            0xe4713fbafaf48d19a67f061a8ba0e81bbeb1184587774643,
            0xc8ceb73063730d389df85d0940b0abb23a64cfc8c8ab2031,
            0xca460affbe4ef9f903130fac7d3a5d621e9447fcadcc3942])))
  else
    (if k < 7168 then
      (if k < 6656 then
        (if k < 6400 then
          carlitzDigits%[
            0x142b0f3ddd9dee598b4428a3263926dde0dc734a50b8a640,
            0xf6844cb0ee230e77e86d9b2e2cd9a2c7dd3ac62010a250f4,
            0x3b9270bc4465bbbe4cbcddff7cfb34d4057c9cbd7389aca5,
            0xfd06b2e9e45c2a1603c842dff88ed894f941648f1df4dc2e,
            0xfffdb208f0b8f11326967c1c52f0a2b7817334bcd5e4ef8d,
            0x687dee805b86a06cc02eefe1f19c038a9e1faf5e6b60d2f6,
            0x1b24985b6aac57e9a47032f637ae642ff7f84b8ba7bfbe46,
            0xe638caa6921a1fb4957e531c221959291dc59cca7fe05ce0,
            0x64b4b7a9dae69f6e18377675995e041b51de0fddca7918c7,
            0xc44b1c640ffc22b3619e12c137f1598db6fd9a750b43663a,
            0xfb9c31836d22f4e13d7540da87f82541ffa434b55fcd7ff0,
            0x895ab70d148eb54c5e2b82222ce2f030c4dd6dee557a73b9,
            0xc4373efdb8a88c30b23b0d2a8c50acc3d4f15c84b67c7a43,
            0x22d3430637bd0db95f311b9f43a3bb10281edae09e6add91,
            0x9d052eb6584543f9db1ff76f8d11ae32580146baa20a3be2,
            0x81c2af5eb7586cd7a2d2dd0027465215a56eb90a55644a5a,
            0xe25ce8d8ac89bd7addafbd787634df14f20699683e382d2c,
            0x79e6447ecfe6e096758ca4bf86463d77e3aaec30df9e7a97,
            0x427f9c46f925b0fff7696db9aa94ff0585fdf4b64466826a,
            0xc112729148942a5eb840adf450ede5ede9beaf657dff8f7f]
        else
          carlitzDigits%[
            0x8f9aef369d78b117a8921b0f1360422c6114799bb7b20d77,
            0x633bf9c4bbc5a0d2fb7e7db932b6a4d42b0f215db62ac5c8,
            0x99c5c55f8d536107623ab115dbde61565a4bc3504f56d890,
            0xb85d9c6af14170ff546eabd9ab7cfa059abb8916620f0d4b,
            0x3c53a5538b9a6a6e5056b9fa00c1a7d86f7daa47f3439a41,
            0xf6b475420e2207804830e2dd0edbd160bf519425dc4fba9c,
            0x8e6e39f9078a9cc4682ad6a2dd201dfc2edc70fff55d3fb5,
            0x74b40d88faec09e4a1790058cb38aa5b2670d0e787f8a444,
            0xbdeedf1527a07d193d519b19c41121163c5ef790dc832991,
            0x5f46c2bbac44ffd9ff3e8bf0ed1efec09c09c44db63431d8,
            0x4e3190902ba65e6ac6af8868dd9957cfee4c8f008a68b361,
            0x5178969068345ed17480d2f69b2df9af7f6d019c11fc364d,
            0xde230ae3f07ed4b9980462f4191102e98157a4c8a0e4f2e8,
            0xd0a22fc0da8416553851f74b91c80ed2517e3b9129393d76,
            0x910debe28af916bfdbc1aac21f3159b975fa51bd00607f3e,
            0x24ab80cd771f3d9cebc6ee35c2333ac538d343f1110005ab,
            0x73204b65f1371b83e77d469c92da0c4492baee2d7288f884,
            0x8a8c915c04e0bc874429c1df72f39be4716d39fca58f6fbf,
            0xb5093cadfc08b29c03aae33eb31cd72ad8814313d224a75e,
            0xb03a8d0ec5ad7d00ea91f4472a54032500ffb168db20e901])
      else
        (if k < 6912 then
          carlitzDigits%[
            0x9d9b6d91ce6070e0ae5ce6cb4b9dbd7caddee21598ab584,
            0x1ded064078320291765903f41c0e00e2aaeb06a83dc152ea,
            0x6f56b97674ffd215067c7c324b1d0e10932502ef0b28e1f8,
            0x4d8e3dc9b62d0f0b4aa33354db7a90e846405b11b0902c67,
            0x3cef4eada17e5194abc7ce716f27ab8af0edd7189c6356d8,
            0x49bf7ca479ec97fa9e0a1fbe93068a9eb4150baaa36d4154,
            0xf6e9d791ed3d7b436de42fbea03fb78b8029230a54eb2c00,
            0xcac262fee0e6715ad2ffee9d156b681d2b2eb0ddafc22fbf,
            0x243a92be889bba51d17c66bb734c4f5cfc7b2bf7dddd8d3f,
            0x4918ed456a31b231aaabb083025e5189c5f1b33a485bf4db,
            0xaad6660fbecb6db36ddbeb91c05e904f4dbdf08ff413291d,
            0xaf5ae10f8c9fba964bae130a7152521b829b286f387e3154,
            0x4084446de8fb2833ee6f87e5c8128a6fccd9e476f39cae01,
            0xde55b22ae177a9cc05e04c73e38a60babc7ff5629d36ad38,
            0x1095a4d6f103427cc61305217992d69a4a96e18373d6b321,
            0xc6d8d5f25b31ac87e6fbb54ec3c877392be51df26c7e5d5e,
            0x402db25635a28368ea0ba0f0c5c571f4404063eaf705cf72,
            0x2ddd5f4b1c83c0e8266a25bad434628b9383f2c1a6fb33de,
            0x53fd5171172304ef1c84ba730bafad750c4ce82c2baade02,
            0x5542a73d84d798cb31556b8ba40dfdb478658dd4ba670958]
        else
          carlitzDigits%[
            0xfea8cecab8100fc5b8fd7a44a7e5d33a67fffd3abc039ba8,
            0xc6a338483c189960d30a1a9004a584b75e48b3e4ef02d740,
            0x5d3dbfb41874c113a2d43990aeac158b09235d23a3bd42d8,
            0xef5917c2f8fb4d1ac8279d8096ba7c9099ebebc6512dde3,
            0x1680243d9fdb49c679671f30746a4de7bea5080cb6c5154a,
            0xed961026042bf653639d3d9a3161d04cfd35909216beac7a,
            0x2c00fef197bbfd4e07cfab0b3373275c36950a6b6c7041f0,
            0x30dd36bb28d428eaef839387ebc2e73fcd190d75969b4004,
            0x98733a1a392419b875204f20e4f1e4fca85df0c2dcef81d9,
            0x8ff421d5ca02c86d461961a279b017078990e1fdf3eeb6a7,
            0x56af7144cded82fe3b0ad1a08f031ef13c7b32cba3f480be,
            0x7942d5d0f61959778f54246cc57bf78e3bb30515129a0c64,
            0xd3ce23b921d9b2ead9acf8f92973236dc72e0f9aca442ba3,
            0xc2b36cb88da331e312a0683f031434ac7972cf7bdad6c2e,
            0xd29ab547a73fd2334c8920d503d05011072af9b8400ee2b3,
            0x152da03966d7a54c44e5e47536a9d9a892f24724d84fb666,
            0x5b0f02e94e0200c56da909f4868c4ae68a6478b84bf6fa91,
            0x563e9944f6e8511b0c2552be4345e1d029958bec722eb7f2,
            0x73807f8d56563fa64a23f3955bb69f184fd45fc92560ca07,
            0x3ec68ae9be9f185cbef9e16ce5dcb4570c7187c9552720c]))
    else
      (if k < 7680 then
        (if k < 7424 then
          carlitzDigits%[
            0x6c4dc960321685a9feaf147dab91bd827e7597cecb4ab062,
            0x5f3f939761f86bc19b904f466da83da910612392e1ff7e45,
            0x8e188b1391aa9ca5990b4f5008759ee911952b8b69e2dfea,
            0xe8a10b9d2aa09f9878de944f10aa014f745e34a18679e9b7,
            0xe8c930610b6678a293968aea9748597136379a8f0757770e,
            0x26f7d5ed893cc25fab44df3dce3bd6ad18f4237c5065076c,
            0x70454826e02b2b478aed902e1bdad1c2f6a67631c4b828a0,
            0xe377b045e756f5604aadddc3506f4cc4dc1cdebe588d2eac,
            0xd15a4ad141d5a4e426a822ffb10d8aee5495863ea3439cd,
            0x833a8808782e0b0fd2938c63521e62c320e0f17ed408d70d,
            0xe6d2f117915974f77b92a202b8589a0d391a49116648cace,
            0xe299e158bc09915a85977e5800d6ead7f50ebd6056034189,
            0x49f0f59c4ecae315e294a09994667d86552bdd71ce9b7593,
            0xb07fa070597d90dca764ef2629d1f8d9874bc8ce04073fab,
            0x44d04a5e01915054c472e9e4709ba611a919a945e33584af,
            0x9d2c0563342249c0b3b2c8d7a5d9f962872494d5cff5bb4c,
            0xd8a23d50780910410f354c203625e3552d8cbffe566df43,
            0xf4676e34f8280d8d3d9d0346bb40d9ea5a300f4442bdff47,
            0xecfcc33aef4e3d9e1eebdafe445d344c35e28838d0323e51,
            0xa5263376b14d66d0a71eb3911df6ed09196f477abfe03d22]
        else
          carlitzDigits%[
            0x854c50ba1f03f6a18ef9d1de89fa2d63779e845d2ef57d5d,
            0x8b842173130ec3ec237a9fe37d62773188da24e6c5642b09,
            0x7481eea37e848b1022f70882c338b2b238b09407d9b5b94d,
            0x96f413087374bdb05ddbdc89c4f524c428aacdb0aeb27831,
            0xb546a2b81d4c8ac24b0c839dcdcd2c36582dc4662b8a32ac,
            0xdbaa849e8d79b456289f8f0dda78d604a1768925e436c9ff,
            0x6262ebe6adc1b132f3776e586177f7d3a605465c663af131,
            0x49ec95270a4be5316806b8cff2366417bd6bfef0d6df1699,
            0xb8495470554220365441ea6eae2868af8e1bb3863967d2ca,
            0xb871b1d7e39db848844455a2c07ad54ce9232a3df93b892b,
            0x232f8c2dc6fed6182c472da3242906c898b772de718e2747,
            0x34664cb7e137110315ddb09f201bbe41843d44383085c8f6,
            0x7314716c463a35f94e86c3bf5957654425cd0dbf840ae9a9,
            0xa30588cdac4172c463a56231fe8fde78ce217ed3fac4548c,
            0xd47d588978a3c71352a7f45f5be1c286a0aa7312d584e9c1,
            0x4bc128d0428480edcea94ff01f8023f83e0b3f89abf9b0d3,
            0xd35d96404558705de3203fd78ba8a2abea6cdf83878c8e07,
            0xbe638b87b1b6dcda93ea758420b5bb897706468f8561c8f2,
            0x20b165a7f2b39e49593f5611d26b00d1538631c1af79cbb5,
            0x20c8e5675ff982b6dfc51ababfa439ef347ddd270d2448ae])
      else
        (if k < 7936 then
          carlitzDigits%[
            0x4ad389747ebf5078ac88d3b9a503e48a845e72852349a18e,
            0x71d5df85e5b9503b6ac42cdf92bbbc0cb628df136488240d,
            0x72aa42d522be31ddd442f1812f13886df6dc7a5c3143b435,
            0xc82de0fb989c7b75d1b4c7bbb8dd46b9dcbb339f0e7d9b6c,
            0xf0dada4127bd103566f538951a49108b041d78734c35fd2f,
            0x21412b598ad7854b5364d5f998b8e99a2adf96b859dcf789,
            0x9dce0009779a0d610f99db000049a763726c34a695e3c2a9,
            0xf6abf921d462912a08e249427a19e59039b6396b522892f7,
            0x899613ddde23fe6f4b4e910810e6971c78a856ed6160ad05,
            0x79ac1b2e04fb5785c5857e5d1fabcb0ff2b5df4890de59ac,
            0xa5c8e3db981007a5b2f84a4fc0c24f3613b14d8b1f18dc07,
            0x423232f839befe78cfca28900524a5722d4881ef273b473d,
            0xad29eda3d9494212adec2da8c844506a49429181ac3954dc,
            0x21d01d5ecf5864f78fda3f720b2927910b24f4946863e0e3,
            0x7b23677034d5b0f0894f5b83040f6efa3c508ad0a6cf1fa6,
            0xa156206793abca33b358fc92336f0c7a856d0070c67e6b3e,
            0xacbb63df882fdc9e7b6692eb3ef3c552b393f77e7042ddb0,
            0x604c4592edadae7efce988ed8a3ac287bd58d9948019e905,
            0x2e43aa2ac117495c25eec834644f6b42b9e98dd2816f6e99,
            0x1417515ef7095a455e30655429e6d4594a1de6daf00ea15d]
        else
          carlitzDigits%[
            0xcaee49a7daaa29718053b290aa7c986fd52c3096f653ee6c,
            0xadc56a3d8c43d556798eda6a7eb3e199a592536b8855f5fc,
            0x902154ebabd6ac7e7c4186d9e53af7ce18784116e8d9a301,
            0x695c8222155369a547ddce8ae6cde85aaf9bc6f2a7865a18,
            0xea37d256ff02727d6216dd95994125a20d3766b17ca8ba3f,
            0xf3d083e215714b46dc73a9429bf38f2727a11d04bf2e1c60,
            0xc22732ca243a8ca08883c9718744867df14ba0df771a6365,
            0x1d28ae925b5ec1562d98307efa2475a37e428022ce7112d6,
            0xa6d76d46f7acb4ba6ea47fdd8ab333c11bac8fd47fe32322,
            0xa5e29a723fd93cd9254293c3f4fafed9bb3c8b35a1db0fcc,
            0x22696689a236b08f34e3dd6444b7cbb19ae0e7d158bbd624,
            0x52fc0791700e00ad5b29a895ddc97c63cde756b23be7e284,
            0xb6b7188e7477d09a091951ce55291f705d1469696b29627e,
            0xd78dadf78e247f51aab3d20e5daa96ce673c40ed9a7021b5,
            0xd62f952ab467739f49b5a643173b8a20d2f55b6c9ca55074,
            0x762b5324e85f99fc760ecaa7d3149aca54546309a3f8e368,
            0x34a1d332ff655ae3d1142a8e693bff8e882cb71878d70414,
            0x5bd1e23703a4f7ebdf4fd6f50457cf7dc6ee265bb4c15f23,
            0x52358691f0fedb8ff11e45dff64845f1f72b1fff095d654f,
            0x719324277bd843d4ca320db2bf570e5e407ffd44332d62f]))))

private def backward4v2 (k : ℕ) : ℕ :=
  (if k < 10240 then
    (if k < 9216 then
      (if k < 8704 then
        (if k < 8448 then
          carlitzDigits%[
            0xe4c67dde3aeb5910a451909ca74f9873b924e02d755f2a5e,
            0xa92d70499303ddf653f76a0be3b1c7d45e91756cf8664de0,
            0xd078f5e4ee3f28f174b196f3af12ff8eeb990a55df528500,
            0x3756da3169799941f4c7cb18e2bf711ea3e5ed3ad0ced099,
            0x88b771df090a566f6e1fc10ce95027c34e336288f684a6b5,
            0xf62087035b7037a6ab743e4823c7370ebb161d558c38d9aa,
            0xc130295836a8f2f0cc6a3f913885833d87499ae293389356,
            0xedcddd6c1cc341f536a43ed4c3a40e6b9bc2a22227316bdf,
            0xcab57ab3c2f4908d2d3d0f8a17a65d109aeef45ef39643,
            0xeb8210bbacd139dea14f2b5674652e117e678f4b3f971078,
            0xd19da69eaf6020d3ae40e703eb599eddaff86f3b9d716eb,
            0x9f1f0dfa56020579b4f96c8674c9a9e4106600bc1dfdaad6,
            0x3f1819f1b75297a90872540651c9631052b7bb6a162bbd72,
            0xbd9e6ddfd62887630bbc1312d6fc90f774dc443182405776,
            0xe9ef812802fba781759b5e5bc764aa22739fd29698d67f14,
            0x47a336b4cf3c86ff2a8c4d2377154cc32c287b278329a28c,
            0xf2e3d6faf3b16b4f8c04678f66780c0cea233d1fbcdc7c75,
            0xbbb9a39921e87edcd936db65389f42bd84cd3cdb96c2682d,
            0x402116cba880236fb195c5243661473ded23083f81edee4f,
            0xa95eb2465220ec3ed0a350f06a55f18d0415738c476cc58b]
        else
          carlitzDigits%[
            0x618b9004a7fda37ab68eaca8b50668fd8432826722cc01f5,
            0x7658dbdcc33d41730c541a9f837db78f2037330468bd246f,
            0x4a8503c0035dbd81da1ad10d3ef3384d2b6e765ddd47f13e,
            0x643480bca8ab62fe707e6562779a4269f1eb1a7f24ed873d,
            0x505f85c26b24ae3322b168eddb79d0eaa7fcbb5e4748db83,
            0x30dd51b9e4452c0ffd65307446bdc1a8e2ca966419c7b5a2,
            0xd74402e671462e51b779c264ca89c0e7f9e63ab025c872ca,
            0x9f29d9bbb40c513b00bc720e48293810a977722d652ec66a,
            0x1b924fe43e52ff6f0b05b01013f9939e6fbc53b5b0a026e5,
            0xb528b4aec0f6159bcf815e4936e82b2a939e93f59a0c5f1c,
            0xe628d6926d10d1653031494773d59f04b736ad98ecf2dfaa,
            0x42762340294490f0f71bd5f17207b2f25a4bdfef1b3ab74f,
            0x2de9fd5bddee4313ab322870811c51929aa25bc3ddbc2fd2,
            0x91f9ed4387edc44bafcd380a88ec259912d0e5d439e357c2,
            0x750073b99bd52af731534f1624ff0cb77c638c8d3515095a,
            0xc806711e2f2bb47288d0ee99a7551c4f89161000c78fafef,
            0x2ab6f0e393cd8666328f392be231c155be918362b445f94b,
            0x40a8a778e9c2ae5863918ccba5d2d56618b940d5671fd200,
            0x1e7e860de5d869c35600cb50e28b7d8cbb7996c2f7fe4019,
            0xbd56e7d1e6035d778a06417a7927a74988dee63a649ea8cb])
      else
        (if k < 8960 then
          carlitzDigits%[
            0xdb5c72ea6ca2cbe0bc7bccd5dfe8d5619f9764b04d09fc32,
            0x87ebfc903f2c92c0b7ac0a2ad6280b639db2bf969404744,
            0x6414bd8b3bdb0e4e368b13f09740b7627f70466586fee14f,
            0x5edceb3627729dbb1d169dcd44b332e025cac028d8f28e90,
            0x9aa7ccfd8347d0df0f331b694d9bfeee9d8b430c2b783eec,
            0xc502933f56f8d157b49d3909c044063a094a393187abcfe0,
            0xe0626f2cb0bf8fc2f3af7b1946342fddae04455e6e1229e3,
            0x39bff72e8a0a62b6e080b3bfb4de1a672c6a86f33b98cc9b,
            0x5c776044bd8330b6d467ebc8a87aeef39a05a7763def4fcb,
            0x233078525190166bd0551dad808fa4052ad6adfdfce79529,
            0x1f93e63d28ede4d964c59b20dc300ee350f5cbc7105ac438,
            0xfdfd47f4c2ef3a5f665defbc3399c8404ca9923e44dc508d,
            0x73f8518b2636b9154d6cdd2b5f730da4072cf97b1d8dbbaf,
            0xf90496e7fc4ce22ec22e80d8b3f8db85e4a15febefa4a20c,
            0xa138c08853a0cd08f0f9e451cb8b23b8c1f17c91d8fad915,
            0x437132d0144674acb52d7efdc58625d83e5d6622abd5d122,
            0x12ef9d1853186eedfb30be6608ec1e2c29660993999b1e5a,
            0xd7c88a8e33c1564e90cc4e9014d9be19e345600b5de76ae8,
            0x4aa89bb4d293f6cc790e35cd9a1e0be14a9e0db94bb99bd5,
            0xbf0aa7e3db63dca88dd3fa90977c99cfd79315d00af6742a]
        else
          carlitzDigits%[
            0x4a855a80033600afadad51f0838447dfde455f0baa4f327d,
            0x99af9b5f51245e3d884051d4582db2aac9f10f9c21b88660,
            0xa7270a2fb1f293bf9dcf65441e55f3e94dc7788fe3e5c5ed,
            0xca1d58f62e41f8e9803b525131e0d5174ba0cf1f899bf95,
            0x6f8f9be7f57c0ab8d5e742970ed8794456a3d7e2090c5266,
            0x16d7c4fdef3f7218ec40533a383c548e88e4cbfe304da773,
            0x7a3c41a0f2232f6fcf8d1c8d46dc2b43882a5437ac8a6087,
            0x2a91117266f13c8e422bd15b7c6baba4f7bdf1b8878ed638,
            0x311ed2c4e42a82602273a11237f2d2d5ca717cefb014f54c,
            0x4ebe308d99b4a707cac15c548ba342d143d5b689d288e9cd,
            0x8b22f047d7598cf770d2a303df5d4e20155df97536df4b26,
            0xe1bdf430bcc591d2d866dc59d6d4f4165f01365f3a10b59c,
            0x39969619495c67ede258a743a9a61df64fea1153bb903b93,
            0x4d521845dd37402df41d6eb8b000ed7398c5a8a63fdec88b,
            0x1332d5dcb596d65b144c753eb0f0f405ed9aad4267b38c29,
            0xfd546c8bf203eb62c33183dc2bc4e57eb32294c5cf377ec6,
            0x8da72f6315bcca0c6f9bf2a3318283f85ed4bcf6c57a037e,
            0xa4a40fb0fec70e922883118ac968b1f39db10987d5705e44,
            0xc9e11f14ff41bd2e9ff2dfd241bba7e8230af168c20a7b10,
            0x4be7f4738e4633e20b2683475d627e619c2a405fb9f62334]))
    else
      (if k < 9728 then
        (if k < 9472 then
          carlitzDigits%[
            0xef20cb83ffb192458ff51149e4da0b21f3229d671f4f9eb0,
            0x46f5b7ae31daa1d0f89207b005a611b41c4caaed03364b9c,
            0x2d802d745e934667ad003e06b7a43af3c7e2f920ff3ca0d8,
            0x42e6154237c374f49dfab9018f183035140ed1c41e33d803,
            0xb4831bf5cad71ed1d9475b1f14df4e3c3ddc0967b00719b0,
            0x91be2ab7564a35f3765e5096f87bb872516290eb977e6b8c,
            0xacb37df5969590ae3ed6cccbe8d0d693669de16cac53f1b8,
            0x906936022bf1ada1e2399475e652f5d6a91973b7b21ba80c,
            0x406f8e3e3944b90096d6886d613d76f6b485f322b687bdb9,
            0xb9b4451dda09947d4231259d39ccf5e00a10e4cee9d6a389,
            0x6a335e042b3f5ebf6709d4acaf1a42ab7c3422edc3c720ef,
            0xf393d2d8c9a57827d0c4d47eb3796f0b34b7290868a54c5c,
            0x8abae311622e7374da86f50d278375ede14e711cd046af37,
            0xa025bec088c38279706d4406be7c47fcf5af08a3f62db0dd,
            0xb9bb3c087be6a31cadf70ef1ae4f0d186817da04372cfaf,
            0x3809c38994e553899d6629e978b19fe042b80f98596b777a,
            0x94780b7e53ce048daab94f64870a87e56aeefea4278adadf,
            0xeff679f21697155e0caf7d927329c5c05d472b2df12b40e6,
            0x999989ce0e5d6e55ca88108b9ea59922663c6735d9a01b65,
            0x31ead1293fef7188c1996e2d8edd4a6eb31a53c499b157b4]
        else
          carlitzDigits%[
            0x99532a92f441e0930e2a8e1c4bae1e282806761f8b4d655,
            0x54a700764bea3779de096ba6e44d5d622b776eabebc092e4,
            0xd79259793587d6d504fe69027669c4e019852c29e0ae9c76,
            0xad952588de79c79f2aa79127d26e982e4b6c6679c0d0e3e4,
            0x2cac3eaadf76038d77bcc668af4cca1cd285962091927724,
            0x41a3e1e4170c72fa688bffa63f0200e89452429b8359226a,
            0x36f1d381da55758fb83486ed11b82c0a082c3f10a6f04c3e,
            0x42afa296e0c1f68adb1fd875397b289deb6dc59f86c192bc,
            0xee250cb0e0f8f24f10d2c74ab72a4929f2bb17cf976d92ae,
            0xfb185c462335803be4bca0cf6b72b099a5bb7baa4715c1f3,
            0xad46364f286b9d31d590869fee55546809e0e03a362f6e8b,
            0xae4272ff90b1d69e4566666ab491aa554199af7f4078053a,
            0x30e097acaf9fa93560638183975aa9bf1098821446107303,
            0xf4724222dda0d94c35a38fd167a7efeea5c5d81ae3c73c39,
            0x82b6c4946001ba676632b1eb596615394cdc67f37f14a7f9,
            0x93e0b22beeb037c453fd85412beb63074771bde76c2ddff3,
            0xc21ba96a2b968ca8cd121c713a86eab46347beca1b186b44,
            0xd08ff8d1950c17fbf042a24c9744e2a04c24c03727833d5,
            0xeaecd149a388c405cd6dfc230b26af5d1664ad84233b4202,
            0xcf80d373c9d760e32970cf4a446f9eed7c4a0faea8250f80])
      else
        (if k < 9984 then
          carlitzDigits%[
            0x8e3aa4f7bcf85bb5a3d0f503905eae1af571294de4f18c5e,
            0x63066394b11f98dadabf4019c6974b534a00104b822c8d64,
            0x297b744b88de6669ecdeb453d05e64c6b30a8b934b914297,
            0x5666a064fd94000ea5152cbcab81e9fb9e0fc62e2f7f116a,
            0x4e33b8d9e49c3c43b04c8d62e03db6c868172fd578999ae3,
            0xb9ec3bc2d3c22e43c4bc04dc4fc4656447319429eebfbbb6,
            0x8f1b248b08c4c69442ea8f826ac04f3f9dd6dfe64d532bf4,
            0x248f7d16f9c58e5ba80501bab0b8fc52a011bfc716f57a47,
            0x2bc7831f33479d00ecc99f63c339bc8c2f06ae38e7933811,
            0x7e56b7564430ac307191f2a5d516c975a0b45d528d62492,
            0x78b519801da626ec8eae2f6d618c47aabe566ef1cbf1f291,
            0x9f51910965906421bb003d174d28012f607ff19e058d163b,
            0xae57ea2691d19d6897a44c180e01aeb902f52dcdb4606469,
            0xc6b1eff07aa2ce57382374599a3a07ab63a62d1dd14953a5,
            0x52c8c4e4f8ffacbd65e6aaa05ea0790654f3185c067543f2,
            0x106737ede66e0c9eb1460f22fc26709400a6733b50cd8724,
            0xb02a48bef79722bff4dd3bad9b9db1c2bd2ee02fda831098,
            0x6a35910524d6313d4825e3e37f5f61243e8eabfd290a7929,
            0x97027e9b0455dbd34310c1787415d617d8a96b8b8dc4f47d,
            0x54fe9e0cf9261103d6d1845a835be29aa0e27426d901d739]
        else
          carlitzDigits%[
            0x2e0fc94d20de5bd84545ff33a22364a008efa25cb1efa63a,
            0xf57849dbc53f2aafebedb99fd05a9c44fe3a082aa88728a3,
            0xfa13b1e504f238204c89f4d768db214478dc633ca60cc021,
            0x2d0216cb647cf3e7225761a1bb20d8dccb89488b3794278d,
            0xf6f9cc0dbd21b1180881644a121a42a823a9ffc0db04fbf9,
            0x6ae9006016474b6fed293b68cb95d5fae669d6b12a28b01d,
            0x19a998e74b08719582806f64fc2cebace2670f81399f8e24,
            0x17448a5832491126958367d82e5d0e89dfe6ba094fe6e862,
            0xbaae5dc82ade37d09949575590d108ca71ca30c5a909d285,
            0xef488f62a6e6a2afadea62a71604f8acb699da3b025b4db2,
            0xed2453927682e682d0be80d21ff0a17ffb1ae48d6c2ffa3b,
            0x8d4d27f90e14eca471033d82264219fa5ed148ddcd66a748,
            0xc47a7cf3fd92094c2ae70608898096db71d1a1c476fb394e,
            0xb1f1bb0c6771cde71f63df8845a73fde231ea748bd8bad51,
            0x2a8687b3a746f3f6cf2b6fff3d36df1a1d2343f934842e0a,
            0xa6fae70ef0786eb50a5a2f062a53023215cee9c88632cff3,
            0x62ddeb3abf8bafc2c53e4998f4b4ded9f80256442216a94b,
            0xe9a3b524096e671b78d8b953b806611e966bfcd3ff95849e,
            0x217bd4548dce60fb57a6ebdbab1c64559a81aade246efeca,
            0xbe315a12bd9eea428458e9f7b019268ce963af3073f98d67])))
  else
    (if k < 11264 then
      (if k < 10752 then
        (if k < 10496 then
          carlitzDigits%[
            0x71d5a0b066d7aba8bfae3f7b3598f980d62f7787ab7fd254,
            0x9e2a95866ac071b1de7019a60cafd32878f52f8b65ab0671,
            0x9f558aa8d2c29135988773d420a902d934b5e6ce2e61e6f6,
            0x22a9b3b602b817adb937f5261554089859ae274566e98a54,
            0x944d7e65d76f10b4bde1cac47608b99db53592d702e34a52,
            0x251be0ed73ee749d33c4aab64e3a409e80a0535c517ca54e,
            0x372c49ebf8031b2b78dd709ef85e3442eb3eb22890b67089,
            0x9a69106da6befa0e4130d6e74c1f1894249ce8fb310be734,
            0x631a1ef934063a1803a2e2337656dc79dd3d5887ff848add,
            0x73fb908a123b1f0f12e5443112d4a2e6a1c0781dd796fad9,
            0xd6d2910eff59725651172f06fd52de07cd2139f907fc4d47,
            0xe2c17ec6bb6de532dcc7a1995215bc5af5011c55261a0196,
            0xe9d846270c20610bebf6bbc9c58e342e21cbc53192554b94,
            0x317d3044d5fc009b354a6bafabfee1559623af064ed7e80b,
            0xb5720cdc479ab477a44809d35088e7182bf6ac38fb3d8b81,
            0xa48456d2fbc3316271b1b2dc51f705455f71c4d11fe3fae3,
            0xaf924150fcec42c3d32d8c3080158b88cd577fc5d591b0b,
            0xf44c6e4b3d1a0fb1ac930a10e7208ed319715ba51f3aa444,
            0x68c06714933a6ddc0d105f64c6ebbc283fcedd1090f33ff0,
            0x6ec69477e44beed293298f772d9a3e151aedc621bd38374a]
        else
          carlitzDigits%[
            0xbb2420c2e0422e61b476b1d163e7516c6ff4d47dbf163875,
            0x8890a64d1a4cde1c1f3b5fe3d703bdb1b4d6d1ebc5472f55,
            0x34b2dee27c4f8e7aa5331bfeea689aba7f508ee60cb44c4d,
            0xb2f7ff155f029db15dff192ec64822b03c22a2e0c803f390,
            0x1307aefca248bbe47f28bb629df2acb25bb544203a46215e,
            0x995ac8868cd8465550929e0fa553621d65f41951b51d086b,
            0xe79cf9aeaba9aed2806e4b19cb978597dc047a50763ca525,
            0xc991e6494e27674efd20ba19afce09dfbc2beeb1b5d6fd92,
            0xbc735858c1c040a7a65be93ba97967639a2de256184f3acb,
            0x93724719cf936146346f991e00f7e618e989aebff81b8ef7,
            0x18b35f7df13c05da03c785a8aa2766bc10e70233705bc67c,
            0x3e0249a4c7c71abb7f5d710e70dbe242c9bc8028ba84a0ff,
            0x2a78d10084a3334743c7d4ff65c7fe64534d217d910992b8,
            0x450b00bbac71aadb82daa2eefc37d231edd9501322a4f00c,
            0xa8b9d009392fc11fa889743593794279e1d7fdd2d3a4e4c9,
            0x42753f105ea56f6f8d2f8ff0438725f0f669ce6bca9b7159,
            0x9c9e9ea752084b090270c3d620e9452de5e4d79601c5be52,
            0x4f884a54131957bd970d56301461fd9963c74b899867606a,
            0x42b3dde6dace1f70792176b1127b0a4b7ade293915c91466,
            0x6bce93e3d9f2eea7ddf0dabeafd198f936e49dcb0b3b6ba2])
      else
        (if k < 11008 then
          carlitzDigits%[
            0x5f6769b48a7cf17af8086131031b7cd96c3de3a202f6c3b2,
            0x730edfa7d0c94e1fab7477fe4ffcad8a40bb470faedaa451,
            0x8230a26440a1b1dbdf82d33515cb5acd819cb81c44470a20,
            0xf23b42a59087a2385071e6207c9a441dd3eb050703fdee6e,
            0x791babc02628123620b2f0c2f21e11a5a714fe1a40dae6b3,
            0x3f256999856626cb10e44563daa781f4fa908f72587a157f,
            0x12bc09ad76a228d5114930f6bac9d0e15b632eae8db2aaa3,
            0x86ad7968d57693e80a6570ce712d54f0aed4c16dda2a3bfa,
            0x3d99e3d57676a6a18a211022d2d49fa0542852b13040e756,
            0x16ef832c3ae589821b9c7e188f85aa2cb3991771997b7558,
            0x9f78f9d34c11e4e45e78694fe8dd1b29b7ab9d3f3cb95c7e,
            0xc7362f602c92fa188e3a6ad128240d3f8e4162d34f024bdc,
            0x7d658e5b1e54c08230f62f54f69c223a02423621297fbed3,
            0x70e3fd68d3689406df40fbb088943c7915de9bbc0cfa4cc3,
            0x2fe3febc6fdd06eafd6f53456459dce5fdfe8f943adf034a,
            0xbd0e4cfea2ea2632365bfe9f3169f04be941b02cb4ecef66,
            0x2aee74998dcfc76e51fffecaf612415f55917052345a89cd,
            0xd045d44bea18ad9ff9d3953da932faa65a78e1373ad99501,
            0x38725e325938d966655ccfc1e293e2ccab69e59ae1563c39,
            0x69b56e508100437d3e110ddb093ad6918c21e675f650a475]
        else
          carlitzDigits%[
            0xe8063f1fb42b10b157d637991751c4765d66506e26b7ae78,
            0x291ef955852dd4ae038fefca99b1211a15968d61406fa128,
            0x409304186f4f2de8f3df9be18042c6ce38383d549b552b0c,
            0xf747321ca5dfc954e532c93a622d74f2b12df182c7ce9858,
            0xaf36ac5e98066268de05b59279f2d7588b3ae37ff8f8ab51,
            0x99f0c3338411bfa4cabbab4f52e2773423445d217e701c2c,
            0x41cfa8a22352b848dd832370eee62e30f74bfcc0e71f7bbb,
            0x9dae7e349a2246bfbf2e2408ebdc500a9942490080bae5df,
            0xbfe8895cb3bcc4731f91780989b43ef90dd4fcc43e7a5643,
            0x96c09c3b3cd730f0315e3773a4fa7ddb39ea8ebea2171296,
            0x140d2399d6668ccb72e2a0fdf2bebfecc2f03f7919f6974c,
            0x584b0c0e5aaa08e564390c852f8af4605562fabdb7863a84,
            0x4f50b99094fc5c3a03d5565a6cb564d0c947bd2efaac1067,
            0xa59035db3e7ed6118bdd3394530c981b5cf05b656b900f06,
            0x8baf7b2f61e4038369c116309f16ca6f52405d9d904e5794,
            0x4b477104d8bdef39cf0ff5aa2709669ccc45527543bfa0a2,
            0x3e5bd488c8957dff6c343e2e09ffef8977297f0196b85c00,
            0xe3c3835723ecb7d3d695f5713987f5ad590f1c9b0540e032,
            0x8a297cd9c0ac9351104b47fefd8941feefa73873685d80be,
            0x6a5931c6e33cd82cf4fca0e34b3951246440f9314395f66f]))
    else
      (if k < 11776 then
        (if k < 11520 then
          carlitzDigits%[
            0x39671aed4ffcecdc95460b32a832aef598a43336308b84b7,
            0x38374d9cd64f29cf361db8bce35a72c334a12620dadbf8ad,
            0x2b03108846ea371d4880e68f513f9a641b8d233e838a2b30,
            0x5f0822f45c6be317c3e60358f7cdd7b2f4c163f7a9a4e21c,
            0x203e82894dad1d1c9ec9044c420a839d431436ffd8b0ffd1,
            0x77b11ff0b5c626afa4ac3cf1b99df9817e372fe56a61d14a,
            0x5952907472b4581980b07f7553adafae0572db96a3895607,
            0xe7e9ca9572b4d370944152583e45e9198e370ccb09672061,
            0xcea1d9c29aa67ff1993596da54c80bc3570e139d21c91e65,
            0xdc4abae55e7c94a24d9bfaf3d7b9d81154dd961107ea5296,
            0xf1a44b02e343570309300cd567f8897d2fcef4c2ccea79c0,
            0xb3ea5ab092c890c4eaba4038d00c6fce6d91cc44d738bf2,
            0x4444fecdfddb0d0924431e5ef1b0a96a16f096459b348744,
            0x8ee78b28b3df1dcd6d2fd90cc3872d6824c2c6a8b70ad190,
            0x37e434324045ddfdef0ab779fd8a8c98d92ac3c5ab703bf0,
            0xf732cb6f1ad8eed5425d180d616712237d30d9e3a7080c39,
            0xe3d87a2aba8f8ef2f4c77618f9d4219d45036b62a219c187,
            0xe971875ecd9fe1286a3ca819ef765677bb2a351248142e9e,
            0xf87710623100a09717e5ad76285ef1bb896d8cc65cd63aca,
            0x6cf1a35e7e914a542441c9ace0fd64f52d13aa2d6da58ed3]
        else
          carlitzDigits%[
            0xe4aab92e5f9871d439d9de09aa4ef60355b91936a43c0ada,
            0xe7cfe69ca58bf082efae52f8f77583d0b30b0869c22f2999,
            0x89c196d5090a671d7b56a69184d6126fd7eb61f0b1508e95,
            0x3d5b9c5e5184e08ef41e2a05aab4e6899287b48e3ce687aa,
            0x901028d388987e52c4521118e05a757bedb6ae2ce6f382a3,
            0x85441e0bfd823600777ef7d975ca9973fb9bf485ec997f98,
            0x889536b5055eb3f43c2bbf43e7236db3f6dcf3e41962f72b,
            0x44e17fd0bdc10d79300d173ca100fa3a163034864b347a4f,
            0x6be7a71de71e7d977f8f1bc0428da8542280c048fd83ff30,
            0x2067e2f609489ff7ef034f319da2de3f5def46e73bd43d24,
            0x493144708937586db12de3fbe1857f8036535e944aa9b133,
            0x99219b70726c52e10d601c44a0e874aa92ec9198ed9ef669,
            0xde5e2bb2d3515bec96a548b03e6915699cb4730c24627874,
            0x22a9c7bf62e7c70518cc362cdfb2069758d600495599aca5,
            0x8dcfea6475f522acc9e0fae88e8b1890769814e20fae5c5a,
            0x109bb9edb58e8b9ff44071afd6278aec50f02aba51926566,
            0xb0354d9fd8bb144f22dd941d90dbf741d32b162f94b138b5,
            0xfba7d0a04568b91745f0cbdf527fec14465dcefc788a592a,
            0x630896ee8c0172fcc209a021f940d6b7e5555f9b7134771e,
            0x12bf138ed2b13104b0ae8c424b02c27e03267c6dd653e9a9])
      else
        (if k < 12032 then
          carlitzDigits%[
            0x301952592b8781ccbde089f666bcf7b0a2e14f0178d895b4,
            0xd4da0a9b56963f11516957a64c0f71e543e43abb51ee2abd,
            0x7e3c581fb5681aa800627baa69e98430fac429a8a22a6871,
            0x738f478ffe2936e48ba6b00f15959c447eb469ddce90d374,
            0x9bef4929a17a579dd9842e37374c4b44328319999f2573c4,
            0x5c9baae4c09f81be690c27269703da918c188206e2af226c,
            0x784ed7c5f9c955cfb924911e10bc310d93369d0cb6933c5a,
            0x2aa6034ec093b4c3d2fedba135e3f05ddf6fba9aa8c744bb,
            0xba2770f520a3b36c11534693387a4559c63b11af196d155e,
            0x665f534073350036eaf6689dfb0ff00764e3bb3b479dded3,
            0xb5be70de6c4ad3124610c29d36737c6b61f5a0586781ee01,
            0xa9eef1c79313a4f61f0e422ab4d2f51c359c24429c70097b,
            0xc06c57c02ed52a72f53581e58d7affd77bb94376889df80a,
            0xc67af61a759309a084674bbb66befbe6a877c132a43f8af8,
            0x9b75525270027c705e03f9d5b95fe79e4cd3676ce3e8baf3,
            0xa6b0bc63b69061c494b1e843fac4cf0f0bbcbddd7f5d1f92,
            0xc4b5bc82352ed4e8d73368701b07d23f6e49c2db5b39df9b,
            0xfd0eedab9cd14699bef03944831c100ac202ac225bb987dc,
            0xe6cc69685fb3c4786fc9f9d70aec3c2f1d20d2dc7a8b8782,
            0x63e2213891dfb1f75d5bdb0394b70cad3cac8e99baaf1a7a]
        else
          carlitzDigits%[
            0xa7a8bec3ae915325c6f6a34b9bd24f179fab6dddde1fdb35,
            0x423e38022ac4d6b0c0c22db061e789706f471deb3b13e79e,
            0x3de99c99d894c47a3e503644b574142a0a636e82b3f310dd,
            0x4ce64944df30e4edbf773c72899035f100d2c16406cae563,
            0x64a0d5f00adc56cb9d65bb4fa450cf34795a8d2530b30484,
            0xea46536644eaac114b51119eb450445a69dc7011e70ee8ab,
            0xaf2c63eb9011a23e0367a3aaf173b310d39e3e4d70579939,
            0x70da86a72959ae7cf3d58bf3bf8a819ebdd9a7979b15ff09,
            0x744e1a37958689b37785cbdd64976ab4ac65be02e82e1ad9,
            0xa6542d9e7d00837cf6098d8fe976b7c94b67e4967cccba25,
            0x730fa95498dfc938768e0faebb1438d4c43f13c10366c375,
            0x7e6fd6e2f5f570b74c249d6ce5bb5e8e9fa33b163afb4c0f,
            0x4a20c2d321137372d80dde813c67cefd070ce19df8c26e3f,
            0xfe3d7cf808de833cd010454bbcdc40b4c0432587a78ddb4c,
            0x445f3cc66424123c64aa68ad3b4c91d96443fdf246a3fb5f,
            0x10510c690244288f60e36a65d4a4afb202f0368db908d6b0,
            0x90a302f849b20e198b59d3c62d4bff6017f158abc3dcfaf7,
            0x475ed88277651b1b03496a4a5e856e508474832e3faf2e6e,
            0x2790cbccd6054ed82ad811cb970a965c4834593d3d209a24,
            0x28aca528b0707b9095fba60d9e45cbb270a2900f96c1671c]))))

private def backward4v3 (k : ℕ) : ℕ :=
  (if k < 14336 then
    (if k < 13312 then
      (if k < 12800 then
        (if k < 12544 then
          carlitzDigits%[
            0x33fbfb5d996cd19e22c039bc5821d2f1c8cd02cb5171a443,
            0x712645cdf813057f064d197df958bb4464b84e35449e6894,
            0x7a46b0c8277ef36c46c1ed9356db3174fd8f6eff4a0e3227,
            0x751442ac1c7cabf862edc2e03005d473f1d1641339b4347c,
            0x5c3f948e93b8b31826b70c33ebe743df81d3bae7d1d1efed,
            0x542dc140a4160feb1a2a14697598c3ad76090ff36a7c73b5,
            0xd9f799cf4f6441897c208c17e56e51af106d5f86f5a9ce79,
            0xa7202b2bd0b250a096284ae03175dac9a3259d096c62d4f0,
            0x28b131d28a8bfe5e980f15d6dcee097b49fa055df909ca07,
            0xde4819e0c8f33eb617866ae466bb1977d4ba9e9b0499458e,
            0x88ac49e3e943a14084338adbf7df0d40dfb904f84f323f32,
            0x8f1ab19b1ebaafec0a2b1762f243c6f46ad274d8e56b53ac,
            0x94869e1b7b320bc13f2505e0a490bb1bc8912b8675f73d4e,
            0x28d1670427980d416e199b7d442e3508337cdfc098022511,
            0x7ce64eb50041d6e5d72f67e3ad1e9fff1c6cc41f37ca2020,
            0xf272f51f747825d6be1b6304d3591222d103c996a6c10bd9,
            0xe60ee048b709d77aa13798b9af56d293080f1064522d7d16,
            0xa92b05b8cd96609f63a6a1c5ee7e7576a16b52909d127f9e,
            0x1c4f945d51d4f04a867b6e5da9867df7943f90f63cc754eb,
            0x6ff0b81e99980f798c79cdebb04af70929f12a6a7aff9d2d]
        else
          carlitzDigits%[
            0xddfabb462a39c636ec9f1001df44e217d53659dae4220842,
            0x63f8f2c0a9778d82cca7891978361253fc02db41762c1575,
            0xb91c14108ed3e181e006bfa1ff0e578f932b1550d0d4e899,
            0xc07b0c7e217380ccc5816bc5296d7b7b98b7d8ee27b6a5eb,
            0x9df33959eb9fba51d46ca57c8014c7a16b9fab99ebc58a7d,
            0xa47461338ac2392051f94bdb31f2215abb0574c38f4a7a7c,
            0x8dbcba35045491e4717a912227c33ef9d0d20bdfc941139d,
            0x84e8cd473a280aa9ab911eaaf448f7a24e705d468bf02c46,
            0xecd46b2e57461d383c951980c7ceb2743de4ff909f335370,
            0x66e53bb09d43ffec03383b90edf07d06595d47be3f8c3e32,
            0x7de5ab8040364ae8e229e5e0cb9397f2f62197f9ca1a92db,
            0x9a399e547b884c65e4d0ec44862eefabd1e6fb8f6bd51671,
            0x2fea6a6fb39a99639c055aec2b9933595b26f64df561bff0,
            0x2ebd5ba5b2d7afd898e715e65d1408fb790e01915719c007,
            0xae4db9e0ecf0eaa4fbc1daf46790b875f4d71d3400ec69fa,
            0x361b58ed863f105ff4c7712d8833bc82f8cd6ab630a3c764,
            0x714249eede572ec358dda7cfec5d144007a9bc37f4cc18d5,
            0x53271191a74bf7ab4fbdde43417705541fcd3efe3a8c9f23,
            0xd0d12dc6c01a21062ba2228f62dd1fdef614c577a541e7e,
            0xfcfe0d8a6eaf970696c2ec7dba09028ce1a8312dd7ead3b9])
      else
        (if k < 13056 then
          carlitzDigits%[
            0x91147e9b174964b06e4faff26ae5be2f2b5ee67d83af687,
            0x13bf0f7f4d420af1cbc991f4094d26e6a87af8a4ebcc8291,
            0x7f7cb9a137d654990b2a675a52bd46703bc4d0ac672bc76e,
            0x1b8ac9b84e714e7b8b3e929ed5a79be37a105471e3102544,
            0x23efccadfc763d8903d4263effb6cbfa90151de197f07d70,
            0x4e231874fcccd4beb70ee13b5f1a7eac3c337214a327027b,
            0xf65ed962e7f147fbb554bb6f2afcb089a631c50b74e1ec58,
            0x7b39a2f82050b6c4d15bcb713be34cfd7dadf31eb3421620,
            0x8c2be09d68bf03f4f03366df35df4fbed2cb124721fd7ebe,
            0xcb9a17c7873968314ccb58c1d35591ec445af0754573d37b,
            0xfd466d67a02b0212ca57b59f2b43045ef9b530e706bfe9a8,
            0x287e63a78e55b8fe6087b00bb31014d5bb9e567e745ee927,
            0x60b2e407ead3a97260119e23d4b2f0eef8b92716c59b6b01,
            0x754c96019d7029058575081260b76750aa2bf7e2df4ea6f8,
            0x2b352b93fb0e424c621f71c2b9ed4457cf18626a6ddca993,
            0xb6e8b9fbdb1133079573904d2bd73728db817df7ce679860,
            0x459aab342c2cd718ce8a9d90eb852b706649afc4f323f365,
            0x5da44e6eddb5412534363922dc5c05bb2c42e1439bfc69dc,
            0x6eabd710b5654fcae1d780f88d6ad4b1e8cf30427926922,
            0xdb6019b175dc4ccdf951bbf2d40edfa7fe158ee2b9e5115c]
        else
          carlitzDigits%[
            0xac10e8a388514f8761ffa44e62f09f3a8b36fd1d2ce69c62,
            0x405f2c1c228ef2c0bb9b19d187c57bb7b146c2ece336efd6,
            0xcd2d2f16988044623d1a343a9af402abdc02dcc3877e2cd6,
            0xf3cf3d51d370c49f3e95bd270b1eba8111aafccc2f5a8f62,
            0x40e173bf94d391ffcd7e033bb4aa2dccbdc20fad23b30630,
            0xc9d6049e908a0b526d510e9d7b453c7e45b8108746c729bc,
            0x2d9976539911fa1e376e8a4a50926d1d1b9ddb6c8067f97f,
            0xb0f42488ee8dadeaf95f9d4ddfaaf0c7f8d94dd631182b09,
            0xb67d02378d9689d854c2c98562a7fda8a419dfcafeee7df8,
            0x80167f5488088f4de237b92ca98c57434dc061366b92b46b,
            0x57173dd449af663e790f25badd1e02d2cc796a78e36fa3d1,
            0x7a1ddb2edac1522b7554504e67fdb50865b79513e0ca4429,
            0x13ace2e222cd34c5d629eda125f30c7d44bca2dcb0c29ab5,
            0xba3f1c8ce08b62b990b185b6b4bb440acafb08eb814d906e,
            0xb31b6e40a1ae6a28b0a180f8a2cf705e667438234340f353,
            0x3449b8496036720e59e0f06bc8b451edf2b51e15b83cb57b,
            0xd8cc0f734726173d7de998441c8cb062226c7ebf53c772ce,
            0xfa8d941377051010e0565e270499bd04c7693afd3a8976a,
            0x4d85b9cf2e600ebc6a5f73d85ad79d88680052d1ea10e1e5,
            0xb1aac3a98be007992fbe962ff6f44bf772c39cb999a46314]))
    else
      (if k < 13824 then
        (if k < 13568 then
          carlitzDigits%[
            0x71c59bc0a8b79baf212d60f25b9033da4e6c7f5c0bf5b2ee,
            0x5b1a9dd2480456a90bd08f16726f892b2df78b8a81c7a637,
            0x8ff56a65d14019c6927b57a0003582d9d0f5134f16e1c2e6,
            0x44a6f38f2af40f1d7993d56350c602d3422e1d951799ea57,
            0x3f48a064d0f8a8a111ca12e6663518f7170d920c04be765e,
            0x3467b8ad07bf009ba1429638b6312abcf086d23270e825fe,
            0xf0d343b8f1ef3a63f6cd400e915d8c44b9a5fe2478a028f5,
            0x8323119625c5bf3d41d4fa776d23c1642abf1abd528af2b4,
            0xb90af0eb1c307b18225503553dc6d7ddc70558476c847e5d,
            0x91be3c8bb5364b00e0ebcc65eb3c02d923fb3e16dd9cf401,
            0xab4ab72760b900d5c4d9a201966afa3c898019ea05fe49d8,
            0x64b56a6aa6dfba92cf262c982d769add570ff17e36330111,
            0xd95c17ac0ccbe747e138a2f182e621771f8ac2711b54d597,
            0xd0740c663d9890f145f5aa8aad72fa958b3991d60e461d4a,
            0xe9312ed60f90b96ae441993690959738a976298f796d8123,
            0xc9e41dd21f22f860dbf861d7c7e6b15463364484ffdbfba7,
            0xc26bcdb0838c14c67a2bcc30b814c3a7fd60ac76d6ef356,
            0x3439ae5f7dbf09dba0651d90e130993bb9b12c66bbb23145,
            0x37cb7f295353cd189ec2186e45a23aa63dcae0a8abfbc530,
            0xcf26967b6048e8da6b1553252d0ddf32df08c01d2560270c]
        else
          carlitzDigits%[
            0x81042152a6c384e13878e4dec6e275666bd3845b6d413b5f,
            0x8d24ae8317f6ebbc4a6b29e32f2395bc00df1beb956e7388,
            0xa4214c747a4a8d90a2df04debe08f22adfd16cc638382c45,
            0xa3e3472f73b97dba2e361dbc41423fb6242c9908b1235c31,
            0x27c7cf316d431ddce7278b14cd0a9e259d09c54c33182e56,
            0xc932c6163ed8bcb5081bf10323489228991d7903a6e1c814,
            0x6663f7e0ad298d5280975839293736175d01a776220b617d,
            0xa9a887194c02e58e6a5ca20591de564f6d8a3f3151154c95,
            0x3609c53ad91e08386d42948ade7ff799b15c6866dc68e6b,
            0xd130a110599e85a1475b9a9f07906572c742d9ae5d19cc1,
            0xbeb324d2a2f5cde45c505b79e2e8a92f8c02bee5035476f,
            0xb5954194c7b32bf3c76d6a8eff1cd6c030b17e30e8b408d7,
            0x2851050268435a54796eecf5e432474767c90bbfa0d3ca8,
            0xd1079edd345402b682d22204fce8d8f2d5ad6bb371141f1d,
            0xfbff8e095bab1f1da699cc11ea8de3c9e0cf792fdcacce3d,
            0x7751adc0d0b51b2e5f2aa4791f953b8fc61eef210a3e9242,
            0x5df79743693055657e700287672a77ae11e19799d5917e24,
            0x5f980ab91350dcde93137e0c3b09ac6965147f4bbde34e64,
            0x68a261d5eaa8371419e9950add5b06537fd61a69fb69cde6,
            0x8a8a7362c2ed38bea7ec22fce6deb9d076f05f00004972ca])
      else
        (if k < 14080 then
          carlitzDigits%[
            0x71b75274f65f9ff8e18e983ba110c8e0dc454268238903dd,
            0x3c39dfcae0f57627561494fcf5fd148c0d2a7d0da6e88435,
            0xbd043304274b5e4dc30dff90cc73b8dc76c011cf8411c21,
            0xe23b24ee50e06b8eb0f004d932394e06db033a4ba02d9a5c,
            0x6da1bc077bfd43dcea5089cd230b11485bf3ef4482bd8ff,
            0x2e95fe299d864709c4e2af6012ac63db3297c66579c875de,
            0x1a150fa879962721f189ae85becf14667b6bf4bcafb28aeb,
            0xbeddd8eb553d1a3702114aca64edc21022673aa8ea2df3fe,
            0xff9a63aed60bb6ea2b2651cc96649d6b57b848618da0aa44,
            0xdeee25af9666b580d79d4679567c8b7bd3c714ca9b3b7520,
            0xdba0c2baa8715d06cbfca948edf75b1b2faddd3d2ce55a86,
            0x4735a59c39cadc989aeb4d10674588bd6f4e9bfdb7102f6c,
            0xedcbff95deefc5772af624a2ad04533b7d6262039173eed6,
            0x2afc9d42b7f674947dcd7bb188e3385b16deb3e403e2ad82,
            0xf34234b011d308ef2d73f31a14341cf43faf0cbf23891cec,
            0xeaee55f6ecab89b317d95a9f2e5ed069cdd0f02757dfa956,
            0x2860f4378ab1e3be72679e6b6391d8d4089af9530c6fc5b3,
            0xa093172eea1caed07a9b9361de22e03fbd99427553db2d03,
            0xd77ba60b85da193fe7ee0acd6517f98ea2a9b5328e6631f9,
            0x3096d2d1c204a26ab61b8d3e29c626d30a2e6696695aaae5]
        else
          carlitzDigits%[
            0xf6a6340e482a93933f10129b67524c4fd12bb06574edeaf0,
            0xaebe67238e39e5364dbf5f4a02901b945095444c4053bda6,
            0x10dd26386d952901f0ef86adf102cda6b9383e972cdf9801,
            0x48499a188107d96594c08a06e5007164bbb9d372a1ef5b59,
            0x1217b5991b059e53e63669bc09a304d5ca2766fe7960a26d,
            0xf450952bc3917025d9b60a4519f5f311cb857d7f1f87d9c1,
            0xc6e2b88c3018f788ca33d2907c6679b5134b2bf36f2187cd,
            0xd09eec7db0f40653396221c9d543a7b0f82d66293ff93d4,
            0x6bce596f938b84e54cb038bb8ac8a7d91318f94c6c6295e3,
            0x18e3e03e1bd634e9e14b0f70e42e8d9dfd448efe3e2b1e30,
            0xb3173f905f60c4dd16731ed66bb4fea0ab23efa19423612,
            0x92d406066cca339951797f64600b076532617ca683c432b7,
            0xa7aa980a3599dda80d4b450e7e111b9045e5e2ab5b2e2579,
            0xc98d87e2fe5ba63b4a2b133693039bb347887bb57a303447,
            0xfda9072c2afd1b8a4bc3960bd6922a7251665aea93ae4214,
            0x4a77aa14574de0be200adc2c6901e2e314606350c2eb8281,
            0x3994d972e38d4f577e8462df2d3f8d88b7b16d1db0ac2c0d,
            0x8a5b221921a9fa7bd15cddd93eff094d75ef049e51c64aa7,
            0x6c2d2ede48975a1950f845017db046dec8431abf046dad0f,
            0xeb984641653b6e3ff281a0eb3a6690c98658f12f42c2e097])))
  else
    (if k < 15360 then
      (if k < 14848 then
        (if k < 14592 then
          carlitzDigits%[
            0xced891239991fc8673b3554384e613138f15bd775d69195b,
            0xc1f4a2802e3ad870f33b86300145d6b32e4818d4430493de,
            0xfdd5cc209f4d441db78a308ab0d465aa35a20f02303e5ddc,
            0xcbe3c17fa7f574b72f023c1f886fa3c91e90a4d4471b9f42,
            0x776055bcb1d32de70976cb0894e03e1e3ed60a8835bf10f6,
            0xdf3e31e6868b4071349e549ae475ac4951ba107a8665ac8a,
            0x2ce9e5d786e3d5de32f6b52b29709cd69f936e4e4c60a1e2,
            0x1042267b2f4cafb3e1379171fb8af016aad93bb4abdb8f01,
            0xc750b6235d70690ab6b10d81e28760b8bc27d6a2814fa13a,
            0x579c92af016a742e13653b49c8f547cea76656f60ab517,
            0x428b4aa480cc1efae4081822d90d74bc7404b39a6220008a,
            0x7743d8dfed59782b0fe46abfebf95d0d05b5c908aa834c0e,
            0xdbe8c3f0c3e73beedec5c9853e2b3fdd143d5c1e2ac61b37,
            0x2e2a76a380fcc257f1ad044f7b7749e1e997062bf60da8dd,
            0x8f5f44454b2a082016bdf8a21a1ff07a44f976d44213e047,
            0x2e85c309a3c53a8a6ee382725ea7f7bab2c51f91983a5677,
            0x50ee08125fda18f96cc96854934e0d61ae7766a4d39ffac3,
            0xbe4f99f2764f5fa10193745a7225044029c4ca2ad8a9f0e4,
            0x8d881fc40630deea0bfc132314b39aeb6784531578406166,
            0x596dc6ae1a7ae58d918cae6a6e930a1ad3ed9d2596a76b4c]
        else
          carlitzDigits%[
            0x30cd69e9d8e47c0d41e62570c2b19d90b2a1160a18ddf403,
            0xd296052f5dfa0a7d4f0923452acf3266fce5bead01f1baa7,
            0xef8e192f35e0550108e756865a75e75060a51f28942885ea,
            0xc59f1fb4c6589e470ac01256d630951773084fe1a7408f84,
            0x9e6afeab63f9958b61e956167f398b92b24ed80791886704,
            0x7477c444266de5f9dd0bbe21a51692c7b448d30723734304,
            0xbf08d715c4714cf7059420bf143e228e53238104f29d5c1c,
            0x6213c3de02323b3ddd9bd085377fbd4d8e9e42df9cc3f7be,
            0xd83e8a99e890728190f245db77994d18eac70f2b812d688d,
            0xdf59e643c72c8c2d9e97308d024450044667f57c42aaf327,
            0xa1d6229fb2ca6e703ad8c69c224a184121de80f3d65f2f21,
            0xa8ebf97b8255825e6c9fd54b75939a55989f524f24537dee,
            0x50fc15be6d1caa50e4679b91acf2c4ffbc9816156c502303,
            0xdc42da3c956f691526804f5c639de45ea11dd862ef7fe779,
            0xfb7de13680f4b622e22095f597b86f48f2665c7edeab865,
            0xfe98fa82ab90dee7ee7f0b4b1bd8730d437dfd069f2fdf61,
            0x47f0a0502700b2e0913344909d46123b994e5feea7013bb9,
            0xdd451f44df87c199bf783a52898c0b2ab382666332f794d8,
            0xc1c72d7593a6346dcd9b3f428edd235310daac4c02f27d42,
            0x33817d3338d1f8ca25457be0a4520c517bad8effa8e50be4])
      else
        (if k < 15104 then
          carlitzDigits%[
            0xc9aad5469eb91d37745d6005a84ab2054d7a695504a60af3,
            0xe6676066a271b15ac7865618bd1563181a0c6050f6338197,
            0xe9c1a566c905e66bed5eac17d6b629c7528a50323c14399c,
            0x8b61146d312fd0ac07e1ef372cb7f4a1920fea9e27d7cd6b,
            0x6d1d91ebf995d55b84dad45d053b4c46c16abe47f35875b,
            0x90745aebb72219c0657ecdd30bed2155d346944aadd67fc6,
            0x8b3427c30ed6f95c2cd2c02331211b3bcfdb83cb8d63cf26,
            0x84d82cc9fb078c7223a50f4080f0b4fad6d0ff057034a947,
            0x97fa93121bf20d727d641bfc4341bb9e3096f2b0c35be9d1,
            0x9b641977274d79e2ff20c3e61dcadc8c9cc441b4b74623ce,
            0x46d50410e4677ea8b7ab0f61399bcd97ae3a9fa92a1752fe,
            0x94a69a2e543454812900e185d8ed09a8c8efe39fe5f9764d,
            0x3796ead370a0d2da9b307fe8234dfec955e567ca9ae13268,
            0xc2b059a242be8ebd3962d65e1de00e0d5d02217df5e9aaf6,
            0x2a8be060cbfa52b2a3ea5aaf3ee998927588d0b20e8b6436,
            0x3f17234d4a6f925c5f4354225a28c88468a802e2f0bb25d1,
            0x308648a2fb171953dc5d785e829f8dc0dcaf20395ecd90cb,
            0x22b83196669e3c9049edff776f87ddb4c07da73fb90d00a0,
            0xa9140aff1c559b94837180a033a2d314c80175d76ca404ad,
            0x853dd30a6138811c44952426f3032280c08f34e4da7bc331]
        else
          carlitzDigits%[
            0x355f09fdd9dea65ea94116a7143596cda0f4a25e30e664e1,
            0x73c44f1acbff060f8eadcc4ec99ba6c5bea8b22ef2f588b3,
            0x7a3a9038a4edbf6441d5fc075f7bf6a4111d48ff148ce635,
            0x911f18a51478ea24030b2258bc5bd036de7570bba5d4e73e,
            0x55fc148a7abff716eee25c44a2c003aa00ee754dd415efe9,
            0x78ed44f0d6e5a42d2e2f63e24b9301fede73c783aa83101b,
            0xddd99dfa69607b5d8d70636535eba12b7bf8e78afbd4ee2d,
            0x279b0be8725c9b2a91d071983785b1297195038cefe62460,
            0xc8be398e82c5d731987874a9d44b0cfd475a0d51a769cb46,
            0xec4a02634962e0b431f7eab3ae9ad863d4365df90fd75786,
            0xda341773a7e26ca0123893d7a2ef1954c7fc444bfd903ffa,
            0x8b2623870ee4b01452933e23284350bf81d27ce66d7aa7c0,
            0x74415f153efb8ae5302d1eeaae98b7ea265080c594392e44,
            0x31cf2b0b53b9fdf72ff81d14c23335443d3ca1c0daca6ed0,
            0x526774ff754737fb6f0e1f322d51ed08dbf344e9b90a29a4,
            0xfdeae01fb178edf679d0b80302510a30b5a899a9e69acc13,
            0x61926108b7b7a4faa8279039e13735d61f053d6d763e0571,
            0xa93304088df8607ffb7aab11ae5e5fa65d2b5b320dd61b97,
            0x675a345d45528045045decae2cf6635f8351d3d65936d70b,
            0x3d328954db98a94e107979b300a507482bed2a5b6a5d8d3d]))
    else
      (if k < 15872 then
        (if k < 15616 then
          carlitzDigits%[
            0x95463016dd6bfff20455c5909b678868956e40e0a6872e8b,
            0x2fb162618bb9e6ce39afb4ab473322de139662403042c517,
            0xc0edd4ccee92add26c0f86358cd2cd569e39f0f5a118850a,
            0x83498a0e916929e8a54b0a74e56cf4deb9abecaafecef5b9,
            0x94d53119ff0d977c8e14c9943974142e8821e56e714cbe95,
            0xe6188f63dcf06c06b8fa674ad8f4bf2e23062d5f9cd3d9c9,
            0x42eaa086315e8278ca7ace5104e4abba3145dbe0db22c34d,
            0x2d18bed2d95743c42c0e374e99dc1f83f682e7610876cddf,
            0xd8c20142136a74bd7ca03ccb0a04a333036e83d4557331c2,
            0x9ee13636a4da38cd85789fd51441ad777b830e8b2dd51cb0,
            0x151d5aa90904a6cfdde6326e02acc7a1b2db9714d990d4df,
            0xdc9e0608684210fd40399274390bad659d6c10aa49c612c5,
            0xb69bf9b3176e5eb706fa6d8679dd1a70ddb67ceaae284e6c,
            0xf38cc1d37e2d5e830a43513a502694795160746df76049d5,
            0x7ce898ab1df33994d5afc65426d7cb4c901759ae99b94f78,
            0x73471a34d04dde38e00f0abd5b02a0bb747d53dac32c02d2,
            0x329dd076cd1164277264af9d9079e609b02ae91c72cf3c15,
            0xa326627301fbbcd5d2acd6d53657159dcdbd561c1c43ac35,
            0x68361c8490c112baf00287bbf25c4381d0f318ebbadde2ed,
            0x86199e453cae502e488c40c8636331a90467f86345c3f83f]
        else
          carlitzDigits%[
            0x624b9294b84dca38f20a4bb4cd1df6c374743a59e2d7621e,
            0xb2d6d2ade5b5506be6a45c4d00795b8ac2a0ff1c7ef5143b,
            0xeb926367220ebcf4da37d5d52ab3ab4d1e0c169e7cc4e829,
            0xa42954c05097ab5cd197041df02d4b87fcab0e0b0e5d007c,
            0xbe5d86c0ccabba3cf2d880d36a3251b5c488feae4bd6e14b,
            0x356dab2959747acdcb6324653aba8dc69af3576b79d41402,
            0x9c4707ed54763ae995697a667d4ae3e37e6878a179c88aa6,
            0x5f8219e2d682954905c2689a6329ecf0d74599a87fa900ee,
            0x4b8f9bb3ee08c6e7ca043359dfbf9cd063586331fba06947,
            0x566834aec1ec2f9733eff6767770cb2250255ff09cda77b8,
            0xdb909f5bf3f10de461f76a46fbe4173687ebcdabbe675e60,
            0xc647b72c32e8b380eb9aafb0e885e032994b98d82332078e,
            0xcd9bafd7594ac692ae4a3256af940b8adb02c821827d4cde,
            0x69c995719b67a4e94e82393c8c7fb2211c2ca6e42c830202,
            0xa430cb701d020c79d51eb3f24f20dfffa780f5bb70b01a4,
            0x98de6fb6526a5cf3d2939f93b14bdc7f31ffe064342b285b,
            0x2992616b9b3dc51659274d8a52d39a1e3f97e471b459c96c,
            0x202b96ba6c6329d97143810dc07a914638f8e4745457750d,
            0xf568b6070914a97e840f8de8e358f144b281f852b6674198,
            0xd7d411d19b07227b023af947f98037c4cf726401f418afcb])
      else
        (if k < 16128 then
          carlitzDigits%[
            0xf8e46052348303c181f37fd3e0c065581fce540cfe24bdb0,
            0x8d08b71917da81bc19f3b263a7413a36b3d3fac6c96ed312,
            0xb49b9c553cd70efbb7650ac2f7f8df72fe91224649b1214d,
            0x4ce14f0bf7505ddedfa3994d44afb1003b7efe68e80aa611,
            0x28746b68c4f92c2fb12e3507d3afc0c18d34258b91822ac,
            0xdb82d38f92b8947426992a050d5d3a31b135f9aef45b8805,
            0xe3347a9caf2b8a9aa63e95b81ad5a0d82f03705cae236d74,
            0x99e9a4374cff67276136b5f5f0861ec794aaf113b71b7e90,
            0x28573c6969d750188592ad0e2a42fee18491e63e5e5fb86b,
            0x6c314c5053994a5e347779e12014e639ab492f97e867928b,
            0x29d33b6decde885b9246a2267027daa73895cb22512fc65c,
            0xf9214ccad4831b7fb7fd434eb55a77c7d6b7523794c060de,
            0x12c450b9263fb6354b1afc675ca7a554e5af6dffcf8925b4,
            0xc51214d1fc0992ef82af61d0f0d5d15dfa315ab3a1942c3f,
            0xacfaf90ce5397d1a70e43436723c62858163f636d450e2dd,
            0x47b9340046e747683fab076af78ef5aa2e0746152a6133be,
            0x99dd976c4ec45d390740da95456d86ac3ee8419d39a8c62b,
            0x5e38ab9ff273d6e69714435c12f122797077b48967606a77,
            0xa8bee9b3fab15fa1183596ce199803c96756047d2ec94544,
            0x378c04e4776f2eb21fe172c5f6b899eb569b15ef020a5766]
        else
          carlitzDigits%[
            0x7761a1403aa56ae8ccadb466a998f7c596338e4e2b54d395,
            0xd61097596a5c7cf5db503276d369c92839f1df87998ef60a,
            0x4f77ab2911e1d495932c6bf032ed36d90ef6de4cc6e2737b,
            0xdeaa8bdc42820f96191c15ce9e9104e270f2172dc0a98e16,
            0xd1082763fb70f0b11bc472931fdcd8b3f47ad89a0b715afe,
            0x2d53382db3cc01dd59c48fae863b6adfb0eaa220d1aaa5c8,
            0xfe7e4f9bd7eb0633731d24dcd6d8dfc6b034ca2ff8b7c08b,
            0xdb54b13ae4d7f8a84212dfb375b33df4ef4d7abd8c8838a1,
            0xfb151ef0447f6abf8307a004f009d0a1dfe952e7f8041a2f,
            0xa7cf38b8bac7913b2e3cc4c723d43e123ea7c1fd142e2c5,
            0x9f6ae71f4578e0f7365bde0df86bc2161d8e89c147920c6a,
            0xe28d7506a2c58912a36693797a5682580605af728630a536,
            0x2925d57c4e2361576ac4b063e70e5617e2cbe9935cd41f94,
            0x21716062257d506c64a46eacafd7fc6d9659bd9648afc6aa,
            0xc6b3569feb95ff40a4523904905454846cab2f9c7397945b,
            0x88bc30235ee2b1c1c87e26d4a0d4fd4d13fee482cf62bd16,
            0x8a58bc851346c1a42fe3c5c3a7a399f58adc31f74942077e,
            0x94427ffab9cf89e2245d1774a370e1ba4d50d6a5f9fdd144,
            0x52c05b381f627d1f6c265f89442420962e1e8a08812a2ab0,
            0xe327f2f5d240afff9714530f1d3e9f4c5b60c280be762806]))))

private def backward4v4 (k : ℕ) : ℕ :=
  (if k < 18432 then
    (if k < 17408 then
      (if k < 16896 then
        (if k < 16640 then
          carlitzDigits%[
            0xbd4e1e27d0ebecb0931059951a63d846850bc0ab56072b48,
            0xa80372498717a076410ef92bd110e35928962f5030602181,
            0x30c5666c294baa0ce3bf804387a2b747e3f863f716185204,
            0x79711208d9070920f5d2ca0565c369b0aef7d3eadc7f7639,
            0x3b4d1dcf4091b59162ed19669f236f549a6e43cedfabe89,
            0xb6f8cce3eaf118c73dfa0845e9ff4b3aa7d76d56ecc49e0f,
            0x478fb106244ad768f6f3b63196c5533ebc4517d66f060351,
            0x9d837c3bd978464022b82336844c56fa39e3f6623ab1e6d7,
            0xcfc3d72c7f884d06d94fc240f3429031fc089cc47235f63,
            0x61031d7298db91d1c94a0b5bf4240ed5fef808c324f510d8,
            0xb414c69d434980d4ce652e690b04ff6eac2d748f8b7d513,
            0x94f10be46e820c4da749b6b42449c6639a7950b91da922ce,
            0xaf20791bb53f92a800c66b0e4cd9a810b144e92be6ae6a76,
            0x4d89a3f74619765c8baa3313d8a594475a7c5fe159209cd7,
            0x9d6ac9afb0ecc3838db8f61fb72b0b13721fdd249423742c,
            0x779fa0f44edc8cbbcf8d31ad8b0c7af90c0132e0e274428a,
            0xf417d98af0c17a3b1484cdcc527d9b8c5ab7430c2af6841b,
            0xeaf9e3c0630af435d1d9cca118a3590df70ca31a43432fa4,
            0x1433b89da8f31b78f00fe433f99c4507fe831fe725ad3c2f,
            0x229f10c631bd9235d4baa0815201d000a646f75a4c42eb4b]
        else
          carlitzDigits%[
            0x6b6b45f4219ee73dcf09732db71e48d1ac02fa09a2fa6144,
            0xba6bd3ced7d5478f1784bc6e43fb9d8913af031e78f0540f,
            0xd347a36dc1dc3f09dfe4dbe529c3a43d9eac645c8b4042af,
            0xc03eee8dc0c0a3cb502cc56670b5457fc08b18c7747d25bf,
            0x485d34c4012f883ea2b1f09c5b4c713f25adbbd14f0aca17,
            0x28a17669bd74ff8cdf674fe7f4ad3987dad34f15594c362f,
            0x1c10009769ce10f121a9f99515cf1de08beec8bb1bc06ad4,
            0x96e89892968b1dfe03e652aa78adf61027e58969fb285dfa,
            0x459275acfe7fa7d96a125077129c9e1058c05111c8905c77,
            0xa56efdaec1713d91cd89de58bfcf0bfed3da90fe91205df8,
            0x8810ef823f312ee7a5f641488ddefb101fd87d461cb21f72,
            0xc681aa523f2eafb0c3032e71aca4d9bbad467ffd170faffe,
            0xdbb6fcc1eec46ca242621fee964571af3831401ebf343d4,
            0x30f1555ac76ec4294d0fbd9f8955bbd1152af9b4317adee3,
            0x3c012d725bd943c5b157b36a94261d08fb6908cf35e908a8,
            0x89b64c96c2abab503edb4a98a4526877292fe0e114112817,
            0xaafc6f359969c84e7dcecb2a80f0225d509c6b70c46d4131,
            0x6061c6546fc62841f4159fc7b4eaf20f49f937961e1d2f08,
            0x9760fa08917849fa562b8daf62ed6528aa1fec12dc6ee919,
            0xb8143ad6cd095144fe353944993bd5830f24e26be26ab089])
      else
        (if k < 17152 then
          carlitzDigits%[
            0x95544c3283c3c3c04eb90ad369e1b9634717b4be8eeafe25,
            0xb43b6a70ef8d67c4f4ae063a1a08c7c43d793eb99469705,
            0xb43a0fff392c099e231b1b5aa6c8df5299d1f4275fbcc94b,
            0x7cadb25770f7d265e81d93b468ba77a292ce160aeaaa7b1,
            0x67e742fb3d40a2d7733603866dc3ac4f9e6b4608a11c2952,
            0xa7e2a41681f99f3670966c08926dc631f5ea1923645a0f0d,
            0x628fe506bae58ee2ae97db396c953697df0f995b5e17fdab,
            0x94e841dce20e026eab2a0a3b34e5b0f7e8a1871ec928896,
            0xa44a545ce16f305b366f69982c607935991dbb5e5f5661ea,
            0x8d12bfdb989a5f6e147d059b50c0273d6c10afdc7f639c2b,
            0xc573d3db80d8e1ffbc800b0302160f5589cb35e301704c1,
            0xb556445bdb8f3f3ba8ed23ef095df0432eb2402e80de1089,
            0xdaacb1c005cf7be74d7bd4af6a57a164936d4ebb2b0f0932,
            0xa71020cea4279af24304a1c03b04d06cf84d6f4b9ee4761e,
            0xbcbf000ce93a0d1504f96c693ba762a6604bfe98d29afc8d,
            0x74858150ff74df2bb9286afa3f887ddece15bfddeaa51148,
            0xd74f9ab756a87c55e010b1f6b16c962c3b71a989399f4639,
            0xcf0d8ac873441755952c67cc0bd992294494320d51e20765,
            0xaaa6fd8252f877d7391176941d720f2e7ada18457d8916d5,
            0x6e8ee06381e432a8f1e032e5ce579876155d9c1a078a4f76]
        else
          carlitzDigits%[
            0x5e714e10e2a5632afba9b96fcb8383a7be691fcb8bdfb1ab,
            0x5ea993ef51fc491535d0b01519ea42ac4f7b138c85b33e36,
            0xd62e2bfd93bfdb0b96be6ba41f81482912c7e189a366e3f1,
            0x30a08dbea2bb7e305932167bdcbd044a5dd20e4de3197f46,
            0x628c98e5c76fdcafc7ede2977fad3851d48c1eb800e24bda,
            0x417254dfc1ebb9fa64377216231929658edbbb7f041a472,
            0xbc704102fee70baff8edc3ff409bfdc58921502b2ca5c0fe,
            0xf3ba91a3e7ca7d2a4784e7d36b5b5334e6dd0678da0b3fbb,
            0xd30128d1f41b232d23bca1b43860d13ffefd48e33144338e,
            0x1a7c8f8b6337030b82fee4093aa943c3236c7127d129d475,
            0xca32f487097977f6e5dfaf0fd5461e0239a2597e15500d6c,
            0xe405ff2cb043a4ead8cfef38a8576a9f60066f64ca296169,
            0x7945e5340886e7c4e61ab2bfe1d603ce79ca0fd1605b559e,
            0xf760e060ed1f202216e6ec202f626a1194f1b3a6055fde0b,
            0x7292c41b7695087ab44ed12200c2f6322ecf29f27a899c71,
            0x9ddc3f42038232a38cb081d1e5c1e96d0360640a0da0f80d,
            0xbba386507deee0c2f631c02bc633b3088d605d9c962aff5,
            0x64725f93feb68ff423fd06be81b09a9ae190a1271f79844b,
            0xc2e657061b0f2d5ddfa19fd2c40ba94a3a2af0c8f41be2f0,
            0xac5363e5d4528c10b3357704dcf0effdbc3c0aaa6e0374c]))
    else
      (if k < 17920 then
        (if k < 17664 then
          carlitzDigits%[
            0xc288b7525fb0ccc54db242400bc17b081747ddb4fe1e5d81,
            0x40f83bc63552b120b6eb15b0a7273a33244378c20b2aa335,
            0x9d3bcc611999457daf4e28cca2ec4f3baa0207a3f9738ed1,
            0x82e8a17497c0940fad93ffd10c78aa8d1dc2aa3c27da27e2,
            0x24603035a4db9edf2d41e785f4896fc0fcbf8edebfa30d10,
            0xc8ae3c9eeccae433cdd8d79e43523859d9581043b5ee6bcc,
            0x285466539c5dc85e04d6c4aba9d1695d37920949cc6b35a7,
            0x705c64182e492dcdf613866ddb72921fbfb804756f573900,
            0xbb513e338d8b398bb54089e062d178a2b6f1b8aaddf6efb9,
            0x66f57d1c000e797f16178d1729e0f6c4c870e27067f2bde3,
            0x676b57f437cd47ffb10ba43b9916bc835c4cb3e422872277,
            0xf8fbd94cc0f100030014004ca8fd668cf1a8d3095cabf446,
            0x8378e2d400acb568d003e7b53f73ac4da62c1b1f3dc2cda3,
            0x7635eef310a51b66d0b126813cb64fddcc1f277b65fd9dbd,
            0x1993444b4ae5a3c36ab40c363d911ede6a179974ca3f98b,
            0x2255cec9edd6a088f863dbe3f8a0c3b27ab00edbd8165423,
            0x18eb01bc704e2a9da5d9b076cbcae863787bbcb93fa3eac2,
            0x9e39d803559c1b4901cc59ce46058df0f1e5b66e5029bc69,
            0x579dadbe562b7e5e0b92d31b9c539f69428054d5e030fdf7,
            0xdaab412d60743d92f5991e15164f4b5fd32a5f119e95458c]
        else
          carlitzDigits%[
            0x2b8503a98137fb4f0ee2f26fe6bf0fc862f24ec7b814f758,
            0x9ac107545f1e056d24b97d27210b8ae5647f60bb5bd022d6,
            0x7747987a764a58d00de841067b85f5f08016606b452880e4,
            0xad99c9ab86388f22ca457269dbef9a3f53a057a1c520f3b7,
            0x3da83e2d9a76dd85b5e4766b4edb6acef24a12909d5844e0,
            0x4cd363a4ae2d513b8d88f9a9a915ca9f34593be6c342a186,
            0x7cbfd3a7d5c5727766d4976e433adb8a82b9890804d9844c,
            0x132e62f501be3d83dee2c8610573bdfd19def35a314674b5,
            0x1426b6dfb8965367d17ea453bc8f4967f44f330ba04d0fec,
            0x519c64c2c237b83808cd588b42a5116f457a777b44ebfb87,
            0xb1267b3f2ccb5491f65a4495015b845c8114e0235776e91b,
            0xa83d663d9f29b8a6554f360a1af37316c7999248d44909a6,
            0xd0ab4510eaa42da3e49b9719994aaca70a399376595c7b00,
            0x367a4e0cd56ca9346481cbf160e9f7b6ba4d9e02ff0f1eb8,
            0x40d6905dc6029078ae137d0cf962e65e8a7567f5e8bcb543,
            0x8e70dad2b23019a6ff397d4576efdf02c7daed335dc8de03,
            0xc4273dda2ec49918daaa12106ce4dd3252415de2eb15bba0,
            0x1dd42cf9d956c529bb4c3a128fdc7cbb14a2dfc314b9abd0,
            0xf6dbe9727be52487ef4e7a878b04bf89107ae4fc1d937403,
            0xed6330f230dbade3356affb3140c5ef4bbdc0d2c2f5105de])
      else
        (if k < 18176 then
          carlitzDigits%[
            0xd27a879629b8ab96aad4fb03a2497a36fd7a5924155e496b,
            0xe0f37d64b5bf89b297e640d84a5768958e08b656ce3ee143,
            0x2962d5810ce465d7fd6abc9d89a61da6d8eb8ff31cd4ed99,
            0xae66b4543961907d84156b50a8fe6aa99415fc5e0fb7c56b,
            0xf7919917aa9b11563c57dd0e000355336c38aec860e5879d,
            0xf654393a0742ec8297b253d2f3c0817fd79b3415aca7b815,
            0x8f833721129887d42fbb302240a38f3056dd99dbf96a478b,
            0x4f3ac57fca70821b819127ac4f0980b19f06547603b0044,
            0xfdd25324e77dcdd61fccdd64c375a5f43490f1d88d5226f0,
            0x8a60479d04a15e62f3a7b5d4da3efe15d1140a324dc242a,
            0x4f0557208cf7756c0f2dbf6bad997f945e2ebe0d6b1eb389,
            0x950a9e3860047a35da90f6e797eeccaa12f7db92b1d0762c,
            0x6f66cb77333c9e4d986f5f581419fd797474cd8b30650f6c,
            0xaeae25d692949f59992ad4151d7f0433755a28a92c59af67,
            0xd0e75e60e7340af9fa1aafca6e5985e964d5b2c010e6ae2,
            0x8ffa87d6dcdac9ab345dea07a2b52b298d4e30a11d5e7aa,
            0xf2f44c91e6ef05ff371d122fa81ad7c799b4703d48ebb0f9,
            0xb3a9f1be2555f5ae475dd1335c2f1b541efe8178b58c4bb7,
            0xad1770a38c3cca66429f2210799edf02e71973db8764ee0d,
            0xe2f8e68a13a40505a4f5dc14bbfa226a22667ca2d2cef65d]
        else
          carlitzDigits%[
            0x86330bd2c9ea81c7fc71824f029d4c878b2533551842416,
            0xfc4844ccea7b29bfaf5da14dcd1cec45783a242072ba389f,
            0x3b2e5026861cbb1d47c7f1937f8fce04583f437ec08fe7b5,
            0x7f184eafa415328c42f561f5395fd285d5315ad77864401d,
            0xcbfb700b9920af034c85a442aa9a83dea09a3789d7fec891,
            0x51817600f9675729b52869e04b9d83f97e5fc793ebfab3ab,
            0x1f52967b7ed85ac16ad00cc4c5ef9a2d7a64f79a15b5467a,
            0xc6120be413fbd83a99a1767019f92259a57514c92ce3da68,
            0x24b781bdf2cfaea1d82fb52fd0650b31756a12d139b9d084,
            0x40cee5e0ec6542a6259a1ade67dd9901d4a41bea0436692e,
            0xbe4437422e4293429f77e4dccef5e57d93a574ce2c62fe4c,
            0xccab6b30c1cd3e427ba0c033f6311339ad4fbe4615b9f88,
            0xd443ae157bae0adaac510e80c920cc32e71153e4967e044c,
            0x3fea930083aa9d5f3dccde3ec3603ea02ed2a050d6e291b1,
            0x5e447c70054dd8f16b21e3ccdd208c6cdda0c3a6a6cc2476,
            0xc81afcf7c059ec76b1986d01b5705216f53e09180565cedd,
            0x67c1f958a64db8f2bd6f65d9e194449e3a012257960cb550,
            0x69edc76b4d8be0847870af859a3e0ce78a6bcfb206d7c299,
            0x21437072356ab0ca848169a9a939ebd98073be662ca7826a,
            0x2393cd573c9de979b47d81f9101cb4a1eee9ac9ceabb9d8f])))
  else
    (if k < 19456 then
      (if k < 18944 then
        (if k < 18688 then
          carlitzDigits%[
            0x69b9de6061d7856ad62940606d98d7aaf6470f15eb683050,
            0x1e6a9a755d244ce50e60ee859669e2ad53fd47830fdbce56,
            0xb6778a83b1df962a93be6398384800192f663e4f0ce1d676,
            0x9cad05eafac5668f18b416201a5001ec64a6243d61597ee6,
            0xad4a66666b7d4cb293ee12f42f68998a97e995e70e88573a,
            0x2863bc2dc85e39db44458abb6823dad2409fb2d4f060a6f4,
            0xf74c40d7c1cf3f3f9e8db62c21d97243a920c62e0c9d78ea,
            0x22ee707e2595ff2e4f50c37749af64b4470faafe378ca83e,
            0xef139cea8c385b20822981293460da96e7755e275424316c,
            0x25fa6988c832b10412e144557b2a036d83f9f16ed5d7e755,
            0x9baac1f7373811f63e19570da75bde3b3d9649bb77508803,
            0xe0887876baa7af5ab35728d916553318ea026247a61891fb,
            0xa9a4e65d0ed066ab70d0b079e4b652ce728be15116579c9e,
            0xb36acc5189e4b01194c1ab3aaa0a66b79abfa4ee759f854a,
            0x7550a553c39e6b43f45aa91fa0f037b3ecf7a9dafcf993b1,
            0xb83c61dad263954184b422dd3be0d142533e94438c0c3db3,
            0x8fb8a1430c06d24c27722123356320fc06d64ec5557c5b76,
            0x94815f617de40a982dc90d68ca20fe32f9f14b6607f3ca42,
            0xf7e8b30c03e8ede6fef69f7ac39b35242786a608fed39711,
            0x9ba7d7b893472dc12b244f463dd22cc558be46a0a01e2804]
        else
          carlitzDigits%[
            0x88cc2c8b3f43f34267be48da07e8fd7d373674106d0ffc76,
            0x8bc23cf10d9a9f94231ae8a3ca41c23ddadad7e4496d1329,
            0x2421fcb2f8f08eba2f770b90b260dec332702e46cfbfdd42,
            0x7bd7c70bb3249d636f945f65c450bd7a2494c558cfc2cf50,
            0x1bc48e74e44bd3eea302b74b8d967c8498b2c13fa18427d8,
            0xd682b77e1bd8aa548417590fab7bfa11d1e8795554568b2a,
            0x66c0e4deba01c61a8d3694f9eb7441df200c05468e2ad977,
            0x7982374d8e166417ea2cba73f69622be556bd9f0ad52e29f,
            0x24469846cdbae05df5f26b10a9857f5992bdb6ae0d6e2bcb,
            0x1a50431726959f6ec864351500c576b0ae8f2adfe9b397d9,
            0x1adb41cd79de255b61478434c8291abd60b66b8c7178e4b4,
            0x3d8b4081df533343099d0b3d3e1cd44592bed224b8a400c4,
            0x8347b007c563f5cb47e1f91f491b1a5471ad447f2d8ded3f,
            0xfd1ae4b47c10d25c224523ec7dbcde31ffad788f6684decf,
            0x4c7df48cf5a1d91bee826c015229634540e537d9dd3ef285,
            0x46e5f58009d469eddcafa16e558b958ee60b47d68b001341,
            0xdc1c9b734db455bd9a505ac67dabb62b3a75ab864d946e30,
            0x6de4a85b1cc11cf97d756ac2badf769fc876c8dd564bff5,
            0xf0ae73edc2a08e9f981f162ddc73024162662a152c298387,
            0x9a0d10e623ecd4aeb1b45aabe7c6598fd5cbd40408f36bee])
      else
        (if k < 19200 then
          carlitzDigits%[
            0x4cebe0c467ada8ff828bc3ba1f02a4c79433db4e2381011a,
            0xbdc2d321e5f9757fb7a447df32ff030d382963157ed38c1d,
            0xb3b4426922443152d85dcc45259306fda6fc2bdd9d44a23b,
            0x462b169df08e6be0908fc692ff704dbdf57f23d7b08d95bd,
            0x57db73c726aeae32b89f189633b451dcc5f1300b4e13e113,
            0x3bf57a39cc641a0d9de0d5f4c0a369921ad93f5a19b695bd,
            0x55c409404a3e05edcad91bb47bceb9e073fda6aabba622b4,
            0x9774988eb43b5518019e62a652491b70b5246e6c48ac8770,
            0xf58505c61e47f6fe0b09f25b5bd3964852984afd2170b755,
            0x25ab6b2c3e77f99d15b3b655bf09ebca10fe507e91275d00,
            0xcf90e63b20d14d07413c29492ffac33f43c23d74ac449bf8,
            0x4779b5bc3d26d68880c3ecf173e5e2b731416cd7ff290f3a,
            0xfde59f38d91345a9bbf830b0953403eb440237824b77f9d9,
            0x16f54958530d44a19f0fbb6788a0b09f16f88d0c158374a2,
            0x94201fe7dd26ceb2173eb7d74903e923cf509af3d2f16ec,
            0x8fee5446234a03d06c9d3090c7580865610470d1c591eccd,
            0x28faf46585dbd5467a6f518be9d10497e896d84dd875a159,
            0x40c787f62a36a9a1ec99880b9f9afd1f4558229796d0160c,
            0xd7fd23dc5e70906e4254ca4e0576b2cab93a45ada2e9b59,
            0xd094959e260e506a8605e112392ec6690c55e7337b3aa9a3]
        else
          carlitzDigits%[
            0xb4b6312fce0ad953869a2096657f8c5d2dd33017748b2a4f,
            0x2a19f48b89bbaf5e02d6c8eb8412869a5492f95c5c4c0d90,
            0x70c777086e2bab55f9b999659b9a954fc4b9da15391f1900,
            0x426e963cadc9b9e5a6c50e016664f92eb401e35aea066eb8,
            0x1eb75e163609045e3e0b018da90c67da0ef963a177fca8c7,
            0xde08ea4236d0c7070a38924aecc07734d38d8d2bec775ee2,
            0x44dc30b630d4ce28a1f20cf0d7074d35054fc8f6e32d9ff6,
            0xed1bafd2dd30c25ba2283310e7f4626a0fc281a2a1b1b1d9,
            0x7ae6215ef328e496ce25bcbd89efaa130d04c7bc00c31523,
            0x36a3baf68bd5d9c74955c33d6493fc7a3c5c8c92a5770ed4,
            0x3475c829c0e4be0a60e5e8f394bcbba912f8be1478f73730,
            0x9a2b0259549e1f4911a97cb4ee4888648a6e16a65fd252cc,
            0xc79fb8dab41bdce108a969aa4e6d62f0c7958caf37a8b0f2,
            0x89906dd8de64ff322a12b11315619679536c4f19a0303526,
            0xa328082fd7673b8603a26e0186e10a20b1a8995592ed6d74,
            0x539bb514017deb3cf18ca3a56306a6b87424bb9fc3712179,
            0xb270d247ec4947ebc3646b7f94fe6889312e110c6af1146c,
            0x6a36c2f983b6bb87d865da412daf480d3dee575b51463d3e,
            0xf8254c8520d8031711e6078938ef494af7e33347358d869c,
            0x30dcc8c272b0b03bf2f798e07a2270ea0715704e4d7ef197]))
    else
      (if k < 19968 then
        (if k < 19712 then
          carlitzDigits%[
            0x24d7524da9bd77986cc49bb3b434e4d790df63aeb01845fe,
            0x75374828ece70c532c3d4f8fa05bc946d5a6c027fad470dc,
            0xbfa107b27beb71f4b4fed2f4a672814f32fb77e488a642e,
            0xdf0ec4f09442caacc3f6c0d873a7d337e5695cf3a5f42d1f,
            0xf27ba50971ba770942aaac5e637ac247e1fcf34fd4f1fba5,
            0x49914f407264c26b94acf9ed3b974989ee65ce1f4bb97331,
            0x5db593557c606341c0b03296382a13ab5e6c2d844b82d62b,
            0xde26eaa7f052998f9cf14dec028586f90427d94ec1624068,
            0x4a9e795b2da8e0559b5f586970d0461685208c101c92144,
            0xdb8f2ce6a7e82cb675c852df9e5f3983f577960d067257b6,
            0xf77c1862a0c2a261febacbda3ad61541f7ed145bcc2eba9a,
            0xa2531951816a4e47fc250e37de3ad7754d639ccd17a3fa1,
            0x24ca7e8bff5d0ae239cb0f82a840ae630d91b4680032be46,
            0x29f0ff38df52cd111fc89d9a419fa21022dcd6c8e8121b71,
            0x6407987a1d4ffdced73e239f8dde8d949895c599a57a3ff0,
            0xeb4a8116d5988114b8173206f57bc2263d269945f685c8f5,
            0xe4f97a5aa549b33af60e205835f45f1d6c0c3052ba3489f8,
            0x9a567de8c2e6750e1d0ad65c4be1f67ea4b2272e293ce98,
            0xe64e0c5f899b70fee750ef9ba9c873eb8193afb65e7fab4b,
            0x8bf0889fa39d554fb0627584c04354f7ec43aaf6f4759e2f]
        else
          carlitzDigits%[
            0xa07ae0eec3197ff499935200e977262d8d41e95f648a08fb,
            0xe5daf642a733b34ac04eaf19a9350d94cf06bc4d022fa5c8,
            0x962c6904d3ee2486c84b303aac64feef54a12f15b12db9c,
            0x3b50dc75c52ed0c725c0efe0acb0f34f846fc10600aeb66a,
            0x3452a4d0749d2c54f862fd2fb03a16d62bbcadbde1e990c7,
            0xf77448b3fae38802eaf99dd02ed681590bf9e4a29ec1b9b1,
            0x8d21aa9500f6824c5a5bbaa249e21c3564de2cd50d72e3a0,
            0x94f6dc3efdf20a36b75f0672c6a0fe136571586614713c46,
            0x74fd7710f76d0d053f015cb4c69531d2238aee0080e2fab1,
            0x47651171754745d5eb103780dde37e001a1247373ea239c8,
            0x70f941008546956e7c2941e1a39b33d76e546ebe8a4ef16d,
            0x148392ba41f448dde2f0133587689d2fee61c99ba3a9960c,
            0xf354b4cb3de9bf49df34edc0405a199fce7b68d1de643e1,
            0x2cb965cfa2ce2edbf85196f0dcaf0c03646a1b3d69594e94,
            0x81094de2a76114b6cd893a90dfa239d554a1db8009fb4c3e,
            0x1c9334adadbcf6dbf4c5043ad43dd8b418813324716047ea,
            0xf0ad4d0dc6e3335303ed9fae8d9cc2c2febb282fea8790c7,
            0x722e317504ba39e54a71e0c34793b1546bfc3d78c18d13bf,
            0xdd19b2b38c715b6823870283b63ed704eba971f3e0b460df,
            0xc4fc238896a8ed0c0af2e4003ac503e0818cb586d297c50d])
      else
        (if k < 20224 then
          carlitzDigits%[
            0x7b9711939552a0b08e5097c70af7bbc5ae05f78391116b8,
            0x518f0c5849d608f9e7298247648c18e55ef9fea0af9b8a8a,
            0xcfa759a6b4ee5c770a38457a4b350df065c491ea132ab8e9,
            0x9180a5ce2e2cb7feeb0f51781cc698065ed455592820a815,
            0xba2c7c2ecfe3019c83979e5b472a6a72722f52ab9b764c94,
            0x75834004985e77ba3c8c98a6c90486fc2430f359e2650191,
            0xb3e3d56af2f17fd3a724fa0ed33d7f097ba5cf0776c57c75,
            0x22a7a364623db650db1dc23d28530b3d33bda1dab1c03536,
            0x8a3eb0a4a0ac038931dd2716bf7f41f8cefb38effb8d4a8e,
            0x3cdcc9467ab62c2fde9298ab1a77917e0713b3894965fa0f,
            0xe0963356d2eb0551231fad9968652079f1fb7008d5d16b80,
            0x2baef6f99e59b8ee3e1f190ae991e917e7931c59ec7e755a,
            0x60220696abc1a94e66e78b17af629a7ff5d982f58dd21003,
            0xde73c63b199fa9da96b1c9636160ef9ca195edd2982706f8,
            0xc9b7f119940eed6b72041dd9095077bace35e353796aa8af,
            0xf760e4326b9085e5387677451cf95f05f30c9d79bfbe1c82,
            0x4729b0043a26b540d4133130bf44b03cd0433bd1eb2fdf4c,
            0x4d12bcf45ac44238be7c2dcaa08c0e4bd5236c6373f395db,
            0x5ee3114c473f74efece7388f0b19b2a111869b4c404aee82,
            0xb9c2ba7609d493f5016bcf73640e1c90f9c38cf2afc3062e]
        else
          carlitzDigits%[
            0x8a68d4c2de517e45277e7f4b6cceb30947302df40dc3d98d,
            0x44a72028307289a0b12a2cf0b5a516f3b84e81c29307d7d4,
            0x5d4e7c821c454748bc662f80f5a43a5b7303946334b7fdd0,
            0x15d0bd6b7be2347b1cd5fc5e0fe4bbaf0856c38404f2dae3,
            0xc8c35c3ef3d0bee38947ef93e4891f463a7e89b1ba711a7c,
            0x83565227244b7bf2b313949e336e2c6ee176206105e828d1,
            0x2e5f6df789e3d68e73e66f8b7910469f6690db7b607e4d9b,
            0xa0b1e705aa81ae7dff658eb7df6ac99f8339fa37afdf6d0a,
            0xf570aa32f9d7d9a4f5228c8e6476654ea359e75aa9373e59,
            0xc917ac50110f04686a28756c89ab6651ca71672265deac2b,
            0x684f2c14126d48bf5f0809ba331bdad4fc4c5347c31062e0,
            0xb240d39ce5a15ad3ce74d1ec6fbbed8a1e22971e82e6fc6d,
            0xcbb7e21681e33e1fdc98ec71132fa4ad67ed9e1abbc38db8,
            0x303186e320d3f323d01e64f1f87743e4d21f1f4f4f6d8c8c,
            0x35970c4ffa3b03af4bc48bcf214f15946c0f44e470fec7f,
            0x10e52449e826a4ca45e02867b0a9678c5aeb4e06b914b7ff,
            0x57d0084b66f221dd69395e260b8e33e0bcf282b307d54a91,
            0x6e03781c979c1c5f0d90671e733526d08167d1ef402ed367,
            0xe79ec1c8be3c0ef0eb2b321990bd919972e4496117a03ee4,
            0x426e372e24fb199ee580261d3e3fcb25f1bc920d9d2365e0]))))

private def backward4v5 (k : ℕ) : ℕ :=
  (if k < 22528 then
    (if k < 21504 then
      (if k < 20992 then
        (if k < 20736 then
          carlitzDigits%[
            0xe7ba57dd4be635c2d4103affa267ca2208e7a5cd0fea661,
            0xf2d04d6ffc0b1ba744ad71acd51cbd4499a758370c885886,
            0xc20dd07966493aaa4e80f0776ebf4d7450be2378338e8f32,
            0x7b193899ec6b6bbb8208018df42cdaddf4f572d7a7644f8e,
            0xef3c7b8c7da40f058ea64c6f0356c354a3133cd8df3ff339,
            0x7fa944200b37562958aacef0ed8a95fef629e7daebe6f18d,
            0x19db9b025b6852f561b0dd46a0ab512e0df2cf8531f35e51,
            0x266e4b0611391cfb9c97703c006d0219db35ec88dae7d1e9,
            0xecb7419ccad4ee70b95836e21f6b04ca6c3a2489b2f9c2c5,
            0x26cf7963cd637caaa3d442ba875298e0d6bfde6901254fd2,
            0x9f3c3cfba563a3206773c2dd9ef59557ef3e147a2c483947,
            0x8fb6284b0540eaac1b43dc627f20fe36abd056cbc97e7f7f,
            0x84112c063de98959bc6f17c4b4c8866ae4705f8731772e45,
            0x95d4ef28d3600da20d41d8f7461a25e62dfe9828b4f2c270,
            0x19c52471d54887fe4739d3e55d7aec55190b457bba7431a8,
            0xfaaae5763e78b1d5b5dbe806a541b2236112c943a4354b00,
            0xe7bbe58cb57bfa7aa60fb53963349553da058a5bbe04ddf7,
            0x193dc548080ae6c1f6f8bf2ba0d62ec77baae51346d40693,
            0x4e6af05a855c104da6862fec2ad7fb73839fab965596d6eb,
            0xd993dc184998295ae84eb12a403e06b52891a94a718f8957]
        else
          carlitzDigits%[
            0x9862f4ee5d38e4159e1e67004f65c22401c8495e05628dae,
            0x6153f8ceb53fb552b25f8fd88a37305cf70f5f59720f51df,
            0x6915f7f94e7063ff7b18bb91b5c614975eca1010d455bc92,
            0x2c55a86cb113208457fb6b192998e31590ada5ee528fee8a,
            0x7d11f45fd3992e66087595b4600a84262e412bbf6f0d831d,
            0xa9547c5a3ea2e440107cb7dcbdd7556ac3ffb45f8e29fbc7,
            0x8944aa051942a3841162f7421403867acad1abd7015a3374,
            0xd492be2c3d2a0851a5dd0048c938ea7ba39031643177dd4e,
            0x7bf5271ca311fd55fce09d89c14d20d425ac8308b372f7f0,
            0x3424c0b23f4e47c5a71b879b3d032d7a9e99459c38323c16,
            0x7c9d90d09c16c32f4bacfb799f8981bb067066266ac1b2de,
            0xdc9c94e05de85ea52da08835e5a91328167a7f9087bd7e5f,
            0xcf30ebee73bc91469b5d4130111959e9dd65514d0fe20b61,
            0x92b79b9bbad576d5b8ad54125e740bf65bc23c990409a167,
            0x420cf8e44ee738a37f9ab2a8fe0719eb3405d43b00e06f36,
            0x12f56dd2fde7f9bab4486aca02d86c440e453ce30cce562,
            0xb5c24645c3831f5b819d38dd0cdf02c5d13d06207cc408ee,
            0x830f3048e5e1bbbb41f7e06f43cff874c08edbff820e39a7,
            0xff1aa4b2ec29d3084298c3b97619dff3dc615ed77a64d77f,
            0x293c7908922d0d0c7e8c2466fa32c36c00ed7835d4a7fc31])
      else
        (if k < 21248 then
          carlitzDigits%[
            0x11eda969fbe677c809e4356362b7e9894a995f8178d235ef,
            0xdc0e0eea7f2201a1e9093294494c5de101e03ab4a7c2ca8f,
            0x561ed8af94d89fa90fc75a1e605db4d0fa67bf28b3ada967,
            0xab9f0ba7a61d4fc8ab1732fc527d97bb4ec86c91c0a07dd7,
            0x35ec3828ea7e9584e3829665d688aa82f1d298f392bd5c80,
            0x707baf041fde56fe8c888f31dd1132b5e42d73b36296a3d0,
            0x32eddc54d6c97af741f4287c20fabb8f23b6230ba090446a,
            0xcafa62b0e27fbeded864dd6107a35f0d80ae9e9edf417226,
            0xb023bcd4c0e09b8e317e6620b9394b6acbef3b2b048df7ef,
            0x205bc44689bca63948cf30c442e1f0edc69f78894016e73b,
            0xd53e2b06588a0c928ddd23987b44105b49b8c0cf052a293a,
            0xa958f121979be7862586742b70522f16dd955c4920710d29,
            0xa08896d1ee63293774bf9b4ba92ac0eea17890b4e51f1e08,
            0xfd45623f0dd9291647984ec8e42d6cecb2d78532df6fd3d8,
            0x9534b316e90db36b8e34d9fcc946f4c9c940e1cc7748b565,
            0xe1a8de4b64f04764c6f6d14e65ff3b245f337d5b3ce89ca3,
            0xc778329238f4e0b8ce4a86113d87f0f7224404fc1b2b17f9,
            0xed5dbfb15907c724b4642916facc4bea5a637c00233f53df,
            0xa2e03970076224b4cdb27d2d0bcba91508488ce4098af422,
            0x94a3b17bb4d01dcf2157f7c864a3ee827ec80ae335171fa4]
        else
          carlitzDigits%[
            0xb850b873df1008e466360b4bd0c8f70a27f3adedafe05cbb,
            0xc122a22036c89360a583be908607ff32364835e1330d2339,
            0xedec2fb6de2f459e273a236e9e8c38c350a3d500fb7e3dd9,
            0x97c9915e8326a4fb3ff0ffa38ae7aa43057ac5a42fdb0442,
            0xa3a21db9b7d104d96d408f1174fd9ff7f9220d0733211498,
            0xaff65477954a7092bd100d94327d1042d563c0def7d8ed0d,
            0x29ed78ad9ff7a08648f64e8a06b2b2d8fa99ff42ac78f51b,
            0xf06fe6fe6fb32ce377fb9873c7f2f847efb83056ad593b00,
            0x5959e237915fb9884427ca44e2536d2caacbd4e28bd7c5f9,
            0xce57e49d9f00f45b2e0475bf598d8548cbb0e746fc4aa439,
            0x74cb5d94161e84bbf089c4ae6118309d6c1e42e8c2c3a230,
            0xbdf5dd03c5d172876e64ff9f4a3ac409d2b58f0986f20477,
            0xcbf7c3056394b901d915e7e50803ed1d3f2cbd5f54432738,
            0x4623fed2d8a29b2d7134a57377374a42fbdb0c3733fda33d,
            0x7a5f75c389b87c2464da18ba6a8ab09246a0752d4902fe6f,
            0x39578c9f81482cd8ae5d962a4ab75aa8a813e863999b7d5,
            0xd10a04697962196982e9c527e68d7ee7167088bb5f9a5a84,
            0xcf933920d64c19360dbc785251d564a08a664d2e24ae767c,
            0x17883ff6660a6f27eb1df2fbd5829d5e7d2055e135f05716,
            0xa4efc228e1615d8011a97e46d607eb06b3a8de9c995a4940]))
    else
      (if k < 22016 then
        (if k < 21760 then
          carlitzDigits%[
            0x6d351c90eb05ad6e192fab7c078d1fec6e7027b66b0a90d7,
            0x993591f068184611ad70b415acafd2aeaefaf18547e7d658,
            0x6f4bca681055124f94fa653437c9071936c61c8c6fe32cf9,
            0x9abfa5fd52b017b1d96e7465178c001f58ae0979ea099a87,
            0x550f0c62b870aaaeede76ae08e35b94214d499340ce17b1a,
            0x29714ed8dbd0358584579b2be3db0c2b0eed3dfb1bf6565,
            0x78fa4267c6073da382ad8eace458d9c02c353c21f0d298cf,
            0xe303f06aa5b176cb47c6e0e743932234277e9b7eea0f1e2f,
            0xb15408e84439a3183366083363bdfe2e4dd5a272ca4aaae,
            0xbe7fee0c6bae671b8698046f1392829360d8f09ed2c8c341,
            0xb272e487fab91a354ad20f0c1b4cda121d59998f64fb8ad4,
            0xe777ecc0be19e852ee260039d3555d5a8b095761aa2f8101,
            0xe9c5d7758eb8e211ebacb0db99664cbe572a1593fd9c3492,
            0x927cb06ee94ec08314682d62ace4686996b1abfe05b6aaea,
            0x7a30bd52d298f44b3466f1e600774795abec2a52766b8f53,
            0xed6c2dcb8982df63e63576dd8fd5417b47daf4f06c8e3db8,
            0x888ead410308d79c786a378385e2bfbe52de4dc1456d6fd6,
            0x6460be0f394408eebd630e7ca518c9bab2f066048d76bc43,
            0xb3df4712279ccd270e80983b46ac3f163cfc8cf8befa38d1,
            0xec85cdfc71455becc723e796adb56cf5dcda43b6a40c231a]
        else
          carlitzDigits%[
            0x98ec46a28ca2eca1127f46d0d2c5cd6a3b1d9409bd44b97b,
            0xd06be6714eca24405ea53e28d41ab310fdbbfc6ad773b10,
            0x454ce9dfd8588db25410656fc48903344710c05fcf8b44f,
            0x57f34f1e53edfd144e15dfc2c38bbe5e273e8b00bb93a970,
            0x5ce4913df4480df18700cb581dbc5cb01a7040232a1c2a42,
            0x81dafc6eb3994077bd9ea80f82623e2d597349ca869ecf56,
            0x6389762ea0d5ba9af256f6d8dbb6e597300038527e04d5b6,
            0x99e5f6094fafe2616ababe699f561796498a7a930b9b4297,
            0xac5bb445d95cc03746a82dcdaa2972059ad5c326290eab6b,
            0x59f295dfbd911b74385d49a590c227046d12ab0e78a59573,
            0x185ff5bd6def8a1846c3a4a0ac27b0dcd0df122310aba525,
            0x727d4a5de17f27df498d5accd6992bc7e333163900ff20d0,
            0xdaaf31a605a1bfc844fce5c75baf342429ded97a670c0b33,
            0x6504d4c024129a8b63aec2cfbc09da90f235597b47e47cbd,
            0xd439550fdebe650caab02415da54a37ba27a3124da3dfce1,
            0x4299318082450e2e832965eb5b9e7db1d60ba7bcaa181203,
            0xdf1d9eaa4cbc7c855bb038852b2df02aadfb2d83c5836e59,
            0x4682aa2a740011039f01580c266d5d39e657574bc8e7e175,
            0xea2d3f9e2f69ecdb9c9754c9fcc017e504e0b55b529fd67,
            0x7b0f556677f40ab88dfe12bdcf1b7930744e9b470edf514e])
      else
        (if k < 22272 then
          carlitzDigits%[
            0x6a67b3244c8fe9bdac8d233307083cd91c6a53104262c1cf,
            0xfe23d4d7c2b9463b3034b0bd78fe3e88d1a0f31762d20c2c,
            0xc30bc3f501d33051d604ebf5387f17fd626df4982fc06dae,
            0x83068ed2082f3f9518005267d474185e4fb254f7a2de7ff,
            0x519a04c6c3bc9e2130dc70fc1a45103c86617c5d409fd543,
            0x2ff549292d44c2893be597f0c0aac9a9c2aa1f4e584d740e,
            0x110c0db078920429f979dcc6ca4ec0636c7f72a7b386c2f6,
            0xaf91b9d4b5cc511607837d9651f98e10f536fe2cb92ac0e6,
            0x279ce3a00632b6f8cbc2f3081f149ad57df45501bc00bda5,
            0x14685a2e40fa03923bf9c630ff89ea0b30a9536e9fc057f8,
            0xeb4092823db00ca61bbd7e4702cf1f29172cdd44cf1a5c00,
            0x4000b5463f4287e0cbeb077135c64d386b449bdc871eab76,
            0x2dafcd735ebf451e3a3e26348cbc573acc63882233bd67df,
            0xddb25641fa684e7dfcb3f2f8cbe380b147aa5b4533360e3,
            0xef61417662d527ccdd54e767c4b59e6eb9628fbd30d71588,
            0x9a4e3697ce6a2d522d5c7c9fb767385a39dd00d01577a92f,
            0x2d22e65f96d3875e0776828a2b5198de4e90507b785d559f,
            0xc367eea76ac19e5059e7fb892e23f2c59def4901b230b,
            0x6069e62c89e819918487cb01e2cbeed6befba2a2e06713f9,
            0xf975435fca0cf86bbe0f694a09e7472ac86fe0f1fdb2bd79]
        else
          carlitzDigits%[
            0x86864c5f082bb0d2cc1204937148f46999f150e0f5ec2d25,
            0xa87ce9099069960e6e27f8eade53aad10c904578f4560961,
            0xe0fe97fcac1d2d3fefdb90ebd482c63726f9b75741d48f06,
            0xd97b6a2e5987b92784dbca29632569eebdb39f82ca2f9cf9,
            0x5435abdd70028d445a058de899c826958bafe7a1e304af3f,
            0xac20b4b342f1e886483331480ac5cf159fdb6d3a0d315f36,
            0x467fa21a3228a600adbbae108126b17be64a77dcdb0957f1,
            0xada83f351f1cc1cb3a883500fbd4325adc42912072b1abdb,
            0x18f4a1548b0ca4c66cf739028e30328b02c0a47c0d82a283,
            0x20a0cb33f7db93ccfd721fc6243bdca2b9f0087d279b03fe,
            0x2ea5d479b2a6934936e1527886b4a5f63aeb5746993e9691,
            0xdf14013946c20371a369f326c78ca6e3c16bb8a3a7922abb,
            0xbfdc18ac77c15e240b06459a7e25cea0b037176c67aa3ee2,
            0xf58d21ae36551ec58a45d0111bbf91a443d845c5fe20d884,
            0xf6ef652969f40d8751a3de4e3ed28bfa717d9b289c394148,
            0x67c7aad4d6bd69b9010a8637cd1b48d28c1eb217621f62ed,
            0xfb22d305e2415fb340847c4dbb7ad78827be45072e8bec62,
            0xf27f02a282ef39cdd06bf6452aebfb7d28dfea1998c590a7,
            0xa620c6d180e30a19b181e4d434a04fcdce8319afd0ed7dbd,
            0xf15b2946802a7430388d60df83df302b07cd79fb4760c297])))
  else
    (if k < 23552 then
      (if k < 23040 then
        (if k < 22784 then
          carlitzDigits%[
            0xca90c573621117e4d5327243abd68b2b4b606da5df2c59bd,
            0x46e0a9982836ae18a0422fd070658670f34c6ac9c71fa770,
            0x5d0f0d441b0641ce3d462c30c054413208a3b620ca3be2de,
            0x84d68d77afee749befd5b9848c49babd137abb84556aac03,
            0xab608bfbbdd41cdc15638b33b45edd68fc378c81315d15a2,
            0xe8be0a7e154a2791bd1cc394134e94421557405bf5b4ea57,
            0x288cf3dd843bee1e3abf51eb1bd2e25a429d524b44452533,
            0xc02164982fd1af4df0cf9a51c3f29cbfe7f83136955e760e,
            0xb2413e2379ed59e284ff4d0b6190f92cb6279ea2c85f94b8,
            0xd5562710c408b17fbe25c1091922041eccdb627a7372b5e1,
            0x6bc7a2648bad7f3dd78cf0a9c71d76f9843f63bfe221401e,
            0xb2d1db3ddda17a47ff04ef5cb7ba120fb732230f58a14c6b,
            0x32d62319a34a71f2da06c41d0f031eadb14da61feb46ae24,
            0x923142b3f0bd2a591059c493b9a140acce97068fecedb1ac,
            0x141c69c33b287e336effc8c65aaa512f0406faa6421ec883,
            0xe95c6c93a37930ec9e6e56fb2b82dff429d876eb8e757ba,
            0xd2a90fb04a32095d19a928b48ccc2364dd7c8eb975a98a8a,
            0x87c03825368999fd0080646678110ac05335676c91a88b63,
            0x49869db13615c6544bbdd2e9dc8a9e227368413114a062b7,
            0x656b38af87f12981a1c0ae75eefeab7570019bf290b248ac]
        else
          carlitzDigits%[
            0x1c354579c505374883e1b2e844b82b92aacdc7e2d86b77fd,
            0xddeb0c82791a1255c9d947b4918a99e3d6f458a22b910aed,
            0xc6fc78d8f570de96072c59c25b815f304c54ffa86da92f6e,
            0xd18251f1ae6ed7f1eb145368946b90936dd4719d4030a625,
            0x25ea4e2f64e6299d79b8ce2a3674cbfbf0c2db729e6e5898,
            0x515726249eae44fbb78d82ae970438e8246cb2b723ecc128,
            0x31c5d656e19d655b5c548ccc16f86c8e6933b90640849464,
            0x5303a351436ab3c1d5d6e6d9261f0b9d708eaeddeac2e933,
            0xd031baf458f44b3a30c767ed70f84a17c2a7110717bd620f,
            0x425d46c40f212e3214cd88d12231113b86faf4ff446fe1f7,
            0xa70e068e4d6b08f27e924a967353f862c991003917c2ac8d,
            0x2bb87771905b915e6927a4ea3ef3de5d219757628c6dbdcc,
            0x10ebf472aa41ae5df5ef98e18ab2b2066bb869f7f35c4d01,
            0x677c1e004580f929f6e74901e214651aa5e1eb0a9f579b58,
            0xdb770f531c00f74646070d66f97d44514f1761fefc64b82f,
            0x9c40f3c3d1f118e74af623482ee6d70b134d1d5d3fc21a1b,
            0x412e2ca82caad380ac22625055250d7f0e4bebd3fb26a71e,
            0x3d2f1eac59a8c2a43f583f68c26c65ba8cc3a3831c76f3d6,
            0xeee44d520f1924e5bc163dac0e37b1851196877c7432bf23,
            0x1d02d8b8a3decec2e57063ea24308ddf3e400d84a2bb0880])
      else
        (if k < 23296 then
          carlitzDigits%[
            0xf152b8e61cd884169d137a047f6eee2c25bc491255a90c72,
            0xe1cdfcb2bd0db35a86f7e9195af61fdd5e0ba342be0b89da,
            0xb9c0960d8af365686c2cab77ef36004fb9cbc4d3b9d5c29b,
            0xf24d1471d1ccc09ab5a9af0aac56e56b90a192864716254a,
            0x315243955f953e71e04d2961a06e44d3a000aed861f386b1,
            0xb97435cb1ba3ddc369bbaed38ffdcd5bc3ae44768e18b8f4,
            0x8fb6b10d1788fa5c61ab0e620ea1163248d2a3fa9d6acfe8,
            0x8424fd6d39e18cdb21cf19cecb70fc2a3ab0c7269374294b,
            0xcec54307cbcd2d1a7c565ea0c3f5b12e2568e300a2123bb1,
            0x5f05aa755241aec41326cb46fd96cdde1f254166ad58281c,
            0x73d15a1089e41a2bddaae162e99561875629773d2a4011b3,
            0x1dea9850451c42b98070db550ee8b2af36ea8598338abe4a,
            0xd7deeba8b2281b74902d46e8105d1ef997659f4cfce3866d,
            0xa0bd43de1a919f1f99d9b7945c9d040c50aa11d9e749cfd6,
            0xd6cb25e262760ca16ffce29fbe5679e2b67dd4970f6c6e4e,
            0x164b3c8d652fb91fb447bc2b0c2f66a038e10b2a90d60523,
            0x324a4a0de4233f4f367d5a1e285df4407b306027ace110ad,
            0x820691b3a6f67f074d0cfa4b737f97c4464e03be318c58b6,
            0x291b08849c7e030942d9600f7cc0dc7bd2e55b536f64425c,
            0xa4bb47894f27b51da2de4c440a45a252a00a7144d9f9ff3d]
        else
          carlitzDigits%[
            0x375b9e0d566feedd48c5d33596237aaed8b5322251672500,
            0x7bf24eb4fd131f9b0edd66bd9e5db347d7b87e2148b248c9,
            0xe247f14d254bf9194ffcc7eb4877965444ee307e5c0825b4,
            0x231392e71c14da75236e2296b0abd07cf9e960ff6cc42acd,
            0xaf7d2489452ca30d30beec5d03be2243230ebe4bd110c651,
            0x5f3542d0d9b7456fbbad2a6a6d910bb9060b4f346b747082,
            0x10c39ef9729c747de540d6269bab442a0972b38b6ffac613,
            0x96dfebe931d452d094f06378188551e9b8a7364ca7e4b7e5,
            0x86b7ebf93285567658c03452ded5093465760db1e2098fc5,
            0xeb49d7610aff92aafbd712929f34b9f0d4fd56d30f316aaa,
            0xee542f8ac902efe23cbc7fdfdbc8f96b0f1a942bedda7c4c,
            0x8e3739ef022aac5c1993fa8203e1cbffabdb65d1917a9bec,
            0x244efc993e0e0b2a212b0ffefec899929431b407f1f84d4a,
            0x8ce52b29373e9dd95e3b1f33c742aa643b14ade8fa7afd71,
            0xd2646e3e8f428beb8330f365bdd10dffdcd241543a222d70,
            0xce7ab677b5590735679a8d048f7bc61b59f6b92c44b588d2,
            0xe2e8e3eeaa95a0eae52f6d997ab44199dc08625ad23e913b,
            0x995687ca8bac610df34ea077e01e3c8e5f8b1231779e8a9c,
            0x1c58cc6f9522207ba79a6d612d11ecd19135a39e48ce134a,
            0x3bf11cd5b8909673f064753ab079b4be2bbbad44eb658057]))
    else
      (if k < 24064 then
        (if k < 23808 then
          carlitzDigits%[
            0xa3be20df2bcb3ad06edb709cd354ec696d03200b953feb39,
            0xa8ee6b25910dcc765a1f4eab7ed31b5f8a98264f0866c1e1,
            0x1081f58e2f88a8c6794f87efd55ac2df64997b16c19af303,
            0xf5454e38050f89ddf6600d40e2dc7dd0b43fa63aabf7f699,
            0xd154d11c608dc5fde174dc259fef7320c6f6197f48eabf5,
            0xf280c4a311d16fe790b0b04b85f4f30d672fed359eb9d939,
            0x402ba69a3e7cdf18af229790b9856f3785438acb3f264fc7,
            0x8d1e1ed91dffc6e123be3246dc446582d0832061717a52db,
            0x8eeef1724f1934851cc5bbdc8eeca1e70a14bbfc65e377c2,
            0x32c178bc93de87d1294023d634fbacd17c598cd93d0d073a,
            0xbf9f8295296dcced2e7ffe4b6a37dff3aba17cf586fd5d8,
            0x5f1d07ae43221efdeff9eca4df4bdbe76f7e8aa057bd72a1,
            0x5629193955821413088c7a5a591146c04b952d6ac8a852ed,
            0xd78ad38ca6013e5babd170d995ba95eb40e0497dac6012c7,
            0xf368fdaf32658f9c17d07e34ce9e4a6f90ec5deb9bb55ebc,
            0x503fd884747dcfbe620dcab7a1031aa68419138f425b22b9,
            0x3ea7d598c62977c71054d75c00bc64888d2df10ffaf3b42a,
            0x1acb0297433a36ecd3cded71291fb86d2b5ff85f9ac5aab4,
            0x8620fef048d43aa8109ea5e9fb694630fdcf1a5791dd861c,
            0x545dfb41b9b7383d38dca8eb6a1891780459fc114bc5daa7]
        else
          carlitzDigits%[
            0x78bf08b4822d8cfaa308c9b40f0a92ddbc25eb1483c3e1a1,
            0xf933d54be59d63b3b1a489be04fd8108f7be1d1f44b3fc27,
            0xfb75836142beb94cdb90fbc90f17cfcdcdcd4e589f412eaa,
            0x32305eb7a0e8721c5024040f30714ea8fb5b00b30bcd3c9d,
            0x761b11c5a036ae2e9effe8e38385d00ee5ba76b54d05ce63,
            0x3575d0296f95ecc8dd67fae82eb579bb3a85c6db1827b786,
            0x92d20c2a6dee34819a1948f7becfb0e60d7f40ab5ddca2d3,
            0x567179d2b678986a0c41448a7789ce206776bbaf642cdde2,
            0x8f9631c086789e436bd4516214eb9de647cc622911d020e6,
            0xa9aabf2e2e79139563bb6e790e856b52726553ed9f6f5068,
            0xb100b95263919f4755f4e04116d6ff127bfdadedfe52da73,
            0xc38b337c3978d200d9022d107fc64a32a048e5c8fb01d76b,
            0xedd8bd469d60453aba442188e26c5b2a6402d5a2003f88da,
            0x68e29d6677ae14ddce75fe7b0bb8b019125483bc214b90e2,
            0x7042b83464d091c47d5ae7d774925d0639258a34bcef0dc0,
            0xa2fe7696390ba5d0a3d2a99082606c445d46809e54506f49,
            0xac0ae05d8c89fe7e030637aafd3372d98a984360d47fb5c8,
            0xb05156f5ed2229ebe5279dc9d06ab4862f19b0b4d1580409,
            0x9167f632ad46e9f105634cbce15d7212a719c5eac0269738,
            0x3f75c7d11809bb7e1a38216809efe6fccd366697ee90af69])
      else
        (if k < 24320 then
          carlitzDigits%[
            0xf8f47ae269835da2f8f28ed377df457527f92445fed7fd61,
            0x89592d030ab4e9b442da6742f8c313b2f2d060d5d963578d,
            0x94ad4c76be920c69bbbb15fada78bc8add30aa66dabd5542,
            0xa1cf5b0d17f49d43fd4f192fc3cf2f9424dedd3897fa2b50,
            0x7325fdf6134019f59714ab491d700fdbdd40417dadbc3da0,
            0x8c8287476f59aa7546585a05a164da1c79c2691c37858a05,
            0xe49961c2a58fadb2e31ee31876f715d93d0e2d63e62955f2,
            0x89b427a74e79e1637612ad89f0663207bdaac21315510a9b,
            0xbd6be473b565a0b9c7056c0e28e776db84edf86633e642aa,
            0x7ff2ecdab59d4d60a8507958305557006838281feecb8149,
            0x189b6bad75fd3999094778a460388afaa0f29b6670d367e5,
            0xbc9c4c51ea1b12b3d33dba9c32db68c06fb1742ab49660bc,
            0xc3b0915384aab6f04575f4176b4792b405beaf38fc8f933c,
            0xa31c9490ec761b76a3f3635932d9dabee36d4b7733541d0e,
            0x41fe960eeaae4502e6d5ec031a8802b8e18bbd07dd41c1b5,
            0x78fd05d0714639ebc0ae606ef59571ab660ef795cb79d3c8,
            0xde66914d640866419eb030654b6d34ac96e42f8983f98e1a,
            0x16de2ad27021156993a67ab0193d0879eb548ec826647ff7,
            0xbea7a7bd228e077d79b6f6db5df60cc1556a0fc973790674,
            0x7d88dbe4226a88bf19de72d94770592914e2909809755d4a]
        else
          carlitzDigits%[
            0x50b927e09e37906a40adc3e4838d1de67624c7680acb521a,
            0xde689ce775e06d4d9f703fb4c86e0f2d80f44f8cb1da8e16,
            0x46b94a10f31fdc0e9b9d78602f75f78980163d0d7d6490e6,
            0xb2a67fc3a2d18fa7b9b1d7ec9021020476ca270d7c191d54,
            0x6a0d7666e9fe06b821d6daa85786d993b666dd5800f97ea6,
            0x133f3e4d2d7cec1904c68d31f63e16eb20c073a851d1c6ba,
            0x784942b1d7572a97b62d019f529bcf4352260e338e8cf0da,
            0x4bb3f012062d36ef4ca2df5f7833c244d46dd4780709d5bf,
            0xff1d32cba4253baf42dc601fb5c0d9d9ff55732316a4227c,
            0x3a7f6809eda80b016ac9dc459aebc2c2400970d4da61ccb1,
            0x9faaf8c776d9cab447dd320ac746aa00fd9399d6f6390b17,
            0xe14cfc3aa1a3e41aaa970f9863968ad2ee02d977ce0b954f,
            0x89d376344e07e65064acafe59c06174f61eb33309f59269e,
            0x48544853b1a9b0bc86226f4aab36f4078a97a57e612e236b,
            0x743289d1f4922a7b7c709523c0d14625690d284fedb58063,
            0x8f2c1a52062341e25438f1db46e5c5566f1864857d653c1f,
            0xe39246d14b8c564007337039560223e82daa0c491669bfe,
            0x94f4ed5abda50b6137b5167aec30ae8328505f27e9365d4f,
            0x66f89f063f047d5a3f1d9b05c66f2e282b56f1f0cd625d50,
            0xecc7727e714c9acd072a27982dc77dfbd98ac12331ea2cba]))))

private def backward4v6 (k : ℕ) : ℕ :=
  (if k < 26624 then
    (if k < 25600 then
      (if k < 25088 then
        (if k < 24832 then
          carlitzDigits%[
            0x6909b7b027a436adad2804e8979f1ddf1e6207750bd912e7,
            0x55489eba732847114eb099d5086bc02e67f3a79893fa864c,
            0xa7bb4a2293735ded96d079902d29efa99665c64efce75cec,
            0x52b929f772b7c7ca19bb346bdab2055648de28e911c9b435,
            0xf8cc046349f712a9f9d95aef0e6cd86b57d1966607da4856,
            0x281f81ade30c80dbf547a4b86e211acc28c21394107f85f2,
            0x7e3f475edbd33363803d2cfeee1c7846fa23e223aca3b0b8,
            0xf2b9518de7693ec043c6e8e363b7bd74debf583e9f0b38a4,
            0x5310f8b4144f22a222c7e324bffdd970f7917c0f6804ccff,
            0x49bae88c0133851b24da046552838308c00b703ddf12d0e9,
            0xcc7ac917d4b845d51012ae0bad6706331134c96816f88e56,
            0x62ea78b8b995af6acd8e78998d34dd56ea05b14cb611817b,
            0x8927f5688a63e0db7b34b39ba79e5bf68f0bbd52d6dcc297,
            0x17020633d4bc0c534ceaaa72ca778719c05fb26657eabcb,
            0x4b93e41fb39bfd456c484d77f0ad5543e90e2a7b75578247,
            0xeb5c3fe3cf820340dab3cbd870e0454b7fbd04d5ee683ce2,
            0xf0a2ebd13c09f5c1b93b40340a1a33727dde3efb96397f3,
            0x5410fdd9fa170d86bec50450934896c2727077e78e776e46,
            0x84d5bf3487657d3a9fb39ebd4159abc03518ea18d4326e91,
            0x172622f5d74b91d2a710d3b94d669cb79d66c6a3ba183c12]
        else
          carlitzDigits%[
            0xe574494ae543a541a5b278df1ed8714a1be774325fc37b8b,
            0xf5b25131cbc83e438ab7542dda1337b95d9edde5177cbac,
            0x4c46c2e3df60c9532ed0be6b4a89c0ade313506b274dc4a,
            0x48f44b040331fd7ffd3458e5c0b83c3c20d0b0e8d8fad150,
            0x60e52df57d47c8f827214f61fd410c161a23443737063ac6,
            0x96dac1764dd893f54f1cf90f38446e2a49b569d384f04a58,
            0x60cc789cbb35ee4a8c96c41942d4399a660d155e621aedb0,
            0x195be61f4859671f781ab33d97d603b694eb2ab1699b0f90,
            0xc714075c10e20551498683c297a665584cbd20627f6daaa,
            0xc3f2f25c929c9a604857d5bb704566aeadc8ab5d7bc19bbd,
            0x2ccb7aed64de119adbc02e311824d0d9a0af530671b92498,
            0x302649c5e4bb1f03412df5de251ddac37ca9483866c650bb,
            0x2793069a59f3a104467d6c3572f4b54437ff9f85b8f3b2e,
            0x3703a2d6c4095bb0a229e06fbf75d645c9f1544bf8242ffc,
            0xa87f1a0847a8810c3494343df28c6375427530e3d9a2c655,
            0x4b897f70f4f7e8ab472a61f41b916fe4861fa60e6a231104,
            0x188495374bac4ff1f8a0fe666e2a72ab30fd6b9959cece0d,
            0xd68c0b62530559e19c786c0c216197f9c84745cc5ee1d1fc,
            0x1cb405aaaaff7610d8ead73a594306c956a20305031926a7,
            0xcfcf596704e746bc03fe82cd7ea838d53569133308ac6b4e])
      else
        (if k < 25344 then
          carlitzDigits%[
            0x5e0fe464673fb1f993080728f30f988f04395aaf438b637f,
            0xb500df8ad85d492746b4baad05b92e8a8b254b0c8e860c18,
            0x52ac82b5a20ff9c0dcf2d71d118b245de36ddb5d7f414f26,
            0x32322288c8e27b8091e2445cb69e4778dcf70377402dcb7c,
            0xe2da2dc47bbe842994cc98b6fbf3b02784d5b47c485de34b,
            0x3c1d4fd970365e4a2a60757280b27fcd42bab62859a5d517,
            0x15980c98682e35c5c4c9faa40b8d90e1edec5ca6478762e1,
            0xe73c99dc749c588b05ef6316623d1ca060c62f29e32a6f6e,
            0x258d7bbd5e1c861eaad1f0b75de7949e471c68a566f0cd34,
            0x6f28972bdbec85964797060086694ba5b38d1a009b574c6c,
            0xb150b0ba82b0bc2621be9a4abbcd8304ff4cbd4f2e949d57,
            0xc1f42c243faeae70c80a84d07125357adf4b50e8c307af30,
            0x8d9f2f4f1aa9c7a3b1b835c4ef2c45f2054392419b39dad4,
            0xceca014ce317e4c1ef58bc190f3326fd0832c7c4412a27a2,
            0x6b020a71acd30dc1895fb7770457aed8fb3709dd3e9b115e,
            0xc74e3d5f474a2cd046d2b99459783c63dd4e300c86da2a5b,
            0xa817f5d7870187e633af0b8a79920c9503940b73547ac9fd,
            0x609f14626aa5aa9d7a29968fcb22884fea3948d7e3d78e0a,
            0xcd555e188d6b09c5e6474c4de0ed6330bc5b9832bd27ad18,
            0xe8d44d12bf0775468a3c09ff89ec04008e9a61e8f760b211]
        else
          carlitzDigits%[
            0xe39646561a2baad2929e849bc664145cb915d0dd04a7ed74,
            0x2eff61d1972f9b6612df476b4cf159502794e275305f5935,
            0x1054d447abdeae94752198639612c73f35380e945155890d,
            0x3a7d722ba946592767f68e96e0b2600cb575cfb2ac1e24d9,
            0x2494b05a2404824fc6027138799c4675c9f8637b7050b8cb,
            0x9710c6e36410d0c4aeff394f9ee5b3042f096d980e5318c6,
            0x43c6a428346cf7f0d823f811d4e55070d24942c0b330130d,
            0x8db7ace61bedc13c26f224448a7c4edaaf031d63df72e5dd,
            0xf4d00546cb9d14bfec22bcb78906b9291706e9ac644b0402,
            0x7903ca309dd47fc3955553d0449fcd4e3fa08dccbd7d1556,
            0x350122a96385edcf4de7daf9ccaa47f7aaf10eb099ffd7f9,
            0x94b30c235c021acd9fc9e604b1cd19e0c97ef6ac75850af7,
            0x5657b8ad157c57f6048d556e7f1559d05bb7f9ac65ae4479,
            0xdd990ba606315745ea8530dd57839ce1537c72a5c6c0e364,
            0xb72a482d1de97d8b55884612b73f0a6f71e9524c98a757e0,
            0x463ffef4b4efc43ec78f38ae390632e374758b67223b6343,
            0xbb8ed2dbc4c15c17a4247f2e91be3409b6bfe715b6ed9c37,
            0x9a74e343c2553d6ad7b1d3a51c2b3fcda9ad1dd85fc46b23,
            0x5c3ffce14090fbd0116845cd33b44a72f6930c13573d298e,
            0xc919e7c3d3a9183352bb988a434bd10ce44cb9ec4e20f653]))
    else
      (if k < 26112 then
        (if k < 25856 then
          carlitzDigits%[
            0x213732ed42fe87da5a4484385e3d589568f8022d71138544,
            0x7cde41cde1d320f3fcbde96f33dc22c3292ace2794bd4089,
            0xcb75910847d73cb24bdef77b6d534ac4260cd578718aac22,
            0xc3075c8e6c411a87c355a06f7adbd0e0fb117dabb5243eae,
            0x61bad80e6eaadd1c48c5244cd3b0e2c1827131fcd98df979,
            0x47c988f057e58c698faa0fef3398b5adb601be50aaefb214,
            0x975c9ff157884d69b420511719af86aa81619d8fe1dede52,
            0xb7e12bb8f31156849a19769c2605824925a52f4abe616be4,
            0x9cb9dd9f32e53e32185236b211d70fbb72622de5a5891e27,
            0x1f8bc9e3c7fc1ab327d9f28bae8bd8e3f7c75b500a7e6efa,
            0xda4439eacc2292032bbb7dd004e5d5422f6a044d0dcb7a79,
            0x8c2628571c4e8b143b6271820aa31a32afde0dd1a97da307,
            0x64ca4f593f528f72303d041ee760b7d25c71466653793c45,
            0xfe1972a9b1bbd89af95590dc679a6d623d0b6c8c9b3db90,
            0xf427327dcd4eb7ee3f3f7b19ed9d4c061eccc33c318035a6,
            0xe9ba87bedf998977781b1805106fea3cd995e977a50b0f76,
            0xe295ec62a8e5fe2ac6b652d9cff444db250b784dae02e9dd,
            0x390057c08dd3e2bbf048a219ac066fd7e3eb75d3ae179d9f,
            0xf076ec6b3181f081c69d6c042f57fb4d868da80e4396f52b,
            0xa953e358c09ac77ed4783930008204d4ece9ab64769f82bd]
        else
          carlitzDigits%[
            0xdf7a9cf67f3808160b5b780a5f721e249d50d9d8c6b28ee4,
            0x654be702a415be3ad0667eb9cf56551741092640ae379db0,
            0xa9d8145a4b6a61377614a9dbe28e1736e88ad1738f532099,
            0x5254707b81a230a607feaa582f226a37986fe41e05e6276a,
            0x63377594e99536438604931d0ff34e069952e1376ef9729,
            0xe3d4134af342b120fcf7f3d56cde556903f324fe2eeebcec,
            0x895b27091f78b7043a436bc3fe41d57bceddbbd8b5664725,
            0x744d6fc2faa08c39a49d0d3e8678dee2cb10faa598333946,
            0x50fec30cd345add59d5b5b46c53fb20030c4a218d0d3b031,
            0xaec78034284de9de9308d3b99de40edbdf06c0d4a18a20b8,
            0x76f1ec605165a86c01ae1afb0d86f3fd0e00f7fa4ab39281,
            0x90c59aac52e8519524f0c7446f6e93293d6f4f8321ef161a,
            0xee3ccb73f37a92009eff4b602799871956d7f78f1f600662,
            0xc2a7c5aa3acd3e1dd9447768d1790e23640219951c89cb04,
            0xe14ef1e5456968a2fdc56a8c1eb7d8e0b7c459c906514332,
            0x25a32ccd1d8c055f9a425d3db821c2f3d8948b85f1eec4b7,
            0xb4d54a32c08f12b7a8ad91ae31d96ec7f822c429a6ee60a9,
            0x53337039c4ea3abe473cf2eb528b1a044ecfd539e58cc726,
            0xd5025aab3c3b9a29229801a2f368dad2f31550e35994627e,
            0xf73ab78f4fa9e51d5ade345efa4b43d962e43eafdee3c879])
      else
        (if k < 26368 then
          carlitzDigits%[
            0x340977990f55e448cfe5b6f066a25feec2dae719999dd50d,
            0xd963034c5a6e2a51e739bfb56b480a647d75b0aa8fd7a280,
            0xb64a383c36465a7e07bd53ba617d79600c47f06f57a98c69,
            0x479d05880e4e07a72bda51a29ab792676280677d040056d5,
            0x52e5d2dfffc678915bcde222fb5ca17f28c5bd89e7547e0,
            0x4b979704966ee6ba2d0dd8ae531b12b9d47af3dc22c3608c,
            0xf3fbd6eccba17ddb5bc4618ec5bddd0cdfad29198cbe1c3e,
            0x83b063e661357474db1ee01507e7fe4d0fde191a13c58232,
            0xec30ced1a8aefb79905e2597f3654e5dedaf27e3b45dc9cd,
            0xed9b1640a5a88c2022f2d0d95ac73140455af605416fe497,
            0x953e5f0f43cae6d21c5663927e5a6851354250ed55aeeac0,
            0x2f1a77c38a6de85657b6ba0bc9939f9be4921269fc51191e,
            0xe07b6553eb7e2cdee97786dda632e8c65df89117ab91150b,
            0xac6c1e0c49ee29afd65a8ce960a2665aa1b99d228666c9d9,
            0xe0b51c5e440b5a4d8e2731304985260f0c11e5f37f66b777,
            0xc940dc2a7f106c445d3176499cf3ff092f7fcdb77d8ed9f2,
            0xc03921b42fb8b228c7d39230f8a771bc594a39fcf311e306,
            0x6d0a7c60594245103df42ff485dc3fa3bfa21c60b5be38de,
            0xb9f1a9601f06e4b36cb27bc989473cc70fc8ba546b6322a3,
            0x1b43167fc2d1aeee297c8b4c94099ce438670f7daccb1d2e]
        else
          carlitzDigits%[
            0x94e096aafe508904e773014550e2733da7c18ddacc43dbe3,
            0x47bdb5743e34d3989442d131eac5a2bd1a4a91e0af0f97a5,
            0x3db33f18589d47aa36023e76e4440d034783b9a09b7ff1dc,
            0x99c74578abd1c40a6c763ee40f79b89f0b6aa2b4115b91c3,
            0x7882e4f488d0e5c5316f5b52a4710e15ba8d88e439f117b6,
            0xe9766a8e63ca9290075c749c8347b043a96860b8b7f1eef1,
            0x2a6e7e7d8f2ba4ce4866fc4b51f28896c392e173a071a9e0,
            0x50fea7cdeadf2dfcff138679a24adaff35f93ed49e585d08,
            0xab6fee088d8419aa37d6cc016019eb50a543ca8aee7e77f8,
            0xf9545f59380c145c42384188795936d948b0628ef108af1f,
            0x46173f44377fe93fe58974a8370a7ec23c264a0bc3eaa213,
            0x3cedd63ee4b5466bcfb40bfe153cc30b13a8eb1340c41431,
            0x9a71c3fa2097f3d8d841f8b52b7b7b1db4ef635e6ec62e24,
            0x523f5889c8e15a30716187d6ff904d91feab2317441dd24f,
            0x639f61c5202fd43d00ed88a5e30bd141e6633f954df3e507,
            0x31896b9a00175c483ae16fe6e8a2efa4329a6e0779ddd422,
            0x927f03be54d218513d99a846cd480be787e7d6a63bb62ab6,
            0xb796b96af626564407fb54527989a18037b5936dbeaba9eb,
            0xbf900bba9e1efe546bb87319deba9e0845904e8512c0fdb4,
            0xae2c32acb4f387885bbe7609b6cbea7a13ad96e29b0c48e8])))
  else
    (if k < 27648 then
      (if k < 27136 then
        (if k < 26880 then
          carlitzDigits%[
            0xae1e5e1e990b6d326b1f8c94cf614c43b10e70e40584ae19,
            0xac71fd239f23a52e3f56c22a6ed0229dce9e7a4dfc4499e4,
            0xa0abc55d6bb8a8f3643989cfe56a83a72a58a534c39f2b06,
            0xe540be3bf18dc98797d24c4d65ae63febbd9a4b2a20e6e19,
            0x5a752adf4e00fc44aa2d4596d9c0a6d7caa763fbf016ac0d,
            0xe980bd92f9b1ac67cc38be4d7cfa2f104782fd456f41da46,
            0x40dc334c289effa0c582dff18a073ab0544988e483393f68,
            0xed29bf4158404710b53431faac9c6ce306e25b811739b1d4,
            0x86facd655f9544c16e4ab9d98a7fa35d1cb2cd1c4402e3a3,
            0x750110b818d5a5edfd41b70934669d3979c68dc5a6c314e6,
            0x12d98dd90bd6bb0fcb64b8e014b119ee22f7c685d924146a,
            0x1dd90ace77ba1da56d2945a689c9ea67eb759ca0e5a84a8a,
            0x57cfd8d1b4d9d1d60b9a4662751dd1507b061cee102f1d66,
            0x1b91bfce266b0fa30aa131dd98d6996d7b98503151e02506,
            0xcfeebdab8c70fd8ce1c5461b5fa8aa10d1f39bb09e984778,
            0x49876b4470ec867a5f8e6b3be31458cf14247290e2cd812c,
            0xb0b7d52df8d977e35b8478bc9579318c542f3f055afbdc2e,
            0xea48021a006ff68cd6e1e355125b2d5d67dce019d4c61639,
            0xde3e96f110ab3a01918486ae371a4960f8d33cbf221da12e,
            0xed9d9bc227be4839c48898c8e39cd063671a3d2049d5c487]
        else
          carlitzDigits%[
            0x450342a451bde03f1e0cbba3cf0ef2cf4c7b5a8f43258069,
            0x30b1df47d0817a4bdea4dceef7bc7e8d16a63301a6efdc44,
            0xfac123f16040fff9dfb0e0250abfb5ad12afcc5932c42f33,
            0x7e39fc9530cbabdef03ba46c3fec43c1c2a32e7b806daf2e,
            0xe09fa1470ba568317ac830e79a7ed1b6c7ce7dfa4785d9fb,
            0x250d3449569502c83c6477f09caf29b73aa9ee11d858b6c3,
            0xdebf024d426a05453799c596db4af7e2d3e31ca909a58ac3,
            0xf67118147520143d079c5a464b1534e0f9f56d687829b577,
            0x2381ab9dee4d573bca1cf0e392fc972572544d21dab0e3a4,
            0x852daa2e0cf3319795d3865846166ac1f1eed2979df57840,
            0xcaa8b5bb281010e41377e6402ef747112f531d4b2e3c5b9d,
            0xc232bd82293ed350b29b8db19324fc38164849d747096389,
            0x8dda5f89dc2543b8ae262fccb1746cfa06a2b34324f5d2de,
            0x5f6294f177eb40e3ffa3d170dac373d084c97bc2f8322e2,
            0xb44140bd3ed6bfd89d5f2b58b43a6dfbbb218ca0a45b0a26,
            0xb1ae34bff64b16719858289cf85fb0538da1104f061228e6,
            0x2ce5e2ad9f35b8b67d769c4b4c1120d4589d11707c5991a9,
            0x108eb7f52b1bad656ab38025e4dadb87243899d55354a20a,
            0x6b401a0afddf09bc76d88eb0e449e88ea4999162b52f7d99,
            0xa8b76592f10d3b4f7a31d9648952543a4941e0e261aca971])
      else
        (if k < 27392 then
          carlitzDigits%[
            0x8c742acb0f434982a6bb60d476fa914ee3ddd4e89d547f75,
            0xefb3e0b1af0bda43ceb676271c00ef87fd3bffb356dd7a8,
            0x40e6fa9bccc88aaa32d08d6f390be2b09d136255e703743,
            0x10c8c707b734bd84ef349f034604b55c2e4cb74097f29870,
            0x49c69db5304b45c99f196fb4edb26e189c214488b7242ae6,
            0xfd6ae226b2b807974d5724052647fe1e8d8b994d04510853,
            0x67d67086b4f5e78af92f33394196885a6206e642163bb1d2,
            0xb93427a48937e69bf9d2b4efad2e54de9b4ada71b1180b9c,
            0x29585079edb33011365eef03a95c6a4b980df7560317550a,
            0xb4103f51e297af771476a121d0a877b8ec982abd6a2d9f89,
            0x3a43e17d5d8ceb9f93c3c33678342e98d0e73330f12dc558,
            0x76104201c18f34f7d57dd33e56595a45b820722deceeb8fd,
            0x8b12311084c7fc3c4f51e96f6a5fe41496bfc97eba0eebb7,
            0x970784899c1fd23d024a40c3bdb4d78cd359728bf784d33e,
            0x68bb570877337f1ceeb6b44e13edc3e900363b43dae6ea75,
            0x50eddf30d7d5dda8cead0472618d3bf5ee5637bf0b445286,
            0xdbdd9ffa46bc75e51f40ed9669af3caaff7ab781fde0be13,
            0xe64e0aa93136dc579487609826258e393dd700cf03e2c37e,
            0xb4b5b1e6fae9b618592315a613620e1b5ade03c9a9a94e57,
            0x6a8f806362ef78b805853ae12786b97a9569921103e1527a]
        else
          carlitzDigits%[
            0x58c955a092e5eeaf0bad9bf0d19bcb9c364ba6bfebcd934f,
            0x15ee90335fc47449e66092c5b3ef92abb5f1fd84c7f9ee04,
            0x1fcfaa16d34c90d69d055f0020211f59e58455ce1de08f7b,
            0x8ead35a08af5a62238a5b55812270a6c752217e59ea9cf94,
            0xaccd4e66d4672eabcd9ae2f1f61a79d995e2dd1d006c511e,
            0x1a7af8d320e395eee476da61c226ecc90ea62621159e6dd,
            0x30534285dabb090b859da4acad5e68c28629f432dc9738e2,
            0xb201506ae6c9772b40d9e0b3558bc01447cd9abc3f8eeeb5,
            0x6d0bcea49c5cdad462e362a67d74d7d8d3d56c8bf2848f4c,
            0x4a79338f4cb3c709f2d67438ea0de3c4a0c3f16dd818eb59,
            0x906ab2e6e158e5d5b016c100a9666a21957139e5c71fc906,
            0x6423edcaaf43ce3ab60e01f8515764d22e01b37dd2212983,
            0xd9160652885164d167a4ac9f936617c6146b585211946d9e,
            0x65900495d2ea06d47b068512812618d8829d4961a4f636b,
            0xb29104daf69ee86e7c57858ac002f5ffac5aae9e716b870d,
            0x808405a39b82a5c020b9e6dbd0fc057afbfff44dcefc79c3,
            0x83839df1e32f6bc351bbe4221e3b2fa64d5a7d53578cb20,
            0x94cc8f9e78888eda34f112c2ebe8b713cdf1baa6cdbe0847,
            0xe2ea63287375ddc1fc3b5f9244c6b52a3986bd00c06a6e50,
            0x89a5a6710641e9fda72c7719ddd3fdaf59cb44eb2984385a]))
    else
      (if k < 28160 then
        (if k < 27904 then
          carlitzDigits%[
            0xba78e3cacad119a745f0c040c7fc9b343fa31d7ced9899d1,
            0xc124a312260ef5b0bcb303b0e025cd76a54622f2a31e27d8,
            0xfd424dc85ae7c456bff02c42f0044f5ae582a702f97ae2d4,
            0xacf417483b274955e99fce90b9f3c1d128cadcc098341c3,
            0x5f60db7348d133db395123f5945d6f1a3df08b84af1b0d94,
            0xb35e44c6aa8a93126fdd6d97025b005365b1103cd7172bcd,
            0xa9a5e05b905594a6171e5aea9ad33b5045988e70e4697978,
            0x80bae6bf2928ac52ecdd93a3d582ac37c5592a56ff9c3d05,
            0xee406a31f1d9a9c7e45fcf576336f416b8ebe7aac43e26b9,
            0x6155519aac0e33558216c9a9790f17e98c1960cd7bceb8d9,
            0x7f9fe144dd7fb27a208ee0274d0a4880cc234354828f82b7,
            0x78cbd1daf3916e97e9c4c43d76fc2a0cd1aee514c6a5245f,
            0x72fc834a20ddb9ffd21eee891f9f20ad5f2d719fc7c688ae,
            0x3822aeee08e28a365138c662f7de4adad2431423649df63e,
            0x8d1c964263217e2c8cf8b8abbb1190ac461036c647a6e217,
            0x2c450aa97fd5d7ca94e4d9ff80a26bfa62a18ea978c9378a,
            0x510e068562c61701d9e98715fb4e3064477a6aa405ef4ad5,
            0xa788f906776adf4009da578276d9f6305826a3eff8afc864,
            0x2783e7a5be37eee5eb2892e497fa92216b6877915fb02176,
            0x102c4e2ec272dd8d01aa4e08e75eaade32a41d0c9b987298]
        else
          carlitzDigits%[
            0x34593b192f249dccb7e53d7808ac61e6b295e6dfb8daf7dd,
            0x5de1013b57e61dedc0d9d7f4c4cc31e7bf63c0b7cd8c6a9b,
            0xf39f9239726d9d60309712a5751cd70f39435ea3a2a8dfe,
            0x838eb3a6c67d2e53caa8508c946699104cac7431e900e9d7,
            0x13ac92ac8f64b99e53a0ee23d6fb8bc2d3971258900d5768,
            0x78471584c90c977bfe0d8aa0530aaeeffc6d92898306411d,
            0xf3fad357f53542bfd234840ddab9648f952c53145cc8fc45,
            0xdb9443d760263f9cd900d171349b326d121c3ade2c43edbe,
            0x9a3636cea08b1ad630da245cf7024418dd9337ff299dcf5e,
            0x27ddc4c596aaa62396d788b68a3691dec7ae3aff43e7ef0f,
            0xf5be525e4f6b589242db8399c3736c67b95210ec04cc2e97,
            0x2b1e7fb38a31d74659dfb96b7251f25e8c97d5786c4fb997,
            0x707b3749ecd7a8a362b9949da412f53f93d8acd536d35e0d,
            0x39787a0e498219f1f7c68adee2f567e2a13bac62b86ef7b9,
            0x8cb4a81c420a4962de2c0126b9bcb4a28c41e61ee04ea585,
            0xdbb0918b86f17765b576dc4e35ddd71603c22d325ec89a42,
            0xc29a3fcc32e2c9909d23ba50ebe4f3fbca46b2c4bb3f537e,
            0xd272ce819514780245428088f8c4d23c0433e00b7b19bdc,
            0xe0de094ecf4554f0bd01f80b8f89abef0c58a9fc1e3a68e2,
            0x51820133c6dfe5c2515177e404593df13ce18b882feb0d5c])
      else
        (if k < 28416 then
          carlitzDigits%[
            0xa852fd065a98117442150c0ed46aba33c5d1e94776ed0982,
            0xe576ea9eb897eab2cbdeee39cc94595c2d03114e3e04352c,
            0x498757c18c2de73ae608a959ed464d6e578abf90f41b9292,
            0x117a7c4f011ed088a5886c4dac2b6d339f93e19e532e7d0a,
            0xbb52d1956b947059545d1919702b64e86d75a987e229946b,
            0xa7d420eb93431020e3f1c2d0f4d2c976870794e14e223970,
            0xc0cab590ae4cd6406d3c3438a634b70f0d85ed9796c4340,
            0x9404cdd5fcf20f73207f0282a190fd3a61d1d925edbd1047,
            0xbcecb736fb881d0c2d7c19e2c453ad362fb2a668fc123b70,
            0x50c4c8b1854a30ed531f5fda3d481e56dc9fc3bfb56e270e,
            0x56d116605277e0eab9ab33671b992de4be09c732ab9d71c2,
            0x52d39f54549848e9b280ceb610ed2329d6fb618887fa7e02,
            0x1e102ab732d351e19c2a72cc1b9da4c95dc7b309d9e165e8,
            0x36a5f5d3e2f98f7fd91b344c5517099f5e862a79ce99b3f5,
            0xc4897e22ef9baad45a46a8b87eab920b5ec1ff60a3f63b6,
            0x2bbfe3cd128dd85e81c036ad123468c7f89b83f7d094a46c,
            0x70124447fb4f0697d6fdf28eff59cbc2cea8ac37a8d5f8e8,
            0x338df1ff465ff266419fcddf59277b04e6ce3f797289f9b5,
            0x7314daba347f430d222f23c9fa60df3acfbd5eab87b4104f,
            0x2a7cb60b2c3b8f0124a69c0b13f1c20682507356d1c7fd0d]
        else
          carlitzDigits%[
            0x1babf7cd368c04df22c398b7982e58d110fdfb5cb0404492,
            0x34ca4a01f5ef252f10bdd7dcf55bb647d3ae742f1ae060b9,
            0x8367904e072db2b247cffe6346a7451439fe163ce0090ba8,
            0x8b1a10c4ec7a93756265437f7c20d866ccf94813f974d7fd,
            0x113c690d73b7730fbc81cc5fe21ee31701ddf91bdbb0dc25,
            0x6259a79045a49d2a65aaa77bf98e538e6667bea56a4db07a,
            0x91c198d9402056a1c7c06ff59d6eb12f96f24f82dbd1be33,
            0x17d30b56315e54c298f978c00a59caa923d73c0d6f63716c,
            0xcabb2fa38ac8bec6f8abf6215da107e3740237c19ef9bd17,
            0xa78830e4986508b7d1c282b46f42b89095335f7e00716a56,
            0xdf4c0ff3b123ff6096ba88d592ece152fb94541c0d82be39,
            0xac83eb51cc2ecdc1cab2622206248f9cadc69fe5159ebe6,
            0xc4dc6c98fcd48c05ad0b1c389128a443cb7051077f73aa48,
            0xaace6712cf513dfebce79bde46c5ae2025a2eae0b4aafa71,
            0xf646ae7e1c401cdc2f032f4bfd2eeff7dc13c1f12d863efe,
            0xb9e2c0de6199ca37ba508c0fda6d9e20693d2982077d4f7a,
            0x664a6c9ab65baf2a8277b3b92034de98b60613608a06d120,
            0x19ec37bd8d1760786d72adb3b5566077096ba633ed1bc89e,
            0x776607d7def905415b96d19aeb364738a07acb61eaf874a,
            0x7e33211a859089431c7b6d17d00aa57a2a5f28646c878473]))))

private def backward4v7 (k : ℕ) : ℕ :=
  (if k < 30720 then
    (if k < 29696 then
      (if k < 29184 then
        (if k < 28928 then
          carlitzDigits%[
            0x8e08beebb8d1aa84aa38c1460ff58f15e3a5cd5e5ea95e35,
            0x4155b82c3690e800ece3c2d1fd85b279e04cbdf5e701c3b2,
            0x5d76af1e5b2343f2ad902c22e3dc1dc21a62ff61d07193d0,
            0xdade796257c5b452cdd0be01083db7151a32f4ec0ea3e7a2,
            0xe2c32c7918deb0d01548f32ff4973ec63d228a003ed91d30,
            0x845e169e18cab1b32798eb9e8147944de5322038578b6a26,
            0xae87f05b801becbe25f6418b86d1ee11a89ccc65084221c5,
            0x409a14502e7eaf52e2f38ecb900aee9763597737eb5ae00d,
            0x8f6d26206592d9ac17908f376545f378b8e3af4293df38d8,
            0xa014cb9fab06f163d21501bc5965b7c48ce4e478e17aab55,
            0x7b97d534b44c373d8408c4aa7914a896fc29ba46235dc258,
            0xfdcdd327f0994e1b2b0403af847e65886ea4a50aa8b4d447,
            0x436c034b219e7e29d57ff0551073e6dd84ddd39fb7c427a6,
            0xc82a30cd60be3b0c306de5f0f0f943bae4f33b23032d3b7e,
            0xdf9cbec1cd2ac637788ed8b0534ff0a6061735e64cf4e0a7,
            0x1671d4a9ae55454beb678a7312b31fe81abe869ab88db584,
            0xd8fc042e41720245cb6931e4bb0e7164ace6d2a0cdd5ca85,
            0xcec1f89775d250ea01c848ea4dbd535096a4ec2bfcaf5070,
            0x39e45d5f60cb7344ae272019b0596e455a445e109c0e8f6,
            0x65ef582ae0e23b9981fc6e7f8faaeb4d705ad16499e45d48]
        else
          carlitzDigits%[
            0x3629fbc9bcf4a44da8641c723ca9d7c13aa81ea998a8947e,
            0x5b6c0ac948ee39812e89b3563a0cae63c8753ebaddb42acf,
            0x4620b985161a14730db863425a51bf00cc740a2dc3a81d63,
            0xaf944d9126191f7e2a84117951f698c26498440952e0b1c6,
            0x16e32ad446fb585b1ec460d3eebab9b12525ac1901246a8,
            0x485bfdb4284ede3c6c0dd1372f17b8c68c2d1b05831c02d9,
            0xb6fede45df055caf98c4a98e84fc4b0854a29913c4b9cc18,
            0xea2da3e7824fbae1d624cc852fef741da49dafda8242db3a,
            0x703334c4e8f6331c909c2709f536442ac08309bf16fdb21d,
            0x2558e8c10a31143738d728f8db8011cac65e794f494df5df,
            0xffae329fab6a8573d318a095066af444c1234069c5dee8fe,
            0xab28f58d9d85e596024fe00b7833a0d6f59f9c76107d4d69,
            0xc0585539ad152e6f7f6d8d35d262ba1fbef921347d190803,
            0xdd47e22a75c8f954872f8a366685f5b8bba9fc1a989f9bd9,
            0xa875721cc0048b48be33a90cb9c2353bcece60146fceaab3,
            0xab58c7939d110265a475b44a80ee9b0f3f468da79dfd1921,
            0x43b3a48e2f209c78e56325f067a793f46f423dcce73b4f58,
            0xfd2b7fc71bf7c0f8ae2235d88f640ca2b2a3b7c06abf72d8,
            0x5c97d5d17bcf4a0bf22feb98951264905f4dd9c3cb2b4a3,
            0x4200a07428dae0da0561d38bf4061e6b7dfe0b5438ed15f8])
      else
        (if k < 29440 then
          carlitzDigits%[
            0xaf72eb5ecc98e6564c97510176576a34c5f7f9be74750e75,
            0x61137842b277ea42d9de9959e396f793e40f2a4ea201ad35,
            0xa9f2c712c9bde55271b4a431f32e7d4742aaef1390d32b92,
            0xf86d9858c5009055e4e26c8e2cec7fc5974b9596108f46ea,
            0x9e91d696ee9d775944795d5fa0cf678a2b7dad747e319391,
            0xb604703247226c81e03c75dc0df729764b0f14238e7c3802,
            0xe3b27710662b1fc415bde82df82293185d39ad2857b9ffe,
            0xa40efd0df80d8cd2b4051d24c1e8fe538731ee8712334148,
            0xa8f06f2193dd0dd30c70df3fc7b2aa4e38dabff0e182bc91,
            0x3a4660be8246a1f4431b4f53ed81ae8a59ebc4a7aac23b12,
            0x4551cc70a2f566afdc29ff7b4385c3f74e1ebf65aaa9f284,
            0xddec9c076f1055c94ad0d2c5172da62e3167c58dc7d56e25,
            0x16384b697261118f91cc5a981561a1b90c14ab0fbf613afa,
            0x1eb4e7bda2f9772b598bf71357650abe757626c1d4d9da05,
            0xe4e5de498f674b7e3a61ad7ce8118ec76c71cf30e4c71de,
            0x2dbfc2dd1c6dd8db9ac4a3bece215af938b1527dd1c8a4c4,
            0x3beb4a67d68339db1c4d97efd799e841a0a34239f8de5898,
            0x4202311a45e6b56c407cd9f373972ce4e6bd4339ca89e935,
            0xbb0d96eeb4476b952365e2ba3543d857edd1494757b4aeef,
            0x77ff2b8e5fad9d0816fb6c74dbade2c440ceba68d35dee4d]
        else
          carlitzDigits%[
            0x26333ecd591c5dd960472a317037c89cb0a35bf27149e5ac,
            0xf87c474fceab3c63f15ddfcea25b3bc1742e1c2586d3c0b1,
            0xa3c371f00631f4af4d8cfca76033c464dc5ce0ff0f8bf8b0,
            0xaf08e4ebe428cac142ecc2e07e1cd2a5fa29443b9cb40cad,
            0x87bd8f884f39a110c2e6dc595aa2633cc0f8fe94d946fbc5,
            0x77718b20a0050369812b2ce0fb8c4193360a47f30b96707d,
            0x15c999b4788044d9cb00dfc513a9abad1877819b35a7ce2c,
            0xf7236bdad2241ada943d69b81c713919d7c57849dbe32be5,
            0x76a7e9a49adb3e02599f9527124106817b520d5987792036,
            0xca8c70e6e974c2a9df9882aa268a180dd4051afa09b7729a,
            0x908436f3b60280a1f0b0cad2ebef255a5f3b64c95f28fe09,
            0xbaf21291f7ec12c161225e32c61933334dd67c0d17fe7db,
            0x742cac233fd70d68208d0d5ec718cb9332914085d73a864c,
            0xcf18b03c7634d5b8f101bc142ba3542253abbb08ae34f70,
            0xd4e43272d941b1d6173b638b6d16ffc6de5a4316afd027aa,
            0x8f12dd9e60799b545611da0b74717e1b0dce49c4a5ad8bc5,
            0x622f6372bf09842a9d775d58b334e49491017a61ca1495e8,
            0xd98554838ffb61a26f46bddbd99630365a8b09528457d096,
            0x477504769d6b30e636e8ac18a82fee7f85998a1e6a5fb50a,
            0xccf0145d5496f462184d050be0a64583a8c02bfb6a2f99cd]))
    else
      (if k < 30208 then
        (if k < 29952 then
          carlitzDigits%[
            0x93f64bdf9dcaeb701e12f4917f6944626181405a94b62b3a,
            0x2d197b5998bb8b1e24cfd36a5d52ef95d89c8c43346c2d99,
            0xf019140cefbcae507f2182af9ecace7f3ef9daf4f8df9b01,
            0x2156ba31854ba942858d0c1fe520f828aa1795c2b1461418,
            0x59365799010f3454e60de96af9e20728cfcae460ef84a0c5,
            0xe3a0a39a00b17005dbbfc34f95d60f28873badc64fa51edd,
            0xc7ec262e2b6cdfd88e8b5cf0e9c7bf3f3a467ddb87304fc5,
            0x9dd27fca58b841a3a7363208f0242e6a24c221a2e3765ad9,
            0xa0f8e543a7e2c4073f1179a30ccb3f6b19fcdb24360a6d83,
            0xbf61907235d28fcf356a8bc2748c9c5dbbf288cba0c902be,
            0x287defb930c72eccf6e2547a9eaea99f2af0e64ff84e96a5,
            0x150b0eae773e3a59d7f94d44f88e126257fd76bce7f31ac0,
            0x7fd3385c16dfdaa70798487a6e110240c1d5eced822cb560,
            0x799169b226269f6c6b5f104b9ba39ea3793843891d3013e6,
            0xcb2b71a95862d596bfc8a67886610b69535e9cc594266bbc,
            0x66fba84485cdbebc330a0b33010212a2cc7142e7a33ae257,
            0x3e44d763d2494043be5483ee367ffe08f4bc7517b2cbac0e,
            0xb2a0032742f9f128d300efe13d778cdde35f995e6447c237,
            0x20206ebe18dfba7150420742bf4a493cc4570bc3f92d782d,
            0x991c36c434b59235a8b1c893a28d51e365e4b8bb4145d7f7]
        else
          carlitzDigits%[
            0x7bcb93a4f9dcc0792a09c1a8c3172aa8d43762058345e0ba,
            0xb273def4fa257c67fc64f7ccaeba0c8f83b21d1c1cd8041f,
            0xfa13a29dc0cdfa9bd3e6ffc908abd1adb79d3e5e94c61c20,
            0xae2d5ce440d98b297028e4727c564c26d23b3d575c8d553d,
            0x141a8e474633b02088bf90905b3a119f644fb4894e2fc8f3,
            0x316ddbd92da5e28b02e6666e70bf11f61ace069d1868762a,
            0x9c990af17f8614f95e297335cfcf42e0a66f90b653a3aafd,
            0xd73d799cb73bd52f04f66c7652ed96007f142128442ed766,
            0xcb8beb89c60effe20b76538c515197686efc7f4100303037,
            0x69e82128e0eeb7960b82ee16de7f8b0932f05c48999446c0,
            0xdec08feac5b114657470834034ee371a27186d93ef1d5a7d,
            0xc0fe20aa20baa770bf5225b0d40519f0484fb7e1770d2f7c,
            0xbd4ddf06ddf9c0f3af4a262abcac4f722843b22147b5b1d9,
            0xadc17d677b6c44ee2ffa7e208c31ab1d1b0cbc847deaf563,
            0xa5e3237938daaae60d6feb4de400fe8a3fd88d3e2b1b1760,
            0xf21e47dfa28af331ce1ec49af552d87ab5817037f6faadec,
            0xaad9666b95cdd3f60767a68a6b90ebdc859e8c60ec49f587,
            0x501d96dcef5cae006ae380c9f712f2a747396dd4351fce04,
            0x32797a272d06593cb4710c95e201f570bef3b5dae02f2c79,
            0xcd54df5f530e256a8a1ed537d97a3777c90c67627c9aa633])
      else
        (if k < 30464 then
          carlitzDigits%[
            0xa5947df2bbe36f8066ffa7d7e0ceb557c3046442cf59bbe6,
            0xbed299f1df0a6f42b9a0ea22d63d8baacd83ae5ad629bcb,
            0x44f0ed0bfd970bf5a43f0922cfe0cb12cbd13de64e30a546,
            0x6ed61f34ffdafddc2f5b99a947e6230e271096e08adad890,
            0x2845f079cd4b0ff0f716eb8e2d34ce585e55c5db36aa23fc,
            0xf422df1eb4f94f767d13dc0e295c26159170d978e63389a1,
            0x61de68cea95ffae2bf87bc380a97f51db607df6a121205b1,
            0xe9bf87e64847e12a7c62aa399a867bfe77eb439075d33e96,
            0xbd71785cb5f9309f5583692cad8be8fd8489ceb65956932b,
            0xeb33425be5922f664049d5d7c0d506936812ac8ff9798579,
            0x3d1b6a5d1adc07dc3ac7e52aca3884d578e0338d31cde5c2,
            0xb96240b7ee2f22bbcf2ddc5f0adf4fc076be5a28dc9bf0e2,
            0x622eb00cc5b6f34944f2f983585b59a4b35c303ccf0fbe30,
            0x2f146cae6c695a7203caa2663ed8d73fdb757247a1b424ae,
            0xdabcdd8d222cab11f889e44d7a0cc295a1d734ecd9d1eb8d,
            0x54553a8016e4092aea282c6e0580cf992e0baf6d6b62d24e,
            0x17c59e1d6a5853256ee04d478c28afaf6a78578fb998c672,
            0x167f6a95d05655379be97bf01ca91d390fc4d40d7fe73876,
            0xa6af7d860af95ef6b96536041d010dac7ea23c4500892e45,
            0x69c80fe59764ecaf75fceaf2b6b7780a77661d800c105c7e]
        else
          carlitzDigits%[
            0x4831ed4054f4c2a985aec2f2d19bc7fa064db7056b18929b,
            0x9fc69e186fd468d55c9026c6e02e86ac62e5959bdd9bc644,
            0x7e910b3fb10013ef9fdd6fe43221b299b324de0d8e643a77,
            0x2bf238a7aebde21d936b4169484009364ea3a99caf9bd57,
            0x46c911e7a16ff6b3fdd902eedfa3793694a1145206ed7d0e,
            0x2357d40d63de939d2b44f9ae1828e89e78b79bc591c3a5b9,
            0xbee04055cd7b0c631d9df5aee11b99455127763f00ff989c,
            0x8bf290b9c481f47b45ebfe67451f60e40bee3139cd08e926,
            0xdf1d44e13c7313f483b0e29f3c42dd14d6096877e8d48c4c,
            0x403e2d09693ad91b76d9c43612f622bdc30fb8ced773f961,
            0xd002ec475af9ec34bed5e30c0167960b71526912e7e9cd27,
            0x6263f37ab825c62acd27973961d7eed7a205fe5f4a325d00,
            0x39317561cb63670f7d42a9698e4e7b9f198abdf07950ad96,
            0xa376f868a15e401e072cece42b01f7099a25cbc6702e202b,
            0xb832825d4699c163b87ea563f044465828392cc26fbd8b9f,
            0x95f420529762db416335ccd16cc6717e3badd4535e587945,
            0x8a25a18f12f8e6a41a0304633a00bcf67bdf14d0c1516373,
            0x54143db73d660c8330290474b580d97343b1e8a6df73c74f,
            0x2de9673c07d6ede4bf3c9ecc424d27ba2b8adb40b14a98b1,
            0x6685c47d674522e52327c3bcad0cbeda9ccfc2822eaa2914])))
  else
    (if k < 31744 then
      (if k < 31232 then
        (if k < 30976 then
          carlitzDigits%[
            0x6df199d409e65994045ebad4e21088400fec2d9b08425ce,
            0xffb443f0ccef39636eadd16dc19aeec20d3aa23c4e9b08d1,
            0xc2d4909b053df98e4aaec1eb62bf04345d5ce4b9a78afca0,
            0xc51710e97c56c34ce35c60d83ee7d1ecf30d6e9f6074788c,
            0xabbda588c5a9a51160c1b42edb462255c209f672d94fc13d,
            0x7355a6f0ad953a6a962f456d2587499316541f10aad093e1,
            0xd4f199aa46687d298a60adc410e85d2ba0f2878a65f91e6c,
            0xbf3fea98932997ad9fd9765417711309f627458d0e67056d,
            0xc8b44bcf1284deb8b90237ffd6eb06024aa20c696079ba47,
            0x494999e76ee2f8a1638062b317c27991768e5da507357366,
            0xa1e41c0a4b83dde00535d7d822c2496c3bab44758e0e3aac,
            0xe6da2b31b2af07c2e1b0c6233e3523b19d90cc6215c9372,
            0x84a79ccf3b0c0f17375b0c749a2083b253b16906583ed64f,
            0xaaddbb0543eadde15c701bbc4682234639a2ada895639ab0,
            0xfdc4e6393342b4e79f38e7574d360cf31b20c57cae4c3212,
            0xa2c2a3ce04d89d3486941805ab69be1981679909c5570cf9,
            0xe6ede34ebcef9ef2cdcf35d80bb69916be0a8457e229a999,
            0xc963b44c4af9e24efeecba37d086304793ca6ff32198a69b,
            0x7250d8598d7010c647eee94da8486b558a8fdb0e37d7d6eb,
            0xb7336614df98b6630854916080b3a5d6a8722c93e807887f]
        else
          carlitzDigits%[
            0xc6b2e687f7f9acf408573e011859f61f35725920143fcb33,
            0x66ba7d9eb195ef72e6d7fe1812b6449b860ece77fa2e6561,
            0x79d8341a4eace34a7f74b199a8ee3f6f88ea0153a81b5b9e,
            0x6a634c751929d06486e5a8f5aacbf5659ab7d1362e16a92b,
            0x4153c59c1094cb644442f143c06fc571ecfaabd372ad9d75,
            0xf9545c3a05a20ee32e3ae6d2f5e02952ab4d249d0f3e782d,
            0x8f035691558c2945eb3d5c244636bb192da6dec4179e75d,
            0xd4199ec3797c8803a1cb0704cb68956a5ad10f45aef2cf4e,
            0x87e1bb3befa66d497c791b9445c232523124aba8d1bb9e91,
            0x746ce7c93477dfa8b38ff07fd585cadda00c2e23cd42834,
            0x65018a206b16f4681f2bf462958385d16e6faeeeaa2a31c8,
            0xd1c79228603c5f95a0c08037b92f89ac01e8ff9d7df60639,
            0x16336a08f1af9a0c96cc7c2836790b5932442d88566321ff,
            0xfcbf9997ba9d8e73f9e954b9d2930df64c6e02198a193b26,
            0x318d74e15ced84ace5e36abf27c7f9cd14a59a6c0b24628a,
            0x385b910d8ffc9e5d04474a2cf438cc9328f34ba990c12590,
            0x76d84171d7cb034bb85deb7d3c1bffc79027e428f48f3881,
            0x2e031864414b8104590d37365d3b964c8ff307cce8d5dbd,
            0x791b42c82c37daed4230e21bff9fd3ebedc964af7254d25c,
            0xa57fae8cdd31d91902b0445cc25322f001d1357ddd73d9c1])
      else
        (if k < 31488 then
          carlitzDigits%[
            0x921f7094856870b2560c47aeab4b5ae7a81476fd9db95e2,
            0x1ca503d8784225154339f2f5a48c7360a77c24bbbdbc6aca,
            0x560a78a636d85dc30bcb731e5e55d4e0668402e8b72d77e6,
            0xbf98d9ba76286f254a135128dc959a716dc06be909b0e4e6,
            0x7fa86eaf4d6e9391b7b95e1b8705ead0703594ad94c7454c,
            0x76ff880495fca6bf470ef6aa0b05fac29c6a62242324c244,
            0xb7f4dbeefbfd455bc8c44b1c69b81809d7aa0f097085f47c,
            0x92d183a342053530dd01ff352fb7b8cda11ed85c494067b9,
            0xca2c0e80c89f026ff0c0e607b1a44c0afc731587bb2ddf7e,
            0x6b98aa44dca25637688d909fd2d6709d074ebd93433ec0df,
            0xceae1e4f330b67106b1d08962b59fc7dd1bd400d44b3af69,
            0x2b83e44f8979aece1056bdeb4d93d695c498be70b8643d79,
            0x708ee602686f2a2a65d9823f9d8abb673bb9df54c250a900,
            0xe855161de957b960e41fce8ee2376680a3dd86bab8a6dcd9,
            0x39f73fd1c5056b54623a71420987d6c34a8ae6d4e0e8ae9d,
            0xf4608aea1ab0e8655ef77c4132e8ff242ba62d24bfe7dedb,
            0xc72d34aa2e52c5b8a282c6d0b1e50b31e346cef21b34e3cb,
            0xed9cad7c9f59c161b4322d58a904665324232e625fb912d2,
            0xb9d39d4fb73384d44dc93d108f66a76d14e8f8cc58d2c6a3,
            0x1fc1727622dbc2e0316f2bba94fadd3bfd6a8a1a36ff0dbe]
        else
          carlitzDigits%[
            0xbfd0850a013002660f75fc4fedf8232a3f0fdd071ec65af5,
            0x477a27be3ad8c5888a1383f1f527c271ea498ef1e7276763,
            0xcd717e79de14c0d13f002972afd47cdbcfc2e463557106dd,
            0x54efd976d7743491feacf8038d9e270516a8bf6410931502,
            0x6be275faa5d17bdbe15ff3a654d60c6ff9ad8926ae630318,
            0xe1e62717d22ae752381cb090416e205515def04e66636dbc,
            0xa877e6db9977b5fe5b8f134a3d7167dee692636238623587,
            0x807f6413ada22c70f8158b97d4babacec219caf6a9927106,
            0x7162ca31ed3549b684664ad5e1d57428bbb1d7e2996692b8,
            0xf0f6521bbd0149477a0f318ef90734e48da6e193fb6abe7b,
            0x5c3f04b4848fc4b84c88fb2c4f1c0e80b42293ba22fce1ad,
            0x726adc37d1b9500ff3b4501db07e9889f4a1e30a28ff2c05,
            0x7aba43f961c67155d025c505268fe42d4b1e8b5ec544163f,
            0xdc2688a9f8a503c4d0e42563baf74604c45f2eeb22ed3c4c,
            0xe7dff54213afd22102ee90e18ab151cce74f7e2e45fce0d3,
            0x2cb1e369faf7564948e3636faab113e2c2a10e83f9ae77d3,
            0x1f160ac2738628b59cb9f386558908e2a2e092a91d814aaf,
            0xfffd79ab558d5e3509155eca4589a83051a6356f242e0a71,
            0xd18b0fd7866fc77bcb9b31c1da2b9ce34fb460c556202ae7,
            0x11aaf8a92ee6c59853e50e2d7f00cb4132f4949b946c4488]))
    else
      (if k < 32256 then
        (if k < 32000 then
          carlitzDigits%[
            0x784d05c050e6c0ed622855ee0d91afa16e0e3f71ea55f277,
            0x55569e027dc46a2db050cad753aa8fae47e76989b3e85e0b,
            0x5655ebce54009d0990296b500dc52eb99d36450ccb63d477,
            0x42a4a9eb5ad727ca989a5680d434063c6f9e22e109b9f677,
            0xa64cf662117c42b0519c9a9b76d3f84e7652d5a9065e6aee,
            0x3d231e4d0dfe0fde0445b93eae3fd2c780e65bcbb118041e,
            0x31ad4cb5d86b21efadfd510f6b1c3c4701a1123b64ce1099,
            0x6b96302ac4eefcfa48e3d26b5c7714043e9cadfad20bbaa2,
            0xb709c6cc241c226aa339c3f93cccd224e76d6117bc5483bf,
            0xa6b8410eae3bdf0248a88440c265c2eb4002bc31de67ec39,
            0xcf0ad75e96799197f81750061b6202103d24693e156c4994,
            0x614e6088b913d69ab53fa4b9f6d43594980d4d46561b21d7,
            0x29c346e34cb2e30b6f08a98bbfb640961dcb3bb0749c8c98,
            0xa35d584fed92f07045376a752d1e78619743e8b60c9ff42b,
            0x27b3e4d27c98774ffc49a5bb3035c706a926ab42ed998c7d,
            0xd32c4f0b6ee227a35a32bfdf98d1c154efb974c36f157ab8,
            0x8a1a7fb1f14c08c109ada827ca0f4b0ffd443defd402f50,
            0x44a96fa23b1e8d46bec10314dab0c6fae8704524403cd340,
            0x96de3b1aeb16cd030d72183dc406295421449308f62b7dd1,
            0xf387e1bf4641dbc1a71157ae4da0bcae9fd7c355a1fc3c14]
        else
          carlitzDigits%[
            0xd58c68c2f322eda1e4b40cd20eccf57d17f6c47effce7c85,
            0x8c74b7a91bbee64c1552af8333e008b222d1a0cb995b3f64,
            0x6478ecf33bbe8b443025079488e0b8abe1118246e6b83949,
            0x1ae3db2d270d2d77ccee9bcbc13338883a3aa108ecdb67b1,
            0x1907bc309e438cceaf09e71c0dca6f115e284105a0b2267a,
            0xe612a8bec6192b758012380b135a623e3d562910b44a0a3e,
            0x63057ceaad3bce0a8c4700f927772559cc02cf74aa16c1cc,
            0xa96c757f493ce47c74e8a7f1bbf6297e52ca01f1bbd05094,
            0x22485863398610c4a6a0e8f82ec76d3d9867ad0e473ea02a,
            0xf0325e5c7094fd78dc5a012df0df97992a55a91a69e1853f,
            0x21b71a9ddbafa15b36436e34c63ac88e58c60af2919964cc,
            0xf59c4165c4c717cb472ddffdd6d8a2c2903c1422bc94488f,
            0xc26710be846733ea405ed6274e030284fe1fb0be5f8834af,
            0xbf06a0b0e458dbe163f721bdf55cdf50ff4d74a7fbc4333f,
            0xc3fe898a28b73b009cdd4c72fb732309013aba24d226d971,
            0x423922f073b7ae2d00a8a96ded9e4b85b61ee6046ab6302c,
            0x1de4989f567870c96f50b8f7932de92bdc6beb9105c45e7a,
            0x5e6d0bef121f5f3b9def6c3004a9cbd91d7790ccbe679efb,
            0xd0a0919432e11718d81d74dcdd96045350ea372123394a16,
            0x8e4b7ce7e0fdcaa9bf9e4afa96b319cd36eb1eaa0d93412e])
      else
        (if k < 32512 then
          carlitzDigits%[
            0x612fdcf4683dfe3ac80b93be41090cf5243cba9522b801fe,
            0x36b6d69fc079479fba34369e6239190e56bcc31060c5fc6b,
            0xcae4e20ca336ff4ed86bf9591daf3e1d668fe35bacc25528,
            0xd22ae8da40985bd9b032a433bdb94b5dc83b1e831d2d8e4d,
            0x83d993c6c124d031e69718dc1b79f08d86627601459afcaf,
            0x241da50996f79b8fc3e56065fab699c22ae45e87391e14a0,
            0x5a9405386b5a0eb5f9a97c860b4988e29de8baa6d7ab72ca,
            0xefd7f8ec960d9e6b04fa754e44e10330cce579e94c2aa86f,
            0x4d82a795662d47ac0bba323a54f59aa864d4582d6af0cd74,
            0x82eacdae0d72fd99c1a1ee6307034ab1917a12b098f058ac,
            0x900098a274505006e33ca44ab3ff8f2817054da01fdc9b4e,
            0x4603bbb637c28660d3da9c90478501b81944deca93388bc4,
            0xd4c2ee99b0a40252d943aeaf62c451210c2e881767717d5,
            0xc235519312d46a8e2fbf248a5324691f8afeec4f6b9203,
            0x4f032cf5c1d964e6c972bf79041b9fc6fd050bc2bb8b0ca8,
            0xba06706fbc0b2f12c595e997d1512060b1461026454d6acf,
            0xaaaf7fd991a7c86e745e164ac47124d74c95e7752c6545d2,
            0x901975f02c552d57febd90bfa86ad17694d97f542e9d4907,
            0x534bd6379909c961e45bcefd67236082a36bffd2d9865b58,
            0x5075a6dcb709a67cba3fc97f19191684cbb1e70c6520aa41]
        else
          carlitzDigits%[
            0x8eb667ee896a54f0f0d98c98ba47407c710640c48677ea07,
            0x2b8cf6259bc3af0e7ebfbf2a1b30c794d696757bf4686117,
            0x6925012dd8ae5a74ed86a9d2c2efd7bb380df5061c1d0e,
            0x787f6e26011259ec76970b4866b7689ebc77e3328e876559,
            0x2e57d0dcd805a46a7615f5c7396f75d08a6be31b71aebdaf,
            0xbce881b38b712c461671204f1dd28b3e33ac8d9ccf8a5a91,
            0xc088bed42fbcdfd0a0aaa9b077275436004894f12f2ddfff,
            0xbd4f5e0a5cabc739b4ba385c97fc78d2788270a1ccf2f1de,
            0x94e6d16b2f38a422df54bd4c8ecea13f1aaef80c0eabec82,
            0x76c07171d4d66ffac55de74594b7ddd37d930e6231d50306,
            0x6a11af99ec65708bbe2286a50aea3b46abb3ec37906f6b6,
            0x52e90bf4572e1a7952e94b65f68e9065287660bcbd9c22c5,
            0x4e9b7944b67a56b80b2669ea6f6d0840324609ad35ad4f75,
            0x13985ba2161816170b3cf1dbdd8b9c037ef45621dbd00ff6,
            0xfc281129986e359f03daee29eec3eb9af3c25c819504527c,
            0x7a7baa24466e8a7ff00fb9373f05a89e54218b25c2ca0101,
            0xb132d6fdd74d534bc8549d3df9ba118a8f2645070ef6dc39,
            0xbbeea3ba60a4f376db59d0e11dcb1c3d64cffd5b20425fbf,
            0x882a62de30bd1312700904d97d3f42eeed1b3dd7816d5caf,
            0x7dde2a420ab80e3d52ccd893e3f031a84650b9f14a52d80b]))))

private def backward4 (k : ℕ) : ℕ :=
  (((if k < 16384 then
        (if k < 8192 then (if k < 4096 then backward4v0 k else backward4v1 k)
        else (if k < 12288 then backward4v2 k else backward4v3 k))
      else
        (if k < 24576 then (if k < 20480 then backward4v4 k else backward4v5 k)
        else (if k < 28672 then backward4v6 k else backward4v7 k)))) >>>
      (15 * (k % 256))) %
    32768

private def backward (i : I) (k : ℕ) : ℕ :=
  ![backward0, backward1, backward2, backward3, backward4] i k

private def basis (i : I) (k : ℕ) : ℕ :=
  (![#[4, 5, 6], #[2, 36, 47, 16, 34, 56], #[3, 326, 239, 336, 74, 413, 2, 260, 355],
          #[2, 2052, 2819, 2470, 747, 4051, 156, 3360, 3964, 1924, 307, 2776],
          #[4, 24579, 11270, 27527, 20149, 17135, 3536, 3802, 19055, 3008, 568, 1135,
            14336, 24832, 31968]]
        i).getD
    k 0

private def inv (i : I) (k : ℕ) : ℕ :=
  (![#[3, 5, 1], #[62, 1, 19, 57, 8, 17], #[65, 64, 303, 146, 357, 108, 194, 278, 431],
          #[3068, 1, 2418, 1732, 1652, 3305, 4011, 2434, 1376, 2025, 121, 2416],
          #[9316, 10286, 1, 10693, 30702, 30536, 523, 11731, 11336, 11619, 22733, 11507,
            24806, 23573, 20573]]
        i).getD
    k 0

private def rel : I → ℕ :=
  ![2, 4, 230, 16, 12474]

private def jump (i : I) (k : ℕ) : ℕ :=
  let g := cycleIdx i k
  start i g + (k - start i g + 1) % lens i g

private def next (i : I) (x : ℕ) : ℕ :=
  let b := 2 ^ h i
  (2 * (x % b)) % b + b * jump i (x / b)

private def sumCoords (i : I) (f : Fin (n i) → Fin 8) : ℕ :=
  ∑ j : Fin (n i), (f j).val <<< (3 * j.val)

private def digits (i : I) (x : ℕ) (j : Fin (n i)) : Fin 8 :=
  ⟨coord x j.val, Nat.mod_lt _ (by decide)⟩

private def ticket (i : I) (x : ℕ) : Prop :=
  let y := forward i x
  y < M i ∧
    backward i y = x ∧
      step i y = forward i (next i x) ∧
        step i x < M i ∧
          sumCoords i (digits i x) = x ∧
            ∀ j : Fin (n i),
              coord (step i x) j.val =
                (timesTheta (coord x j.val) ^^^
                  (if j.val + 1 < n i then coord x (j.val + 1) else sq (coord x 0)))

private instance instCarlitzChartTest (i : I) (x : ℕ) : Decidable (ticket i x) := by
  unfold ticket; infer_instance

private lemma t0g0 : ∀ k : Fin 8, ticket 0 (0 + k.val) := by decide +kernel

private lemma all0 (x : ℕ) (hx : x < 8) : ticket 0 x := by
  simpa only [Nat.zero_add] using t0g0 ⟨x, hx⟩

private lemma t1g0 : ∀ k : Fin 64, ticket 1 (0 + k.val) := by decide +kernel

private lemma all1 (x : ℕ) (hx : x < 64) : ticket 1 x := by
  simpa only [Nat.zero_add] using t1g0 ⟨x, hx⟩

private lemma t2g0 : ∀ k : Fin 128, ticket 2 (0 + k.val) := by decide +kernel

private lemma t2g1 : ∀ k : Fin 128, ticket 2 (128 + k.val) := by decide +kernel

private lemma t2g2 : ∀ k : Fin 128, ticket 2 (256 + k.val) := by decide +kernel

private lemma t2g3 : ∀ k : Fin 128, ticket 2 (384 + k.val) := by decide +kernel

private lemma all2 (x : ℕ) (hx : x < 512) : ticket 2 x := by
  have blocks (b : Fin 4) (k : Fin 128) : ticket 2 (128 * b.val + k.val) := by
    fin_cases b
    · exact t2g0 k
    · exact t2g1 k
    · exact t2g2 k
    · exact t2g3 k
  have e := blocks ⟨x / 128, by omega⟩ ⟨x % 128, by omega⟩
  change ticket 2 (128 * (x / 128) + x % 128) at e
  rwa [show 128 * (x / 128) + x % 128 = x by omega] at e

private lemma t3g0 : ∀ k : Fin 128, ticket 3 (0 + k.val) := by decide +kernel

private lemma t3g1 : ∀ k : Fin 128, ticket 3 (128 + k.val) := by decide +kernel

private lemma t3g2 : ∀ k : Fin 128, ticket 3 (256 + k.val) := by decide +kernel

private lemma t3g3 : ∀ k : Fin 128, ticket 3 (384 + k.val) := by decide +kernel

private lemma t3g4 : ∀ k : Fin 128, ticket 3 (512 + k.val) := by decide +kernel

private lemma t3g5 : ∀ k : Fin 128, ticket 3 (640 + k.val) := by decide +kernel

private lemma t3g6 : ∀ k : Fin 128, ticket 3 (768 + k.val) := by decide +kernel

private lemma t3g7 : ∀ k : Fin 128, ticket 3 (896 + k.val) := by decide +kernel

private lemma t3g8 : ∀ k : Fin 128, ticket 3 (1024 + k.val) := by decide +kernel

private lemma t3g9 : ∀ k : Fin 128, ticket 3 (1152 + k.val) := by decide +kernel

private lemma t3g10 : ∀ k : Fin 128, ticket 3 (1280 + k.val) := by decide +kernel

private lemma t3g11 : ∀ k : Fin 128, ticket 3 (1408 + k.val) := by decide +kernel

private lemma t3g12 : ∀ k : Fin 128, ticket 3 (1536 + k.val) := by decide +kernel

private lemma t3g13 : ∀ k : Fin 128, ticket 3 (1664 + k.val) := by decide +kernel

private lemma t3g14 : ∀ k : Fin 128, ticket 3 (1792 + k.val) := by decide +kernel

private lemma t3g15 : ∀ k : Fin 128, ticket 3 (1920 + k.val) := by decide +kernel

private lemma t3g16 : ∀ k : Fin 128, ticket 3 (2048 + k.val) := by decide +kernel

private lemma t3g17 : ∀ k : Fin 128, ticket 3 (2176 + k.val) := by decide +kernel

private lemma t3g18 : ∀ k : Fin 128, ticket 3 (2304 + k.val) := by decide +kernel

private lemma t3g19 : ∀ k : Fin 128, ticket 3 (2432 + k.val) := by decide +kernel

private lemma t3g20 : ∀ k : Fin 128, ticket 3 (2560 + k.val) := by decide +kernel

private lemma t3g21 : ∀ k : Fin 128, ticket 3 (2688 + k.val) := by decide +kernel

private lemma t3g22 : ∀ k : Fin 128, ticket 3 (2816 + k.val) := by decide +kernel

private lemma t3g23 : ∀ k : Fin 128, ticket 3 (2944 + k.val) := by decide +kernel

private lemma t3g24 : ∀ k : Fin 128, ticket 3 (3072 + k.val) := by decide +kernel

private lemma t3g25 : ∀ k : Fin 128, ticket 3 (3200 + k.val) := by decide +kernel

private lemma t3g26 : ∀ k : Fin 128, ticket 3 (3328 + k.val) := by decide +kernel

private lemma t3g27 : ∀ k : Fin 128, ticket 3 (3456 + k.val) := by decide +kernel

private lemma t3g28 : ∀ k : Fin 128, ticket 3 (3584 + k.val) := by decide +kernel

private lemma t3g29 : ∀ k : Fin 128, ticket 3 (3712 + k.val) := by decide +kernel

private lemma t3g30 : ∀ k : Fin 128, ticket 3 (3840 + k.val) := by decide +kernel

private lemma t3g31 : ∀ k : Fin 128, ticket 3 (3968 + k.val) := by decide +kernel

private lemma all3 (x : ℕ) (hx : x < 4096) : ticket 3 x := by
  have blocks (b : Fin 32) (k : Fin 128) : ticket 3 (128 * b.val + k.val) := by
    fin_cases b
    · exact t3g0 k
    · exact t3g1 k
    · exact t3g2 k
    · exact t3g3 k
    · exact t3g4 k
    · exact t3g5 k
    · exact t3g6 k
    · exact t3g7 k
    · exact t3g8 k
    · exact t3g9 k
    · exact t3g10 k
    · exact t3g11 k
    · exact t3g12 k
    · exact t3g13 k
    · exact t3g14 k
    · exact t3g15 k
    · exact t3g16 k
    · exact t3g17 k
    · exact t3g18 k
    · exact t3g19 k
    · exact t3g20 k
    · exact t3g21 k
    · exact t3g22 k
    · exact t3g23 k
    · exact t3g24 k
    · exact t3g25 k
    · exact t3g26 k
    · exact t3g27 k
    · exact t3g28 k
    · exact t3g29 k
    · exact t3g30 k
    · exact t3g31 k
  have e := blocks ⟨x / 128, by omega⟩ ⟨x % 128, by omega⟩
  change ticket 3 (128 * (x / 128) + x % 128) at e
  rwa [show 128 * (x / 128) + x % 128 = x by omega] at e

private lemma t4g0 : ∀ k : Fin 128, ticket 4 (0 + k.val) := by decide +kernel

private lemma t4g1 : ∀ k : Fin 128, ticket 4 (128 + k.val) := by decide +kernel

private lemma t4g2 : ∀ k : Fin 128, ticket 4 (256 + k.val) := by decide +kernel

private lemma t4g3 : ∀ k : Fin 128, ticket 4 (384 + k.val) := by decide +kernel

private lemma t4g4 : ∀ k : Fin 128, ticket 4 (512 + k.val) := by decide +kernel

private lemma t4g5 : ∀ k : Fin 128, ticket 4 (640 + k.val) := by decide +kernel

private lemma t4g6 : ∀ k : Fin 128, ticket 4 (768 + k.val) := by decide +kernel

private lemma t4g7 : ∀ k : Fin 128, ticket 4 (896 + k.val) := by decide +kernel

private lemma t4g8 : ∀ k : Fin 128, ticket 4 (1024 + k.val) := by decide +kernel

private lemma t4g9 : ∀ k : Fin 128, ticket 4 (1152 + k.val) := by decide +kernel

private lemma t4g10 : ∀ k : Fin 128, ticket 4 (1280 + k.val) := by decide +kernel

private lemma t4g11 : ∀ k : Fin 128, ticket 4 (1408 + k.val) := by decide +kernel

private lemma t4g12 : ∀ k : Fin 128, ticket 4 (1536 + k.val) := by decide +kernel

private lemma t4g13 : ∀ k : Fin 128, ticket 4 (1664 + k.val) := by decide +kernel

private lemma t4g14 : ∀ k : Fin 128, ticket 4 (1792 + k.val) := by decide +kernel

private lemma t4g15 : ∀ k : Fin 128, ticket 4 (1920 + k.val) := by decide +kernel

private lemma t4g16 : ∀ k : Fin 128, ticket 4 (2048 + k.val) := by decide +kernel

private lemma t4g17 : ∀ k : Fin 128, ticket 4 (2176 + k.val) := by decide +kernel

private lemma t4g18 : ∀ k : Fin 128, ticket 4 (2304 + k.val) := by decide +kernel

private lemma t4g19 : ∀ k : Fin 128, ticket 4 (2432 + k.val) := by decide +kernel

private lemma t4g20 : ∀ k : Fin 128, ticket 4 (2560 + k.val) := by decide +kernel

private lemma t4g21 : ∀ k : Fin 128, ticket 4 (2688 + k.val) := by decide +kernel

private lemma t4g22 : ∀ k : Fin 128, ticket 4 (2816 + k.val) := by decide +kernel

private lemma t4g23 : ∀ k : Fin 128, ticket 4 (2944 + k.val) := by decide +kernel

private lemma t4g24 : ∀ k : Fin 128, ticket 4 (3072 + k.val) := by decide +kernel

private lemma t4g25 : ∀ k : Fin 128, ticket 4 (3200 + k.val) := by decide +kernel

private lemma t4g26 : ∀ k : Fin 128, ticket 4 (3328 + k.val) := by decide +kernel

private lemma t4g27 : ∀ k : Fin 128, ticket 4 (3456 + k.val) := by decide +kernel

private lemma t4g28 : ∀ k : Fin 128, ticket 4 (3584 + k.val) := by decide +kernel

private lemma t4g29 : ∀ k : Fin 128, ticket 4 (3712 + k.val) := by decide +kernel

private lemma t4g30 : ∀ k : Fin 128, ticket 4 (3840 + k.val) := by decide +kernel

private lemma t4g31 : ∀ k : Fin 128, ticket 4 (3968 + k.val) := by decide +kernel

private lemma t4g32 : ∀ k : Fin 128, ticket 4 (4096 + k.val) := by decide +kernel

private lemma t4g33 : ∀ k : Fin 128, ticket 4 (4224 + k.val) := by decide +kernel

private lemma t4g34 : ∀ k : Fin 128, ticket 4 (4352 + k.val) := by decide +kernel

private lemma t4g35 : ∀ k : Fin 128, ticket 4 (4480 + k.val) := by decide +kernel

private lemma t4g36 : ∀ k : Fin 128, ticket 4 (4608 + k.val) := by decide +kernel

private lemma t4g37 : ∀ k : Fin 128, ticket 4 (4736 + k.val) := by decide +kernel

private lemma t4g38 : ∀ k : Fin 128, ticket 4 (4864 + k.val) := by decide +kernel

private lemma t4g39 : ∀ k : Fin 128, ticket 4 (4992 + k.val) := by decide +kernel

private lemma t4g40 : ∀ k : Fin 128, ticket 4 (5120 + k.val) := by decide +kernel

private lemma t4g41 : ∀ k : Fin 128, ticket 4 (5248 + k.val) := by decide +kernel

private lemma t4g42 : ∀ k : Fin 128, ticket 4 (5376 + k.val) := by decide +kernel

private lemma t4g43 : ∀ k : Fin 128, ticket 4 (5504 + k.val) := by decide +kernel

private lemma t4g44 : ∀ k : Fin 128, ticket 4 (5632 + k.val) := by decide +kernel

private lemma t4g45 : ∀ k : Fin 128, ticket 4 (5760 + k.val) := by decide +kernel

private lemma t4g46 : ∀ k : Fin 128, ticket 4 (5888 + k.val) := by decide +kernel

private lemma t4g47 : ∀ k : Fin 128, ticket 4 (6016 + k.val) := by decide +kernel

private lemma t4g48 : ∀ k : Fin 128, ticket 4 (6144 + k.val) := by decide +kernel

private lemma t4g49 : ∀ k : Fin 128, ticket 4 (6272 + k.val) := by decide +kernel

private lemma t4g50 : ∀ k : Fin 128, ticket 4 (6400 + k.val) := by decide +kernel

private lemma t4g51 : ∀ k : Fin 128, ticket 4 (6528 + k.val) := by decide +kernel

private lemma t4g52 : ∀ k : Fin 128, ticket 4 (6656 + k.val) := by decide +kernel

private lemma t4g53 : ∀ k : Fin 128, ticket 4 (6784 + k.val) := by decide +kernel

private lemma t4g54 : ∀ k : Fin 128, ticket 4 (6912 + k.val) := by decide +kernel

private lemma t4g55 : ∀ k : Fin 128, ticket 4 (7040 + k.val) := by decide +kernel

private lemma t4g56 : ∀ k : Fin 128, ticket 4 (7168 + k.val) := by decide +kernel

private lemma t4g57 : ∀ k : Fin 128, ticket 4 (7296 + k.val) := by decide +kernel

private lemma t4g58 : ∀ k : Fin 128, ticket 4 (7424 + k.val) := by decide +kernel

private lemma t4g59 : ∀ k : Fin 128, ticket 4 (7552 + k.val) := by decide +kernel

private lemma t4g60 : ∀ k : Fin 128, ticket 4 (7680 + k.val) := by decide +kernel

private lemma t4g61 : ∀ k : Fin 128, ticket 4 (7808 + k.val) := by decide +kernel

private lemma t4g62 : ∀ k : Fin 128, ticket 4 (7936 + k.val) := by decide +kernel

private lemma t4g63 : ∀ k : Fin 128, ticket 4 (8064 + k.val) := by decide +kernel

private lemma t4g64 : ∀ k : Fin 128, ticket 4 (8192 + k.val) := by decide +kernel

private lemma t4g65 : ∀ k : Fin 128, ticket 4 (8320 + k.val) := by decide +kernel

private lemma t4g66 : ∀ k : Fin 128, ticket 4 (8448 + k.val) := by decide +kernel

private lemma t4g67 : ∀ k : Fin 128, ticket 4 (8576 + k.val) := by decide +kernel

private lemma t4g68 : ∀ k : Fin 128, ticket 4 (8704 + k.val) := by decide +kernel

private lemma t4g69 : ∀ k : Fin 128, ticket 4 (8832 + k.val) := by decide +kernel

private lemma t4g70 : ∀ k : Fin 128, ticket 4 (8960 + k.val) := by decide +kernel

private lemma t4g71 : ∀ k : Fin 128, ticket 4 (9088 + k.val) := by decide +kernel

private lemma t4g72 : ∀ k : Fin 128, ticket 4 (9216 + k.val) := by decide +kernel

private lemma t4g73 : ∀ k : Fin 128, ticket 4 (9344 + k.val) := by decide +kernel

private lemma t4g74 : ∀ k : Fin 128, ticket 4 (9472 + k.val) := by decide +kernel

private lemma t4g75 : ∀ k : Fin 128, ticket 4 (9600 + k.val) := by decide +kernel

private lemma t4g76 : ∀ k : Fin 128, ticket 4 (9728 + k.val) := by decide +kernel

private lemma t4g77 : ∀ k : Fin 128, ticket 4 (9856 + k.val) := by decide +kernel

private lemma t4g78 : ∀ k : Fin 128, ticket 4 (9984 + k.val) := by decide +kernel

private lemma t4g79 : ∀ k : Fin 128, ticket 4 (10112 + k.val) := by decide +kernel

private lemma t4g80 : ∀ k : Fin 128, ticket 4 (10240 + k.val) := by decide +kernel

private lemma t4g81 : ∀ k : Fin 128, ticket 4 (10368 + k.val) := by decide +kernel

private lemma t4g82 : ∀ k : Fin 128, ticket 4 (10496 + k.val) := by decide +kernel

private lemma t4g83 : ∀ k : Fin 128, ticket 4 (10624 + k.val) := by decide +kernel

private lemma t4g84 : ∀ k : Fin 128, ticket 4 (10752 + k.val) := by decide +kernel

private lemma t4g85 : ∀ k : Fin 128, ticket 4 (10880 + k.val) := by decide +kernel

private lemma t4g86 : ∀ k : Fin 128, ticket 4 (11008 + k.val) := by decide +kernel

private lemma t4g87 : ∀ k : Fin 128, ticket 4 (11136 + k.val) := by decide +kernel

private lemma t4g88 : ∀ k : Fin 128, ticket 4 (11264 + k.val) := by decide +kernel

private lemma t4g89 : ∀ k : Fin 128, ticket 4 (11392 + k.val) := by decide +kernel

private lemma t4g90 : ∀ k : Fin 128, ticket 4 (11520 + k.val) := by decide +kernel

private lemma t4g91 : ∀ k : Fin 128, ticket 4 (11648 + k.val) := by decide +kernel

private lemma t4g92 : ∀ k : Fin 128, ticket 4 (11776 + k.val) := by decide +kernel

private lemma t4g93 : ∀ k : Fin 128, ticket 4 (11904 + k.val) := by decide +kernel

private lemma t4g94 : ∀ k : Fin 128, ticket 4 (12032 + k.val) := by decide +kernel

private lemma t4g95 : ∀ k : Fin 128, ticket 4 (12160 + k.val) := by decide +kernel

private lemma t4g96 : ∀ k : Fin 128, ticket 4 (12288 + k.val) := by decide +kernel

private lemma t4g97 : ∀ k : Fin 128, ticket 4 (12416 + k.val) := by decide +kernel

private lemma t4g98 : ∀ k : Fin 128, ticket 4 (12544 + k.val) := by decide +kernel

private lemma t4g99 : ∀ k : Fin 128, ticket 4 (12672 + k.val) := by decide +kernel

private lemma t4g100 : ∀ k : Fin 128, ticket 4 (12800 + k.val) := by decide +kernel

private lemma t4g101 : ∀ k : Fin 128, ticket 4 (12928 + k.val) := by decide +kernel

private lemma t4g102 : ∀ k : Fin 128, ticket 4 (13056 + k.val) := by decide +kernel

private lemma t4g103 : ∀ k : Fin 128, ticket 4 (13184 + k.val) := by decide +kernel

private lemma t4g104 : ∀ k : Fin 128, ticket 4 (13312 + k.val) := by decide +kernel

private lemma t4g105 : ∀ k : Fin 128, ticket 4 (13440 + k.val) := by decide +kernel

private lemma t4g106 : ∀ k : Fin 128, ticket 4 (13568 + k.val) := by decide +kernel

private lemma t4g107 : ∀ k : Fin 128, ticket 4 (13696 + k.val) := by decide +kernel

private lemma t4g108 : ∀ k : Fin 128, ticket 4 (13824 + k.val) := by decide +kernel

private lemma t4g109 : ∀ k : Fin 128, ticket 4 (13952 + k.val) := by decide +kernel

private lemma t4g110 : ∀ k : Fin 128, ticket 4 (14080 + k.val) := by decide +kernel

private lemma t4g111 : ∀ k : Fin 128, ticket 4 (14208 + k.val) := by decide +kernel

private lemma t4g112 : ∀ k : Fin 128, ticket 4 (14336 + k.val) := by decide +kernel

private lemma t4g113 : ∀ k : Fin 128, ticket 4 (14464 + k.val) := by decide +kernel

private lemma t4g114 : ∀ k : Fin 128, ticket 4 (14592 + k.val) := by decide +kernel

private lemma t4g115 : ∀ k : Fin 128, ticket 4 (14720 + k.val) := by decide +kernel

private lemma t4g116 : ∀ k : Fin 128, ticket 4 (14848 + k.val) := by decide +kernel

private lemma t4g117 : ∀ k : Fin 128, ticket 4 (14976 + k.val) := by decide +kernel

private lemma t4g118 : ∀ k : Fin 128, ticket 4 (15104 + k.val) := by decide +kernel

private lemma t4g119 : ∀ k : Fin 128, ticket 4 (15232 + k.val) := by decide +kernel

private lemma t4g120 : ∀ k : Fin 128, ticket 4 (15360 + k.val) := by decide +kernel

private lemma t4g121 : ∀ k : Fin 128, ticket 4 (15488 + k.val) := by decide +kernel

private lemma t4g122 : ∀ k : Fin 128, ticket 4 (15616 + k.val) := by decide +kernel

private lemma t4g123 : ∀ k : Fin 128, ticket 4 (15744 + k.val) := by decide +kernel

private lemma t4g124 : ∀ k : Fin 128, ticket 4 (15872 + k.val) := by decide +kernel

private lemma t4g125 : ∀ k : Fin 128, ticket 4 (16000 + k.val) := by decide +kernel

private lemma t4g126 : ∀ k : Fin 128, ticket 4 (16128 + k.val) := by decide +kernel

private lemma t4g127 : ∀ k : Fin 128, ticket 4 (16256 + k.val) := by decide +kernel

private lemma t4g128 : ∀ k : Fin 128, ticket 4 (16384 + k.val) := by decide +kernel

private lemma t4g129 : ∀ k : Fin 128, ticket 4 (16512 + k.val) := by decide +kernel

private lemma t4g130 : ∀ k : Fin 128, ticket 4 (16640 + k.val) := by decide +kernel

private lemma t4g131 : ∀ k : Fin 128, ticket 4 (16768 + k.val) := by decide +kernel

private lemma t4g132 : ∀ k : Fin 128, ticket 4 (16896 + k.val) := by decide +kernel

private lemma t4g133 : ∀ k : Fin 128, ticket 4 (17024 + k.val) := by decide +kernel

private lemma t4g134 : ∀ k : Fin 128, ticket 4 (17152 + k.val) := by decide +kernel

private lemma t4g135 : ∀ k : Fin 128, ticket 4 (17280 + k.val) := by decide +kernel

private lemma t4g136 : ∀ k : Fin 128, ticket 4 (17408 + k.val) := by decide +kernel

private lemma t4g137 : ∀ k : Fin 128, ticket 4 (17536 + k.val) := by decide +kernel

private lemma t4g138 : ∀ k : Fin 128, ticket 4 (17664 + k.val) := by decide +kernel

private lemma t4g139 : ∀ k : Fin 128, ticket 4 (17792 + k.val) := by decide +kernel

private lemma t4g140 : ∀ k : Fin 128, ticket 4 (17920 + k.val) := by decide +kernel

private lemma t4g141 : ∀ k : Fin 128, ticket 4 (18048 + k.val) := by decide +kernel

private lemma t4g142 : ∀ k : Fin 128, ticket 4 (18176 + k.val) := by decide +kernel

private lemma t4g143 : ∀ k : Fin 128, ticket 4 (18304 + k.val) := by decide +kernel

private lemma t4g144 : ∀ k : Fin 128, ticket 4 (18432 + k.val) := by decide +kernel

private lemma t4g145 : ∀ k : Fin 128, ticket 4 (18560 + k.val) := by decide +kernel

private lemma t4g146 : ∀ k : Fin 128, ticket 4 (18688 + k.val) := by decide +kernel

private lemma t4g147 : ∀ k : Fin 128, ticket 4 (18816 + k.val) := by decide +kernel

private lemma t4g148 : ∀ k : Fin 128, ticket 4 (18944 + k.val) := by decide +kernel

private lemma t4g149 : ∀ k : Fin 128, ticket 4 (19072 + k.val) := by decide +kernel

private lemma t4g150 : ∀ k : Fin 128, ticket 4 (19200 + k.val) := by decide +kernel

private lemma t4g151 : ∀ k : Fin 128, ticket 4 (19328 + k.val) := by decide +kernel

private lemma t4g152 : ∀ k : Fin 128, ticket 4 (19456 + k.val) := by decide +kernel

private lemma t4g153 : ∀ k : Fin 128, ticket 4 (19584 + k.val) := by decide +kernel

private lemma t4g154 : ∀ k : Fin 128, ticket 4 (19712 + k.val) := by decide +kernel

private lemma t4g155 : ∀ k : Fin 128, ticket 4 (19840 + k.val) := by decide +kernel

private lemma t4g156 : ∀ k : Fin 128, ticket 4 (19968 + k.val) := by decide +kernel

private lemma t4g157 : ∀ k : Fin 128, ticket 4 (20096 + k.val) := by decide +kernel

private lemma t4g158 : ∀ k : Fin 128, ticket 4 (20224 + k.val) := by decide +kernel

private lemma t4g159 : ∀ k : Fin 128, ticket 4 (20352 + k.val) := by decide +kernel

private lemma t4g160 : ∀ k : Fin 128, ticket 4 (20480 + k.val) := by decide +kernel

private lemma t4g161 : ∀ k : Fin 128, ticket 4 (20608 + k.val) := by decide +kernel

private lemma t4g162 : ∀ k : Fin 128, ticket 4 (20736 + k.val) := by decide +kernel

private lemma t4g163 : ∀ k : Fin 128, ticket 4 (20864 + k.val) := by decide +kernel

private lemma t4g164 : ∀ k : Fin 128, ticket 4 (20992 + k.val) := by decide +kernel

private lemma t4g165 : ∀ k : Fin 128, ticket 4 (21120 + k.val) := by decide +kernel

private lemma t4g166 : ∀ k : Fin 128, ticket 4 (21248 + k.val) := by decide +kernel

private lemma t4g167 : ∀ k : Fin 128, ticket 4 (21376 + k.val) := by decide +kernel

private lemma t4g168 : ∀ k : Fin 128, ticket 4 (21504 + k.val) := by decide +kernel

private lemma t4g169 : ∀ k : Fin 128, ticket 4 (21632 + k.val) := by decide +kernel

private lemma t4g170 : ∀ k : Fin 128, ticket 4 (21760 + k.val) := by decide +kernel

private lemma t4g171 : ∀ k : Fin 128, ticket 4 (21888 + k.val) := by decide +kernel

private lemma t4g172 : ∀ k : Fin 128, ticket 4 (22016 + k.val) := by decide +kernel

private lemma t4g173 : ∀ k : Fin 128, ticket 4 (22144 + k.val) := by decide +kernel

private lemma t4g174 : ∀ k : Fin 128, ticket 4 (22272 + k.val) := by decide +kernel

private lemma t4g175 : ∀ k : Fin 128, ticket 4 (22400 + k.val) := by decide +kernel

private lemma t4g176 : ∀ k : Fin 128, ticket 4 (22528 + k.val) := by decide +kernel

private lemma t4g177 : ∀ k : Fin 128, ticket 4 (22656 + k.val) := by decide +kernel

private lemma t4g178 : ∀ k : Fin 128, ticket 4 (22784 + k.val) := by decide +kernel

private lemma t4g179 : ∀ k : Fin 128, ticket 4 (22912 + k.val) := by decide +kernel

private lemma t4g180 : ∀ k : Fin 128, ticket 4 (23040 + k.val) := by decide +kernel

private lemma t4g181 : ∀ k : Fin 128, ticket 4 (23168 + k.val) := by decide +kernel

private lemma t4g182 : ∀ k : Fin 128, ticket 4 (23296 + k.val) := by decide +kernel

private lemma t4g183 : ∀ k : Fin 128, ticket 4 (23424 + k.val) := by decide +kernel

private lemma t4g184 : ∀ k : Fin 128, ticket 4 (23552 + k.val) := by decide +kernel

private lemma t4g185 : ∀ k : Fin 128, ticket 4 (23680 + k.val) := by decide +kernel

private lemma t4g186 : ∀ k : Fin 128, ticket 4 (23808 + k.val) := by decide +kernel

private lemma t4g187 : ∀ k : Fin 128, ticket 4 (23936 + k.val) := by decide +kernel

private lemma t4g188 : ∀ k : Fin 128, ticket 4 (24064 + k.val) := by decide +kernel

private lemma t4g189 : ∀ k : Fin 128, ticket 4 (24192 + k.val) := by decide +kernel

private lemma t4g190 : ∀ k : Fin 128, ticket 4 (24320 + k.val) := by decide +kernel

private lemma t4g191 : ∀ k : Fin 128, ticket 4 (24448 + k.val) := by decide +kernel

private lemma t4g192 : ∀ k : Fin 128, ticket 4 (24576 + k.val) := by decide +kernel

private lemma t4g193 : ∀ k : Fin 128, ticket 4 (24704 + k.val) := by decide +kernel

private lemma t4g194 : ∀ k : Fin 128, ticket 4 (24832 + k.val) := by decide +kernel

private lemma t4g195 : ∀ k : Fin 128, ticket 4 (24960 + k.val) := by decide +kernel

private lemma t4g196 : ∀ k : Fin 128, ticket 4 (25088 + k.val) := by decide +kernel

private lemma t4g197 : ∀ k : Fin 128, ticket 4 (25216 + k.val) := by decide +kernel

private lemma t4g198 : ∀ k : Fin 128, ticket 4 (25344 + k.val) := by decide +kernel

private lemma t4g199 : ∀ k : Fin 128, ticket 4 (25472 + k.val) := by decide +kernel

private lemma t4g200 : ∀ k : Fin 128, ticket 4 (25600 + k.val) := by decide +kernel

private lemma t4g201 : ∀ k : Fin 128, ticket 4 (25728 + k.val) := by decide +kernel

private lemma t4g202 : ∀ k : Fin 128, ticket 4 (25856 + k.val) := by decide +kernel

private lemma t4g203 : ∀ k : Fin 128, ticket 4 (25984 + k.val) := by decide +kernel

private lemma t4g204 : ∀ k : Fin 128, ticket 4 (26112 + k.val) := by decide +kernel

private lemma t4g205 : ∀ k : Fin 128, ticket 4 (26240 + k.val) := by decide +kernel

private lemma t4g206 : ∀ k : Fin 128, ticket 4 (26368 + k.val) := by decide +kernel

private lemma t4g207 : ∀ k : Fin 128, ticket 4 (26496 + k.val) := by decide +kernel

private lemma t4g208 : ∀ k : Fin 128, ticket 4 (26624 + k.val) := by decide +kernel

private lemma t4g209 : ∀ k : Fin 128, ticket 4 (26752 + k.val) := by decide +kernel

private lemma t4g210 : ∀ k : Fin 128, ticket 4 (26880 + k.val) := by decide +kernel

private lemma t4g211 : ∀ k : Fin 128, ticket 4 (27008 + k.val) := by decide +kernel

private lemma t4g212 : ∀ k : Fin 128, ticket 4 (27136 + k.val) := by decide +kernel

private lemma t4g213 : ∀ k : Fin 128, ticket 4 (27264 + k.val) := by decide +kernel

private lemma t4g214 : ∀ k : Fin 128, ticket 4 (27392 + k.val) := by decide +kernel

private lemma t4g215 : ∀ k : Fin 128, ticket 4 (27520 + k.val) := by decide +kernel

private lemma t4g216 : ∀ k : Fin 128, ticket 4 (27648 + k.val) := by decide +kernel

private lemma t4g217 : ∀ k : Fin 128, ticket 4 (27776 + k.val) := by decide +kernel

private lemma t4g218 : ∀ k : Fin 128, ticket 4 (27904 + k.val) := by decide +kernel

private lemma t4g219 : ∀ k : Fin 128, ticket 4 (28032 + k.val) := by decide +kernel

private lemma t4g220 : ∀ k : Fin 128, ticket 4 (28160 + k.val) := by decide +kernel

private lemma t4g221 : ∀ k : Fin 128, ticket 4 (28288 + k.val) := by decide +kernel

private lemma t4g222 : ∀ k : Fin 128, ticket 4 (28416 + k.val) := by decide +kernel

private lemma t4g223 : ∀ k : Fin 128, ticket 4 (28544 + k.val) := by decide +kernel

private lemma t4g224 : ∀ k : Fin 128, ticket 4 (28672 + k.val) := by decide +kernel

private lemma t4g225 : ∀ k : Fin 128, ticket 4 (28800 + k.val) := by decide +kernel

private lemma t4g226 : ∀ k : Fin 128, ticket 4 (28928 + k.val) := by decide +kernel

private lemma t4g227 : ∀ k : Fin 128, ticket 4 (29056 + k.val) := by decide +kernel

private lemma t4g228 : ∀ k : Fin 128, ticket 4 (29184 + k.val) := by decide +kernel

private lemma t4g229 : ∀ k : Fin 128, ticket 4 (29312 + k.val) := by decide +kernel

private lemma t4g230 : ∀ k : Fin 128, ticket 4 (29440 + k.val) := by decide +kernel

private lemma t4g231 : ∀ k : Fin 128, ticket 4 (29568 + k.val) := by decide +kernel

private lemma t4g232 : ∀ k : Fin 128, ticket 4 (29696 + k.val) := by decide +kernel

private lemma t4g233 : ∀ k : Fin 128, ticket 4 (29824 + k.val) := by decide +kernel

private lemma t4g234 : ∀ k : Fin 128, ticket 4 (29952 + k.val) := by decide +kernel

private lemma t4g235 : ∀ k : Fin 128, ticket 4 (30080 + k.val) := by decide +kernel

private lemma t4g236 : ∀ k : Fin 128, ticket 4 (30208 + k.val) := by decide +kernel

private lemma t4g237 : ∀ k : Fin 128, ticket 4 (30336 + k.val) := by decide +kernel

private lemma t4g238 : ∀ k : Fin 128, ticket 4 (30464 + k.val) := by decide +kernel

private lemma t4g239 : ∀ k : Fin 128, ticket 4 (30592 + k.val) := by decide +kernel

private lemma t4g240 : ∀ k : Fin 128, ticket 4 (30720 + k.val) := by decide +kernel

private lemma t4g241 : ∀ k : Fin 128, ticket 4 (30848 + k.val) := by decide +kernel

private lemma t4g242 : ∀ k : Fin 128, ticket 4 (30976 + k.val) := by decide +kernel

private lemma t4g243 : ∀ k : Fin 128, ticket 4 (31104 + k.val) := by decide +kernel

private lemma t4g244 : ∀ k : Fin 128, ticket 4 (31232 + k.val) := by decide +kernel

private lemma t4g245 : ∀ k : Fin 128, ticket 4 (31360 + k.val) := by decide +kernel

private lemma t4g246 : ∀ k : Fin 128, ticket 4 (31488 + k.val) := by decide +kernel

private lemma t4g247 : ∀ k : Fin 128, ticket 4 (31616 + k.val) := by decide +kernel

private lemma t4g248 : ∀ k : Fin 128, ticket 4 (31744 + k.val) := by decide +kernel

private lemma t4g249 : ∀ k : Fin 128, ticket 4 (31872 + k.val) := by decide +kernel

private lemma t4g250 : ∀ k : Fin 128, ticket 4 (32000 + k.val) := by decide +kernel

private lemma t4g251 : ∀ k : Fin 128, ticket 4 (32128 + k.val) := by decide +kernel

private lemma t4g252 : ∀ k : Fin 128, ticket 4 (32256 + k.val) := by decide +kernel

private lemma t4g253 : ∀ k : Fin 128, ticket 4 (32384 + k.val) := by decide +kernel

private lemma t4g254 : ∀ k : Fin 128, ticket 4 (32512 + k.val) := by decide +kernel

private lemma t4g255 : ∀ k : Fin 128, ticket 4 (32640 + k.val) := by decide +kernel

private lemma all4 (x : ℕ) (hx : x < 32768) : ticket 4 x := by
  have blocks (b : Fin 256) (k : Fin 128) : ticket 4 (128 * b.val + k.val) := by
    fin_cases b
    · exact t4g0 k
    · exact t4g1 k
    · exact t4g2 k
    · exact t4g3 k
    · exact t4g4 k
    · exact t4g5 k
    · exact t4g6 k
    · exact t4g7 k
    · exact t4g8 k
    · exact t4g9 k
    · exact t4g10 k
    · exact t4g11 k
    · exact t4g12 k
    · exact t4g13 k
    · exact t4g14 k
    · exact t4g15 k
    · exact t4g16 k
    · exact t4g17 k
    · exact t4g18 k
    · exact t4g19 k
    · exact t4g20 k
    · exact t4g21 k
    · exact t4g22 k
    · exact t4g23 k
    · exact t4g24 k
    · exact t4g25 k
    · exact t4g26 k
    · exact t4g27 k
    · exact t4g28 k
    · exact t4g29 k
    · exact t4g30 k
    · exact t4g31 k
    · exact t4g32 k
    · exact t4g33 k
    · exact t4g34 k
    · exact t4g35 k
    · exact t4g36 k
    · exact t4g37 k
    · exact t4g38 k
    · exact t4g39 k
    · exact t4g40 k
    · exact t4g41 k
    · exact t4g42 k
    · exact t4g43 k
    · exact t4g44 k
    · exact t4g45 k
    · exact t4g46 k
    · exact t4g47 k
    · exact t4g48 k
    · exact t4g49 k
    · exact t4g50 k
    · exact t4g51 k
    · exact t4g52 k
    · exact t4g53 k
    · exact t4g54 k
    · exact t4g55 k
    · exact t4g56 k
    · exact t4g57 k
    · exact t4g58 k
    · exact t4g59 k
    · exact t4g60 k
    · exact t4g61 k
    · exact t4g62 k
    · exact t4g63 k
    · exact t4g64 k
    · exact t4g65 k
    · exact t4g66 k
    · exact t4g67 k
    · exact t4g68 k
    · exact t4g69 k
    · exact t4g70 k
    · exact t4g71 k
    · exact t4g72 k
    · exact t4g73 k
    · exact t4g74 k
    · exact t4g75 k
    · exact t4g76 k
    · exact t4g77 k
    · exact t4g78 k
    · exact t4g79 k
    · exact t4g80 k
    · exact t4g81 k
    · exact t4g82 k
    · exact t4g83 k
    · exact t4g84 k
    · exact t4g85 k
    · exact t4g86 k
    · exact t4g87 k
    · exact t4g88 k
    · exact t4g89 k
    · exact t4g90 k
    · exact t4g91 k
    · exact t4g92 k
    · exact t4g93 k
    · exact t4g94 k
    · exact t4g95 k
    · exact t4g96 k
    · exact t4g97 k
    · exact t4g98 k
    · exact t4g99 k
    · exact t4g100 k
    · exact t4g101 k
    · exact t4g102 k
    · exact t4g103 k
    · exact t4g104 k
    · exact t4g105 k
    · exact t4g106 k
    · exact t4g107 k
    · exact t4g108 k
    · exact t4g109 k
    · exact t4g110 k
    · exact t4g111 k
    · exact t4g112 k
    · exact t4g113 k
    · exact t4g114 k
    · exact t4g115 k
    · exact t4g116 k
    · exact t4g117 k
    · exact t4g118 k
    · exact t4g119 k
    · exact t4g120 k
    · exact t4g121 k
    · exact t4g122 k
    · exact t4g123 k
    · exact t4g124 k
    · exact t4g125 k
    · exact t4g126 k
    · exact t4g127 k
    · exact t4g128 k
    · exact t4g129 k
    · exact t4g130 k
    · exact t4g131 k
    · exact t4g132 k
    · exact t4g133 k
    · exact t4g134 k
    · exact t4g135 k
    · exact t4g136 k
    · exact t4g137 k
    · exact t4g138 k
    · exact t4g139 k
    · exact t4g140 k
    · exact t4g141 k
    · exact t4g142 k
    · exact t4g143 k
    · exact t4g144 k
    · exact t4g145 k
    · exact t4g146 k
    · exact t4g147 k
    · exact t4g148 k
    · exact t4g149 k
    · exact t4g150 k
    · exact t4g151 k
    · exact t4g152 k
    · exact t4g153 k
    · exact t4g154 k
    · exact t4g155 k
    · exact t4g156 k
    · exact t4g157 k
    · exact t4g158 k
    · exact t4g159 k
    · exact t4g160 k
    · exact t4g161 k
    · exact t4g162 k
    · exact t4g163 k
    · exact t4g164 k
    · exact t4g165 k
    · exact t4g166 k
    · exact t4g167 k
    · exact t4g168 k
    · exact t4g169 k
    · exact t4g170 k
    · exact t4g171 k
    · exact t4g172 k
    · exact t4g173 k
    · exact t4g174 k
    · exact t4g175 k
    · exact t4g176 k
    · exact t4g177 k
    · exact t4g178 k
    · exact t4g179 k
    · exact t4g180 k
    · exact t4g181 k
    · exact t4g182 k
    · exact t4g183 k
    · exact t4g184 k
    · exact t4g185 k
    · exact t4g186 k
    · exact t4g187 k
    · exact t4g188 k
    · exact t4g189 k
    · exact t4g190 k
    · exact t4g191 k
    · exact t4g192 k
    · exact t4g193 k
    · exact t4g194 k
    · exact t4g195 k
    · exact t4g196 k
    · exact t4g197 k
    · exact t4g198 k
    · exact t4g199 k
    · exact t4g200 k
    · exact t4g201 k
    · exact t4g202 k
    · exact t4g203 k
    · exact t4g204 k
    · exact t4g205 k
    · exact t4g206 k
    · exact t4g207 k
    · exact t4g208 k
    · exact t4g209 k
    · exact t4g210 k
    · exact t4g211 k
    · exact t4g212 k
    · exact t4g213 k
    · exact t4g214 k
    · exact t4g215 k
    · exact t4g216 k
    · exact t4g217 k
    · exact t4g218 k
    · exact t4g219 k
    · exact t4g220 k
    · exact t4g221 k
    · exact t4g222 k
    · exact t4g223 k
    · exact t4g224 k
    · exact t4g225 k
    · exact t4g226 k
    · exact t4g227 k
    · exact t4g228 k
    · exact t4g229 k
    · exact t4g230 k
    · exact t4g231 k
    · exact t4g232 k
    · exact t4g233 k
    · exact t4g234 k
    · exact t4g235 k
    · exact t4g236 k
    · exact t4g237 k
    · exact t4g238 k
    · exact t4g239 k
    · exact t4g240 k
    · exact t4g241 k
    · exact t4g242 k
    · exact t4g243 k
    · exact t4g244 k
    · exact t4g245 k
    · exact t4g246 k
    · exact t4g247 k
    · exact t4g248 k
    · exact t4g249 k
    · exact t4g250 k
    · exact t4g251 k
    · exact t4g252 k
    · exact t4g253 k
    · exact t4g254 k
    · exact t4g255 k
  have e := blocks ⟨x / 128, by omega⟩ ⟨x % 128, by omega⟩
  change ticket 4 (128 * (x / 128) + x % 128) at e
  rwa [show 128 * (x / 128) + x % 128 = x by omega] at e

private lemma certified (i : I) (x : ℕ) (hx : x < M i) : ticket i x := by
  fin_cases i
  · exact all0 x hx
  · exact all1 x hx
  · exact all2 x hx
  · exact all3 x hx
  · exact all4 x hx

private abbrev V (i : I) :=
  Fin (M i)

private instance instCarlitzStateNz (i : I) : NeZero (M i) :=
  ⟨by unfold M; positivity⟩

private def pt (i : I) (k : V i) : V i :=
  ⟨forward i k.val, (certified i k.val k.isLt).1⟩

private lemma pointInj (i : I) : Function.Injective (pt i) := by
  intro k l he
  apply Fin.ext; have e := congrArg (fun a : V i => backward i a.val) he
  change backward i (forward i k.val) = backward i (forward i l.val) at e
  simpa only [(certified i k.val k.isLt).2.1, (certified i l.val l.isLt).2.1] using e

private lemma pointSurj (i : I) : Function.Surjective (pt i) :=
  Finite.surjective_of_injective (pointInj i)

private def H (i : I) : ℕ :=
  2 ^ h i

private abbrev cyc (i : I) :=
  Fin (ncycles i)

private def perPts (i : I) : ℕ :=
  M i / H i

private lemma intervals0 (g : Fin 3) (j : Fin (len0 g.val)) :
    which0 (base0 g.val + j.val) = g.val := by
  have h1 := g.isLt; have h2 := j.isLt
  unfold which0 base0; unfold len0 at h2; split_ifs at * <;> omega

private lemma bounds0 (k : Fin 4) :
    let g := which0 k.val
    g < 3 ∧ base0 g ≤ k.val ∧ k.val < base0 g + len0 g :=
  by have h1 := k.isLt; dsimp only; unfold which0 base0 len0; split_ifs <;> omega

private lemma intervals1 (g : Fin 6) (j : Fin (len1 g.val)) :
    which1 (base1 g.val + j.val) = g.val := by
  have h1 := g.isLt; have h2 := j.isLt
  unfold which1 base1; unfold len1 at h2; split_ifs at * <;> omega

private lemma bounds1 (k : Fin 16) :
    let g := which1 k.val
    g < 6 ∧ base1 g ≤ k.val ∧ k.val < base1 g + len1 g :=
  by have h1 := k.isLt; dsimp only; unfold which1 base1 len1; split_ifs <;> omega

private lemma intervals2 (g : Fin 18) (j : Fin (len2 g.val)) :
    which2 (base2 g.val + j.val) = g.val := by revert j g; decide +kernel

private lemma bounds2 (k : Fin 256) :
    let g := which2 k.val
    g < 18 ∧ base2 g ≤ k.val ∧ k.val < base2 g + len2 g :=
  by revert k; decide +kernel

private lemma intervals3 (g : Fin 36) (j : Fin (len3 g.val)) :
    which3 (base3 g.val + j.val) = g.val := by
  have h1 := g.isLt; have h2 := j.isLt
  unfold which3 base3; unfold len3 at h2; split_ifs at * <;> omega

private lemma bounds3 (k : Fin 256) :
    let g := which3 k.val
    g < 36 ∧ base3 g ≤ k.val ∧ k.val < base3 g + len3 g :=
  by have h1 := k.isLt; dsimp only; unfold which3 base3 len3; split_ifs <;> omega

private lemma intervals4 (g : Fin 6) (j : Fin (len4 g.val)) :
    which4 (base4 g.val + j.val) = g.val := by
  have h1 := g.isLt; have h2 := j.isLt
  unfold which4 base4; unfold len4 at h2; split_ifs at * <;> omega

private lemma bounds4 (k : Fin 16384) :
    let g := which4 k.val
    g < 6 ∧ base4 g ≤ k.val ∧ k.val < base4 g + len4 g :=
  by have h1 := k.isLt; dsimp only; unfold which4 base4 len4; split_ifs <;> omega

private lemma geometry (i : I) :
    (H i > 0 ∧ H i * perPts i = M i) ∧
      (∀ g : cyc i,
          lens i g.val > 0 ∧
            start i g.val + lens i g.val ≤ perPts i ∧
              ∀ j : Fin (lens i g.val), cycleIdx i (start i g.val + j.val) = g.val) ∧
        ∀ k : Fin (perPts i),
          let g := cycleIdx i k.val
          g < ncycles i ∧ start i g ≤ k.val ∧ k.val < start i g + lens i g := by
  refine ⟨(by decide +kernel : ∀ s : I, H s > 0 ∧ H s * perPts s = M s) i, ?_, ?_⟩
  · intro g
    have limits :
      ∀ i : I, ∀ g : cyc i, lens i g.val > 0 ∧ start i g.val + lens i g.val ≤ perPts i :=
      by decide +kernel
    refine ⟨(limits i g).1, (limits i g).2, ?_⟩; revert g; fin_cases i
    · exact intervals0
    · exact intervals1
    · exact intervals2
    · exact intervals3
    · exact intervals4
  · fin_cases i
    · exact bounds0
    · exact bounds1
    · exact bounds2
    · exact bounds3
    · exact bounds4

private def pack (i : I) (g : cyc i) (j y : ℕ) : V i :=
  ⟨(y % H i) + H i * (start i g.val + j % lens i g.val),
    by
    have a := (geometry i).1; have b := (geometry i).2.1 g; have hy := Nat.mod_lt y a.1
    have hj := Nat.mod_lt j b.1
    have h' : start i g.val + j % lens i g.val < perPts i := by omega
    have h'' := Nat.mul_le_mul_left (H i) (Nat.succ_le_of_lt h')
    rw [Nat.mul_succ] at h''; omega⟩

private lemma unpack (i : I) (g : cyc i) (j y : ℕ) :
    let v := pack i g j y
    v.val % H i = y % H i ∧
      v.val / H i = start i g.val + j % lens i g.val ∧ cycleIdx i (v.val / H i) = g.val := by
  let a := H i; let b := lens i g.val; have ha : 0 < a := (geometry i).1.1
  have hb : 0 < b := (geometry i).2.1 g |>.1
  have q : (pack i g j y).val / H i = start i g.val + j % b := by
    change (y % a + a * (start i g.val + j % b)) / a = _
    rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), Nat.zero_add]
  exact
    ⟨by
      change (y % a + a * (start i g.val + j % b)) % a = y % a
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod], q, by
      rw [q]
      exact ((geometry i).2.1 g).2.2 ⟨j % b, Nat.mod_lt _ hb⟩⟩

private lemma packSurj (i : I) (v : V i) : ∃ (g : cyc i) (j y : ℕ), v = pack i g j y := by
  have h0 := (geometry i).1
  have h' : v.val / H i < perPts i :=
    (Nat.div_lt_iff_lt_mul h0.1).mpr (by rw [Nat.mul_comm, h0.2]; exact v.isLt)
  let k : Fin (perPts i) := ⟨v.val / H i, h'⟩; have a := (geometry i).2.2 k
  let g : cyc i := ⟨_, a.1⟩; refine ⟨g, k.val - start i g.val, v.val, ?_⟩; apply Fin.ext
  change
    v.val = v.val % H i + H i * (start i g.val + (k.val - start i g.val) % lens i g.val)
  have hj : k.val - start i g.val < lens i g.val := by
    have hl := a.2.1; have hh := a.2.2
    change k.val - start i (cycleIdx i k.val) < lens i (cycleIdx i k.val); omega
  rw [Nat.mod_eq_of_lt hj, Nat.add_sub_of_le a.2.1]; exact (Nat.mod_add_div ..).symm

private lemma packedStep (i : I) (g : cyc i) (j y : ℕ) :
    next i (pack i g j y).val = (pack i g (j + 1) (2 * y)).val := by
  have e := unpack i g j y
  change
    (2 * ((pack i g j y).val % H i)) % H i + H i * jump i ((pack i g j y).val / H i) = _
  unfold jump; rw [e.1, e.2.2, e.2.1]; dsimp only
  rw [Nat.add_sub_cancel_left, Nat.mul_mod_mod, Nat.mod_add_mod]; rfl

private def act (i : I) (v : V i) : V i :=
  Fin.ofNat (M i) (step i v.val)

private lemma ptStep (i : I) (g : cyc i) (j y : ℕ) :
    act i (pt i (pack i g j y)) = pt i (pack i g (j + 1) (2 * y)) := by
  apply Fin.ext
  change step i (forward i _) % M i = _
  rw [(certified i _ (pack i g j y).isLt).2.2.1, packedStep]
  exact Nat.mod_eq_of_lt (pt i _).isLt

private lemma run (i : I) (g : cyc i) (j y m : ℕ) :
    (act i)^[m] (pt i (pack i g j y)) = pt i (pack i g (j + m) (2 ^ m * y)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ptStep]
    rw [pow_succ, show 2 ^ m * 2 * y = 2 * (2 ^ m * y) by ring, Nat.add_assoc]

private lemma same (i : I) (g : cyc i) (j k y z : ℕ) :
    pt i (pack i g j y) = pt i (pack i g k z) ↔
      j % lens i g.val = k % lens i g.val ∧ y % H i = z % H i := by
  rw [(pointInj i).eq_iff]; constructor
  · intro e; have p := unpack i g j y; rw [e] at p; have q := unpack i g k z
    exact ⟨Nat.add_left_cancel (p.2.1.symm.trans q.2.1), p.1.symm.trans q.1⟩
  · rintro ⟨e, f⟩; apply Fin.ext
    change
      y % H i + H i * (start i g.val + j % lens i g.val) =
        z % H i + H i * (start i g.val + k % lens i g.val)
    rw [e, f]

private def tail (i : I) (y : ℕ) : ℕ :=
  ((List.range (h i + 1)).find? fun j => (2 ^ j * (y % H i)) % H i = 0).getD (h i)

private lemma nilFacts (i : I) (y : Fin (H i)) :
    (tail i y.val ≤ h i) ∧
      (∀ k : Fin (h i + 1), (2 ^ k.val * y.val) % H i = 0 ↔ tail i y.val ≤ k.val) ∧
        (∀ k p : Fin (h i + 1),
          0 < p.val →
            (2 ^ (k.val + p.val) * y.val) % H i = (2 ^ k.val * y.val) % H i →
              (2 ^ k.val * y.val) % H i = 0) :=
  by fin_cases i <;> revert y <;> decide +kernel

private lemma nilZero (i : I) (y k : ℕ) : (2 ^ k * y) % H i = 0 ↔ tail i y ≤ k := by
  have e : tail i (y % H i) = tail i y := by simp [tail]
  have h' := nilFacts i ⟨y % H i, Nat.mod_lt _ (geometry i).1.1⟩
  by_cases hk : k ≤ h i
  · have z := h'.2.1 ⟨k, by omega⟩; change ((2 ^ k * (y % H i)) % H i = 0 ↔ _) at z
    simpa only [Nat.mul_mod_mod, e] using z
  · have le : h i ≤ k := by omega
    have dvd : H i ∣ 2 ^ k * y := dvd_mul_of_dvd_left (pow_dvd_pow 2 le) y
    exact
      iff_of_true (Nat.mod_eq_zero_of_dvd dvd)
        (by have hh := h'.1; change tail i (y % H i) ≤ h i at hh; omega)

private lemma nilRepeat (i : I) (y k p : ℕ) (hp : 0 < p) :
    (2 ^ (k + p) * y) % H i = (2 ^ k * y) % H i ↔ tail i y ≤ k := by
  constructor
  · intro e; by_cases h : k + p ≥ h i
    · have z :=
        Nat.mod_eq_zero_of_dvd
          (dvd_mul_of_dvd_left (pow_dvd_pow 2 h : H i ∣ 2 ^ (k + p)) y)
      exact (nilZero ..).mp (e.symm.trans z)
    · have z :=
        (nilFacts i ⟨_, Nat.mod_lt y (geometry i).1.1⟩).2.2 ⟨k, by omega⟩ ⟨p, by omega⟩
          hp
      apply (nilZero ..).mp
      simpa only [Nat.mul_mod_mod] using z (by simpa only [Nat.mul_mod_mod] using e)
  · intro h; rw [(nilZero ..).mpr h, (nilZero ..).mpr (show tail i y ≤ k + p by omega)]

private lemma repeats (i : I) (g : cyc i) (j y k p : ℕ) (hp : 0 < p) :
    let v := pt i (pack i g j y)
    (act i)^[k + p] v = (act i)^[k] v ↔ tail i y ≤ k ∧ lens i g.val ∣ p := by
  dsimp only; rw [run, run, same, nilRepeat _ _ _ _ hp, ← Nat.add_assoc]
  have e : ((j + k + p) % lens i g.val = (j + k) % lens i g.val) ↔ lens i g.val ∣ p := by
    change (j + k + p) ≡ (j + k) [MOD lens i g.val] ↔ _; rw [← Nat.modEq_zero_iff_dvd]
    exact
      ⟨fun h => Nat.ModEq.add_left_cancel' (j + k) (by simpa using h), fun h => by
        simpa using h.add_left (j + k)⟩
  rw [e, and_comm]

private def coord8 (i : I) (x : V i) (j : Fin (n i)) : Fin 8 :=
  ⟨coord x.val j.val, Nat.mod_lt _ (by decide)⟩

private def tailChart (i : I) (k : V i) : ℕ :=
  tail i (k.val % H i)

private def perChart (i : I) (k : V i) : ℕ :=
  lens i (cycleIdx i (k.val / H i))

private lemma chartStats (i : I) (k : V i) :
    tailChart i k ≤ h i ∧
      0 < perChart i k ∧
        perChart i k ≤ period i ∧
          ∀ m p : ℕ,
            0 < p →
              ((act i)^[m + p] (pt i k) = (act i)^[m] (pt i k) ↔
                tailChart i k ≤ m ∧ perChart i k ∣ p) := by
  obtain ⟨g, j, y, rfl⟩ := packSurj i k; have e := unpack i g j y
  have tl : tailChart i (pack i g j y) = tail i y := by
    simp only [tailChart, e.1, tail, Nat.mod_mod]
  have pe : perChart i (pack i g j y) = lens i g.val := by rw [perChart, e.2.2]
  rw [tl, pe]
  have hnil : tail i (y % H i) ≤ h i := (nilFacts i ⟨_, Nat.mod_lt y (geometry i).1.1⟩).1
  have bounds : ∀ i : I, ∀ g : cyc i, lens i g.val ≤ period i := by decide +kernel
  exact
    ⟨by simpa only [tail, Nat.mod_mod] using hnil, (geometry i).2.1 g |>.1, bounds _ _,
      fun m p hp => repeats i g j y m p hp⟩

private def win (i : I) (k : ℕ) : Bool :=
  decide (tail i (k % H i) = h i ∧ lens i (cycleIdx i (k / H i)) = period i)

private def total (i : I) (s m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, if win i (s + k) then 1 else 0

private lemma totalAdd (i : I) (s m n : ℕ) :
    total i s (m + n) = total i s m + total i (s + m) n := by
  simp only [total, Finset.sum_range_add, Nat.add_assoc]

private lemma joinCount (i : I) (s m n v w a b z : ℕ)
    (hv : s + m = v) (hw : m + n = w) (hz : a + b = z)
    (l : total i s m = a) (r : total i v n = b) : total i s w = z := by
  rw [← hw, totalAdd, hv, l, r, hz]

private lemma cnt0x0n8 : total 0 0 8 = 2 := by decide +kernel

private lemma cnt1x0n64 : total 1 0 64 = 24 := by decide +kernel

private lemma cnt2x0n128 : total 2 0 128 = 0 := by decide +kernel

private lemma cnt2x128n128 : total 2 128 128 = 0 := by decide +kernel

private lemma cnt2x0n256 : total 2 0 256 = 0 :=
  joinCount 2 0 128 128 128 256 0 0 0 rfl rfl rfl cnt2x0n128 cnt2x128n128

private lemma cnt2x256n128 : total 2 256 128 = 56 := by decide +kernel

private lemma cnt2x384n128 : total 2 384 128 = 64 := by decide +kernel

private lemma cnt2x256n256 : total 2 256 256 = 120 :=
  joinCount 2 256 128 128 384 256 56 64 120 rfl rfl rfl cnt2x256n128 cnt2x384n128

private lemma cnt2x0n512 : total 2 0 512 = 120 :=
  joinCount 2 0 256 256 256 512 0 120 120 rfl rfl rfl cnt2x0n256 cnt2x256n256

private lemma cnt3x0n128 : total 3 0 128 = 0 := by decide +kernel

private lemma cnt3x128n128 : total 3 128 128 = 0 := by decide +kernel

private lemma cnt3x0n256 : total 3 0 256 = 0 :=
  joinCount 3 0 128 128 128 256 0 0 0 rfl rfl rfl cnt3x0n128 cnt3x128n128

private lemma cnt3x256n128 : total 3 256 128 = 64 := by decide +kernel

private lemma cnt3x384n128 : total 3 384 128 = 64 := by decide +kernel

private lemma cnt3x256n256 : total 3 256 256 = 128 :=
  joinCount 3 256 128 128 384 256 64 64 128 rfl rfl rfl cnt3x256n128 cnt3x384n128

private lemma cnt3x0n512 : total 3 0 512 = 128 :=
  joinCount 3 0 256 256 256 512 0 128 128 rfl rfl rfl cnt3x0n256 cnt3x256n256

private lemma cnt3x512n128 : total 3 512 128 = 64 := by decide +kernel

private lemma cnt3x640n128 : total 3 640 128 = 64 := by decide +kernel

private lemma cnt3x512n256 : total 3 512 256 = 128 :=
  joinCount 3 512 128 128 640 256 64 64 128 rfl rfl rfl cnt3x512n128 cnt3x640n128

private lemma cnt3x768n128 : total 3 768 128 = 64 := by decide +kernel

private lemma cnt3x896n128 : total 3 896 128 = 64 := by decide +kernel

private lemma cnt3x768n256 : total 3 768 256 = 128 :=
  joinCount 3 768 128 128 896 256 64 64 128 rfl rfl rfl cnt3x768n128 cnt3x896n128

private lemma cnt3x512n512 : total 3 512 512 = 256 :=
  joinCount 3 512 256 256 768 512 128 128 256 rfl rfl rfl cnt3x512n256 cnt3x768n256

private lemma cnt3x0n1024 : total 3 0 1024 = 384 :=
  joinCount 3 0 512 512 512 1024 128 256 384 rfl rfl rfl cnt3x0n512 cnt3x512n512

private lemma cnt3x1024n128 : total 3 1024 128 = 64 := by decide +kernel

private lemma cnt3x1152n128 : total 3 1152 128 = 64 := by decide +kernel

private lemma cnt3x1024n256 : total 3 1024 256 = 128 :=
  joinCount 3 1024 128 128 1152 256 64 64 128 rfl rfl rfl cnt3x1024n128 cnt3x1152n128

private lemma cnt3x1280n128 : total 3 1280 128 = 64 := by decide +kernel

private lemma cnt3x1408n128 : total 3 1408 128 = 64 := by decide +kernel

private lemma cnt3x1280n256 : total 3 1280 256 = 128 :=
  joinCount 3 1280 128 128 1408 256 64 64 128 rfl rfl rfl cnt3x1280n128 cnt3x1408n128

private lemma cnt3x1024n512 : total 3 1024 512 = 256 :=
  joinCount 3 1024 256 256 1280 512 128 128 256 rfl rfl rfl cnt3x1024n256 cnt3x1280n256

private lemma cnt3x1536n128 : total 3 1536 128 = 64 := by decide +kernel

private lemma cnt3x1664n128 : total 3 1664 128 = 64 := by decide +kernel

private lemma cnt3x1536n256 : total 3 1536 256 = 128 :=
  joinCount 3 1536 128 128 1664 256 64 64 128 rfl rfl rfl cnt3x1536n128 cnt3x1664n128

private lemma cnt3x1792n128 : total 3 1792 128 = 64 := by decide +kernel

private lemma cnt3x1920n128 : total 3 1920 128 = 64 := by decide +kernel

private lemma cnt3x1792n256 : total 3 1792 256 = 128 :=
  joinCount 3 1792 128 128 1920 256 64 64 128 rfl rfl rfl cnt3x1792n128 cnt3x1920n128

private lemma cnt3x1536n512 : total 3 1536 512 = 256 :=
  joinCount 3 1536 256 256 1792 512 128 128 256 rfl rfl rfl cnt3x1536n256 cnt3x1792n256

private lemma cnt3x1024n1024 : total 3 1024 1024 = 512 :=
  joinCount 3 1024 512 512 1536 1024 256 256 512 rfl rfl rfl cnt3x1024n512 cnt3x1536n512

private lemma cnt3x0n2048 : total 3 0 2048 = 896 :=
  joinCount 3 0 1024 1024 1024 2048 384 512 896 rfl rfl rfl cnt3x0n1024 cnt3x1024n1024

private lemma cnt3x2048n128 : total 3 2048 128 = 64 := by decide +kernel

private lemma cnt3x2176n128 : total 3 2176 128 = 64 := by decide +kernel

private lemma cnt3x2048n256 : total 3 2048 256 = 128 :=
  joinCount 3 2048 128 128 2176 256 64 64 128 rfl rfl rfl cnt3x2048n128 cnt3x2176n128

private lemma cnt3x2304n128 : total 3 2304 128 = 64 := by decide +kernel

private lemma cnt3x2432n128 : total 3 2432 128 = 64 := by decide +kernel

private lemma cnt3x2304n256 : total 3 2304 256 = 128 :=
  joinCount 3 2304 128 128 2432 256 64 64 128 rfl rfl rfl cnt3x2304n128 cnt3x2432n128

private lemma cnt3x2048n512 : total 3 2048 512 = 256 :=
  joinCount 3 2048 256 256 2304 512 128 128 256 rfl rfl rfl cnt3x2048n256 cnt3x2304n256

private lemma cnt3x2560n128 : total 3 2560 128 = 64 := by decide +kernel

private lemma cnt3x2688n128 : total 3 2688 128 = 64 := by decide +kernel

private lemma cnt3x2560n256 : total 3 2560 256 = 128 :=
  joinCount 3 2560 128 128 2688 256 64 64 128 rfl rfl rfl cnt3x2560n128 cnt3x2688n128

private lemma cnt3x2816n128 : total 3 2816 128 = 64 := by decide +kernel

private lemma cnt3x2944n128 : total 3 2944 128 = 64 := by decide +kernel

private lemma cnt3x2816n256 : total 3 2816 256 = 128 :=
  joinCount 3 2816 128 128 2944 256 64 64 128 rfl rfl rfl cnt3x2816n128 cnt3x2944n128

private lemma cnt3x2560n512 : total 3 2560 512 = 256 :=
  joinCount 3 2560 256 256 2816 512 128 128 256 rfl rfl rfl cnt3x2560n256 cnt3x2816n256

private lemma cnt3x2048n1024 : total 3 2048 1024 = 512 :=
  joinCount 3 2048 512 512 2560 1024 256 256 512 rfl rfl rfl cnt3x2048n512 cnt3x2560n512

private lemma cnt3x3072n128 : total 3 3072 128 = 64 := by decide +kernel

private lemma cnt3x3200n128 : total 3 3200 128 = 64 := by decide +kernel

private lemma cnt3x3072n256 : total 3 3072 256 = 128 :=
  joinCount 3 3072 128 128 3200 256 64 64 128 rfl rfl rfl cnt3x3072n128 cnt3x3200n128

private lemma cnt3x3328n128 : total 3 3328 128 = 64 := by decide +kernel

private lemma cnt3x3456n128 : total 3 3456 128 = 64 := by decide +kernel

private lemma cnt3x3328n256 : total 3 3328 256 = 128 :=
  joinCount 3 3328 128 128 3456 256 64 64 128 rfl rfl rfl cnt3x3328n128 cnt3x3456n128

private lemma cnt3x3072n512 : total 3 3072 512 = 256 :=
  joinCount 3 3072 256 256 3328 512 128 128 256 rfl rfl rfl cnt3x3072n256 cnt3x3328n256

private lemma cnt3x3584n128 : total 3 3584 128 = 64 := by decide +kernel

private lemma cnt3x3712n128 : total 3 3712 128 = 64 := by decide +kernel

private lemma cnt3x3584n256 : total 3 3584 256 = 128 :=
  joinCount 3 3584 128 128 3712 256 64 64 128 rfl rfl rfl cnt3x3584n128 cnt3x3712n128

private lemma cnt3x3840n128 : total 3 3840 128 = 64 := by decide +kernel

private lemma cnt3x3968n128 : total 3 3968 128 = 64 := by decide +kernel

private lemma cnt3x3840n256 : total 3 3840 256 = 128 :=
  joinCount 3 3840 128 128 3968 256 64 64 128 rfl rfl rfl cnt3x3840n128 cnt3x3968n128

private lemma cnt3x3584n512 : total 3 3584 512 = 256 :=
  joinCount 3 3584 256 256 3840 512 128 128 256 rfl rfl rfl cnt3x3584n256 cnt3x3840n256

private lemma cnt3x3072n1024 : total 3 3072 1024 = 512 :=
  joinCount 3 3072 512 512 3584 1024 256 256 512 rfl rfl rfl cnt3x3072n512 cnt3x3584n512

private lemma cnt3x2048n2048 : total 3 2048 2048 = 1024 :=
  joinCount 3 2048 1024 1024 3072 2048 512 512 1024 rfl rfl rfl cnt3x2048n1024 cnt3x3072n1024

private lemma cnt3x0n4096 : total 3 0 4096 = 1920 :=
  joinCount 3 0 2048 2048 2048 4096 896 1024 1920 rfl rfl rfl cnt3x0n2048 cnt3x2048n2048

private lemma cnt4x0n128 : total 4 0 128 = 0 := by decide +kernel

private lemma cnt4x128n128 : total 4 128 128 = 0 := by decide +kernel

private lemma cnt4x0n256 : total 4 0 256 = 0 :=
  joinCount 4 0 128 128 128 256 0 0 0 rfl rfl rfl cnt4x0n128 cnt4x128n128

private lemma cnt4x256n128 : total 4 256 128 = 0 := by decide +kernel

private lemma cnt4x384n128 : total 4 384 128 = 0 := by decide +kernel

private lemma cnt4x256n256 : total 4 256 256 = 0 :=
  joinCount 4 256 128 128 384 256 0 0 0 rfl rfl rfl cnt4x256n128 cnt4x384n128

private lemma cnt4x0n512 : total 4 0 512 = 0 :=
  joinCount 4 0 256 256 256 512 0 0 0 rfl rfl rfl cnt4x0n256 cnt4x256n256

private lemma cnt4x512n128 : total 4 512 128 = 0 := by decide +kernel

private lemma cnt4x640n128 : total 4 640 128 = 0 := by decide +kernel

private lemma cnt4x512n256 : total 4 512 256 = 0 :=
  joinCount 4 512 128 128 640 256 0 0 0 rfl rfl rfl cnt4x512n128 cnt4x640n128

private lemma cnt4x768n128 : total 4 768 128 = 0 := by decide +kernel

private lemma cnt4x896n128 : total 4 896 128 = 0 := by decide +kernel

private lemma cnt4x768n256 : total 4 768 256 = 0 :=
  joinCount 4 768 128 128 896 256 0 0 0 rfl rfl rfl cnt4x768n128 cnt4x896n128

private lemma cnt4x512n512 : total 4 512 512 = 0 :=
  joinCount 4 512 256 256 768 512 0 0 0 rfl rfl rfl cnt4x512n256 cnt4x768n256

private lemma cnt4x0n1024 : total 4 0 1024 = 0 :=
  joinCount 4 0 512 512 512 1024 0 0 0 rfl rfl rfl cnt4x0n512 cnt4x512n512

private lemma cnt4x1024n128 : total 4 1024 128 = 0 := by decide +kernel

private lemma cnt4x1152n128 : total 4 1152 128 = 0 := by decide +kernel

private lemma cnt4x1024n256 : total 4 1024 256 = 0 :=
  joinCount 4 1024 128 128 1152 256 0 0 0 rfl rfl rfl cnt4x1024n128 cnt4x1152n128

private lemma cnt4x1280n128 : total 4 1280 128 = 0 := by decide +kernel

private lemma cnt4x1408n128 : total 4 1408 128 = 0 := by decide +kernel

private lemma cnt4x1280n256 : total 4 1280 256 = 0 :=
  joinCount 4 1280 128 128 1408 256 0 0 0 rfl rfl rfl cnt4x1280n128 cnt4x1408n128

private lemma cnt4x1024n512 : total 4 1024 512 = 0 :=
  joinCount 4 1024 256 256 1280 512 0 0 0 rfl rfl rfl cnt4x1024n256 cnt4x1280n256

private lemma cnt4x1536n128 : total 4 1536 128 = 0 := by decide +kernel

private lemma cnt4x1664n128 : total 4 1664 128 = 0 := by decide +kernel

private lemma cnt4x1536n256 : total 4 1536 256 = 0 :=
  joinCount 4 1536 128 128 1664 256 0 0 0 rfl rfl rfl cnt4x1536n128 cnt4x1664n128

private lemma cnt4x1792n128 : total 4 1792 128 = 0 := by decide +kernel

private lemma cnt4x1920n128 : total 4 1920 128 = 0 := by decide +kernel

private lemma cnt4x1792n256 : total 4 1792 256 = 0 :=
  joinCount 4 1792 128 128 1920 256 0 0 0 rfl rfl rfl cnt4x1792n128 cnt4x1920n128

private lemma cnt4x1536n512 : total 4 1536 512 = 0 :=
  joinCount 4 1536 256 256 1792 512 0 0 0 rfl rfl rfl cnt4x1536n256 cnt4x1792n256

private lemma cnt4x1024n1024 : total 4 1024 1024 = 0 :=
  joinCount 4 1024 512 512 1536 1024 0 0 0 rfl rfl rfl cnt4x1024n512 cnt4x1536n512

private lemma cnt4x0n2048 : total 4 0 2048 = 0 :=
  joinCount 4 0 1024 1024 1024 2048 0 0 0 rfl rfl rfl cnt4x0n1024 cnt4x1024n1024

private lemma cnt4x2048n128 : total 4 2048 128 = 0 := by decide +kernel

private lemma cnt4x2176n128 : total 4 2176 128 = 0 := by decide +kernel

private lemma cnt4x2048n256 : total 4 2048 256 = 0 :=
  joinCount 4 2048 128 128 2176 256 0 0 0 rfl rfl rfl cnt4x2048n128 cnt4x2176n128

private lemma cnt4x2304n128 : total 4 2304 128 = 0 := by decide +kernel

private lemma cnt4x2432n128 : total 4 2432 128 = 0 := by decide +kernel

private lemma cnt4x2304n256 : total 4 2304 256 = 0 :=
  joinCount 4 2304 128 128 2432 256 0 0 0 rfl rfl rfl cnt4x2304n128 cnt4x2432n128

private lemma cnt4x2048n512 : total 4 2048 512 = 0 :=
  joinCount 4 2048 256 256 2304 512 0 0 0 rfl rfl rfl cnt4x2048n256 cnt4x2304n256

private lemma cnt4x2560n128 : total 4 2560 128 = 0 := by decide +kernel

private lemma cnt4x2688n128 : total 4 2688 128 = 0 := by decide +kernel

private lemma cnt4x2560n256 : total 4 2560 256 = 0 :=
  joinCount 4 2560 128 128 2688 256 0 0 0 rfl rfl rfl cnt4x2560n128 cnt4x2688n128

private lemma cnt4x2816n128 : total 4 2816 128 = 0 := by decide +kernel

private lemma cnt4x2944n128 : total 4 2944 128 = 0 := by decide +kernel

private lemma cnt4x2816n256 : total 4 2816 256 = 0 :=
  joinCount 4 2816 128 128 2944 256 0 0 0 rfl rfl rfl cnt4x2816n128 cnt4x2944n128

private lemma cnt4x2560n512 : total 4 2560 512 = 0 :=
  joinCount 4 2560 256 256 2816 512 0 0 0 rfl rfl rfl cnt4x2560n256 cnt4x2816n256

private lemma cnt4x2048n1024 : total 4 2048 1024 = 0 :=
  joinCount 4 2048 512 512 2560 1024 0 0 0 rfl rfl rfl cnt4x2048n512 cnt4x2560n512

private lemma cnt4x3072n128 : total 4 3072 128 = 0 := by decide +kernel

private lemma cnt4x3200n128 : total 4 3200 128 = 0 := by decide +kernel

private lemma cnt4x3072n256 : total 4 3072 256 = 0 :=
  joinCount 4 3072 128 128 3200 256 0 0 0 rfl rfl rfl cnt4x3072n128 cnt4x3200n128

private lemma cnt4x3328n128 : total 4 3328 128 = 0 := by decide +kernel

private lemma cnt4x3456n128 : total 4 3456 128 = 0 := by decide +kernel

private lemma cnt4x3328n256 : total 4 3328 256 = 0 :=
  joinCount 4 3328 128 128 3456 256 0 0 0 rfl rfl rfl cnt4x3328n128 cnt4x3456n128

private lemma cnt4x3072n512 : total 4 3072 512 = 0 :=
  joinCount 4 3072 256 256 3328 512 0 0 0 rfl rfl rfl cnt4x3072n256 cnt4x3328n256

private lemma cnt4x3584n128 : total 4 3584 128 = 0 := by decide +kernel

private lemma cnt4x3712n128 : total 4 3712 128 = 0 := by decide +kernel

private lemma cnt4x3584n256 : total 4 3584 256 = 0 :=
  joinCount 4 3584 128 128 3712 256 0 0 0 rfl rfl rfl cnt4x3584n128 cnt4x3712n128

private lemma cnt4x3840n128 : total 4 3840 128 = 0 := by decide +kernel

private lemma cnt4x3968n128 : total 4 3968 128 = 0 := by decide +kernel

private lemma cnt4x3840n256 : total 4 3840 256 = 0 :=
  joinCount 4 3840 128 128 3968 256 0 0 0 rfl rfl rfl cnt4x3840n128 cnt4x3968n128

private lemma cnt4x3584n512 : total 4 3584 512 = 0 :=
  joinCount 4 3584 256 256 3840 512 0 0 0 rfl rfl rfl cnt4x3584n256 cnt4x3840n256

private lemma cnt4x3072n1024 : total 4 3072 1024 = 0 :=
  joinCount 4 3072 512 512 3584 1024 0 0 0 rfl rfl rfl cnt4x3072n512 cnt4x3584n512

private lemma cnt4x2048n2048 : total 4 2048 2048 = 0 :=
  joinCount 4 2048 1024 1024 3072 2048 0 0 0 rfl rfl rfl cnt4x2048n1024 cnt4x3072n1024

private lemma cnt4x0n4096 : total 4 0 4096 = 0 :=
  joinCount 4 0 2048 2048 2048 4096 0 0 0 rfl rfl rfl cnt4x0n2048 cnt4x2048n2048

private lemma cnt4x4096n128 : total 4 4096 128 = 0 := by decide +kernel

private lemma cnt4x4224n128 : total 4 4224 128 = 0 := by decide +kernel

private lemma cnt4x4096n256 : total 4 4096 256 = 0 :=
  joinCount 4 4096 128 128 4224 256 0 0 0 rfl rfl rfl cnt4x4096n128 cnt4x4224n128

private lemma cnt4x4352n128 : total 4 4352 128 = 0 := by decide +kernel

private lemma cnt4x4480n128 : total 4 4480 128 = 0 := by decide +kernel

private lemma cnt4x4352n256 : total 4 4352 256 = 0 :=
  joinCount 4 4352 128 128 4480 256 0 0 0 rfl rfl rfl cnt4x4352n128 cnt4x4480n128

private lemma cnt4x4096n512 : total 4 4096 512 = 0 :=
  joinCount 4 4096 256 256 4352 512 0 0 0 rfl rfl rfl cnt4x4096n256 cnt4x4352n256

private lemma cnt4x4608n128 : total 4 4608 128 = 0 := by decide +kernel

private lemma cnt4x4736n128 : total 4 4736 128 = 0 := by decide +kernel

private lemma cnt4x4608n256 : total 4 4608 256 = 0 :=
  joinCount 4 4608 128 128 4736 256 0 0 0 rfl rfl rfl cnt4x4608n128 cnt4x4736n128

private lemma cnt4x4864n128 : total 4 4864 128 = 0 := by decide +kernel

private lemma cnt4x4992n128 : total 4 4992 128 = 0 := by decide +kernel

private lemma cnt4x4864n256 : total 4 4864 256 = 0 :=
  joinCount 4 4864 128 128 4992 256 0 0 0 rfl rfl rfl cnt4x4864n128 cnt4x4992n128

private lemma cnt4x4608n512 : total 4 4608 512 = 0 :=
  joinCount 4 4608 256 256 4864 512 0 0 0 rfl rfl rfl cnt4x4608n256 cnt4x4864n256

private lemma cnt4x4096n1024 : total 4 4096 1024 = 0 :=
  joinCount 4 4096 512 512 4608 1024 0 0 0 rfl rfl rfl cnt4x4096n512 cnt4x4608n512

private lemma cnt4x5120n128 : total 4 5120 128 = 0 := by decide +kernel

private lemma cnt4x5248n128 : total 4 5248 128 = 0 := by decide +kernel

private lemma cnt4x5120n256 : total 4 5120 256 = 0 :=
  joinCount 4 5120 128 128 5248 256 0 0 0 rfl rfl rfl cnt4x5120n128 cnt4x5248n128

private lemma cnt4x5376n128 : total 4 5376 128 = 0 := by decide +kernel

private lemma cnt4x5504n128 : total 4 5504 128 = 0 := by decide +kernel

private lemma cnt4x5376n256 : total 4 5376 256 = 0 :=
  joinCount 4 5376 128 128 5504 256 0 0 0 rfl rfl rfl cnt4x5376n128 cnt4x5504n128

private lemma cnt4x5120n512 : total 4 5120 512 = 0 :=
  joinCount 4 5120 256 256 5376 512 0 0 0 rfl rfl rfl cnt4x5120n256 cnt4x5376n256

private lemma cnt4x5632n128 : total 4 5632 128 = 0 := by decide +kernel

private lemma cnt4x5760n128 : total 4 5760 128 = 0 := by decide +kernel

private lemma cnt4x5632n256 : total 4 5632 256 = 0 :=
  joinCount 4 5632 128 128 5760 256 0 0 0 rfl rfl rfl cnt4x5632n128 cnt4x5760n128

private lemma cnt4x5888n128 : total 4 5888 128 = 0 := by decide +kernel

private lemma cnt4x6016n128 : total 4 6016 128 = 0 := by decide +kernel

private lemma cnt4x5888n256 : total 4 5888 256 = 0 :=
  joinCount 4 5888 128 128 6016 256 0 0 0 rfl rfl rfl cnt4x5888n128 cnt4x6016n128

private lemma cnt4x5632n512 : total 4 5632 512 = 0 :=
  joinCount 4 5632 256 256 5888 512 0 0 0 rfl rfl rfl cnt4x5632n256 cnt4x5888n256

private lemma cnt4x5120n1024 : total 4 5120 1024 = 0 :=
  joinCount 4 5120 512 512 5632 1024 0 0 0 rfl rfl rfl cnt4x5120n512 cnt4x5632n512

private lemma cnt4x4096n2048 : total 4 4096 2048 = 0 :=
  joinCount 4 4096 1024 1024 5120 2048 0 0 0 rfl rfl rfl cnt4x4096n1024 cnt4x5120n1024

private lemma cnt4x6144n128 : total 4 6144 128 = 0 := by decide +kernel

private lemma cnt4x6272n128 : total 4 6272 128 = 0 := by decide +kernel

private lemma cnt4x6144n256 : total 4 6144 256 = 0 :=
  joinCount 4 6144 128 128 6272 256 0 0 0 rfl rfl rfl cnt4x6144n128 cnt4x6272n128

private lemma cnt4x6400n128 : total 4 6400 128 = 0 := by decide +kernel

private lemma cnt4x6528n128 : total 4 6528 128 = 0 := by decide +kernel

private lemma cnt4x6400n256 : total 4 6400 256 = 0 :=
  joinCount 4 6400 128 128 6528 256 0 0 0 rfl rfl rfl cnt4x6400n128 cnt4x6528n128

private lemma cnt4x6144n512 : total 4 6144 512 = 0 :=
  joinCount 4 6144 256 256 6400 512 0 0 0 rfl rfl rfl cnt4x6144n256 cnt4x6400n256

private lemma cnt4x6656n128 : total 4 6656 128 = 0 := by decide +kernel

private lemma cnt4x6784n128 : total 4 6784 128 = 0 := by decide +kernel

private lemma cnt4x6656n256 : total 4 6656 256 = 0 :=
  joinCount 4 6656 128 128 6784 256 0 0 0 rfl rfl rfl cnt4x6656n128 cnt4x6784n128

private lemma cnt4x6912n128 : total 4 6912 128 = 0 := by decide +kernel

private lemma cnt4x7040n128 : total 4 7040 128 = 0 := by decide +kernel

private lemma cnt4x6912n256 : total 4 6912 256 = 0 :=
  joinCount 4 6912 128 128 7040 256 0 0 0 rfl rfl rfl cnt4x6912n128 cnt4x7040n128

private lemma cnt4x6656n512 : total 4 6656 512 = 0 :=
  joinCount 4 6656 256 256 6912 512 0 0 0 rfl rfl rfl cnt4x6656n256 cnt4x6912n256

private lemma cnt4x6144n1024 : total 4 6144 1024 = 0 :=
  joinCount 4 6144 512 512 6656 1024 0 0 0 rfl rfl rfl cnt4x6144n512 cnt4x6656n512

private lemma cnt4x7168n128 : total 4 7168 128 = 0 := by decide +kernel

private lemma cnt4x7296n128 : total 4 7296 128 = 0 := by decide +kernel

private lemma cnt4x7168n256 : total 4 7168 256 = 0 :=
  joinCount 4 7168 128 128 7296 256 0 0 0 rfl rfl rfl cnt4x7168n128 cnt4x7296n128

private lemma cnt4x7424n128 : total 4 7424 128 = 0 := by decide +kernel

private lemma cnt4x7552n128 : total 4 7552 128 = 0 := by decide +kernel

private lemma cnt4x7424n256 : total 4 7424 256 = 0 :=
  joinCount 4 7424 128 128 7552 256 0 0 0 rfl rfl rfl cnt4x7424n128 cnt4x7552n128

private lemma cnt4x7168n512 : total 4 7168 512 = 0 :=
  joinCount 4 7168 256 256 7424 512 0 0 0 rfl rfl rfl cnt4x7168n256 cnt4x7424n256

private lemma cnt4x7680n128 : total 4 7680 128 = 0 := by decide +kernel

private lemma cnt4x7808n128 : total 4 7808 128 = 0 := by decide +kernel

private lemma cnt4x7680n256 : total 4 7680 256 = 0 :=
  joinCount 4 7680 128 128 7808 256 0 0 0 rfl rfl rfl cnt4x7680n128 cnt4x7808n128

private lemma cnt4x7936n128 : total 4 7936 128 = 0 := by decide +kernel

private lemma cnt4x8064n128 : total 4 8064 128 = 0 := by decide +kernel

private lemma cnt4x7936n256 : total 4 7936 256 = 0 :=
  joinCount 4 7936 128 128 8064 256 0 0 0 rfl rfl rfl cnt4x7936n128 cnt4x8064n128

private lemma cnt4x7680n512 : total 4 7680 512 = 0 :=
  joinCount 4 7680 256 256 7936 512 0 0 0 rfl rfl rfl cnt4x7680n256 cnt4x7936n256

private lemma cnt4x7168n1024 : total 4 7168 1024 = 0 :=
  joinCount 4 7168 512 512 7680 1024 0 0 0 rfl rfl rfl cnt4x7168n512 cnt4x7680n512

private lemma cnt4x6144n2048 : total 4 6144 2048 = 0 :=
  joinCount 4 6144 1024 1024 7168 2048 0 0 0 rfl rfl rfl cnt4x6144n1024 cnt4x7168n1024

private lemma cnt4x4096n4096 : total 4 4096 4096 = 0 :=
  joinCount 4 4096 2048 2048 6144 4096 0 0 0 rfl rfl rfl cnt4x4096n2048 cnt4x6144n2048

private lemma cnt4x0n8192 : total 4 0 8192 = 0 :=
  joinCount 4 0 4096 4096 4096 8192 0 0 0 rfl rfl rfl cnt4x0n4096 cnt4x4096n4096

private lemma cnt4x8192n128 : total 4 8192 128 = 0 := by decide +kernel

private lemma cnt4x8320n128 : total 4 8320 128 = 0 := by decide +kernel

private lemma cnt4x8192n256 : total 4 8192 256 = 0 :=
  joinCount 4 8192 128 128 8320 256 0 0 0 rfl rfl rfl cnt4x8192n128 cnt4x8320n128

private lemma cnt4x8448n128 : total 4 8448 128 = 0 := by decide +kernel

private lemma cnt4x8576n128 : total 4 8576 128 = 0 := by decide +kernel

private lemma cnt4x8448n256 : total 4 8448 256 = 0 :=
  joinCount 4 8448 128 128 8576 256 0 0 0 rfl rfl rfl cnt4x8448n128 cnt4x8576n128

private lemma cnt4x8192n512 : total 4 8192 512 = 0 :=
  joinCount 4 8192 256 256 8448 512 0 0 0 rfl rfl rfl cnt4x8192n256 cnt4x8448n256

private lemma cnt4x8704n128 : total 4 8704 128 = 0 := by decide +kernel

private lemma cnt4x8832n128 : total 4 8832 128 = 0 := by decide +kernel

private lemma cnt4x8704n256 : total 4 8704 256 = 0 :=
  joinCount 4 8704 128 128 8832 256 0 0 0 rfl rfl rfl cnt4x8704n128 cnt4x8832n128

private lemma cnt4x8960n128 : total 4 8960 128 = 0 := by decide +kernel

private lemma cnt4x9088n128 : total 4 9088 128 = 0 := by decide +kernel

private lemma cnt4x8960n256 : total 4 8960 256 = 0 :=
  joinCount 4 8960 128 128 9088 256 0 0 0 rfl rfl rfl cnt4x8960n128 cnt4x9088n128

private lemma cnt4x8704n512 : total 4 8704 512 = 0 :=
  joinCount 4 8704 256 256 8960 512 0 0 0 rfl rfl rfl cnt4x8704n256 cnt4x8960n256

private lemma cnt4x8192n1024 : total 4 8192 1024 = 0 :=
  joinCount 4 8192 512 512 8704 1024 0 0 0 rfl rfl rfl cnt4x8192n512 cnt4x8704n512

private lemma cnt4x9216n128 : total 4 9216 128 = 0 := by decide +kernel

private lemma cnt4x9344n128 : total 4 9344 128 = 0 := by decide +kernel

private lemma cnt4x9216n256 : total 4 9216 256 = 0 :=
  joinCount 4 9216 128 128 9344 256 0 0 0 rfl rfl rfl cnt4x9216n128 cnt4x9344n128

private lemma cnt4x9472n128 : total 4 9472 128 = 0 := by decide +kernel

private lemma cnt4x9600n128 : total 4 9600 128 = 0 := by decide +kernel

private lemma cnt4x9472n256 : total 4 9472 256 = 0 :=
  joinCount 4 9472 128 128 9600 256 0 0 0 rfl rfl rfl cnt4x9472n128 cnt4x9600n128

private lemma cnt4x9216n512 : total 4 9216 512 = 0 :=
  joinCount 4 9216 256 256 9472 512 0 0 0 rfl rfl rfl cnt4x9216n256 cnt4x9472n256

private lemma cnt4x9728n128 : total 4 9728 128 = 0 := by decide +kernel

private lemma cnt4x9856n128 : total 4 9856 128 = 0 := by decide +kernel

private lemma cnt4x9728n256 : total 4 9728 256 = 0 :=
  joinCount 4 9728 128 128 9856 256 0 0 0 rfl rfl rfl cnt4x9728n128 cnt4x9856n128

private lemma cnt4x9984n128 : total 4 9984 128 = 0 := by decide +kernel

private lemma cnt4x10112n128 : total 4 10112 128 = 0 := by decide +kernel

private lemma cnt4x9984n256 : total 4 9984 256 = 0 :=
  joinCount 4 9984 128 128 10112 256 0 0 0 rfl rfl rfl cnt4x9984n128 cnt4x10112n128

private lemma cnt4x9728n512 : total 4 9728 512 = 0 :=
  joinCount 4 9728 256 256 9984 512 0 0 0 rfl rfl rfl cnt4x9728n256 cnt4x9984n256

private lemma cnt4x9216n1024 : total 4 9216 1024 = 0 :=
  joinCount 4 9216 512 512 9728 1024 0 0 0 rfl rfl rfl cnt4x9216n512 cnt4x9728n512

private lemma cnt4x8192n2048 : total 4 8192 2048 = 0 :=
  joinCount 4 8192 1024 1024 9216 2048 0 0 0 rfl rfl rfl cnt4x8192n1024 cnt4x9216n1024

private lemma cnt4x10240n128 : total 4 10240 128 = 0 := by decide +kernel

private lemma cnt4x10368n128 : total 4 10368 128 = 0 := by decide +kernel

private lemma cnt4x10240n256 : total 4 10240 256 = 0 :=
  joinCount 4 10240 128 128 10368 256 0 0 0 rfl rfl rfl cnt4x10240n128 cnt4x10368n128

private lemma cnt4x10496n128 : total 4 10496 128 = 0 := by decide +kernel

private lemma cnt4x10624n128 : total 4 10624 128 = 0 := by decide +kernel

private lemma cnt4x10496n256 : total 4 10496 256 = 0 :=
  joinCount 4 10496 128 128 10624 256 0 0 0 rfl rfl rfl cnt4x10496n128 cnt4x10624n128

private lemma cnt4x10240n512 : total 4 10240 512 = 0 :=
  joinCount 4 10240 256 256 10496 512 0 0 0 rfl rfl rfl cnt4x10240n256 cnt4x10496n256

private lemma cnt4x10752n128 : total 4 10752 128 = 0 := by decide +kernel

private lemma cnt4x10880n128 : total 4 10880 128 = 0 := by decide +kernel

private lemma cnt4x10752n256 : total 4 10752 256 = 0 :=
  joinCount 4 10752 128 128 10880 256 0 0 0 rfl rfl rfl cnt4x10752n128 cnt4x10880n128

private lemma cnt4x11008n128 : total 4 11008 128 = 0 := by decide +kernel

private lemma cnt4x11136n128 : total 4 11136 128 = 0 := by decide +kernel

private lemma cnt4x11008n256 : total 4 11008 256 = 0 :=
  joinCount 4 11008 128 128 11136 256 0 0 0 rfl rfl rfl cnt4x11008n128 cnt4x11136n128

private lemma cnt4x10752n512 : total 4 10752 512 = 0 :=
  joinCount 4 10752 256 256 11008 512 0 0 0 rfl rfl rfl cnt4x10752n256 cnt4x11008n256

private lemma cnt4x10240n1024 : total 4 10240 1024 = 0 :=
  joinCount 4 10240 512 512 10752 1024 0 0 0 rfl rfl rfl cnt4x10240n512 cnt4x10752n512

private lemma cnt4x11264n128 : total 4 11264 128 = 0 := by decide +kernel

private lemma cnt4x11392n128 : total 4 11392 128 = 0 := by decide +kernel

private lemma cnt4x11264n256 : total 4 11264 256 = 0 :=
  joinCount 4 11264 128 128 11392 256 0 0 0 rfl rfl rfl cnt4x11264n128 cnt4x11392n128

private lemma cnt4x11520n128 : total 4 11520 128 = 0 := by decide +kernel

private lemma cnt4x11648n128 : total 4 11648 128 = 0 := by decide +kernel

private lemma cnt4x11520n256 : total 4 11520 256 = 0 :=
  joinCount 4 11520 128 128 11648 256 0 0 0 rfl rfl rfl cnt4x11520n128 cnt4x11648n128

private lemma cnt4x11264n512 : total 4 11264 512 = 0 :=
  joinCount 4 11264 256 256 11520 512 0 0 0 rfl rfl rfl cnt4x11264n256 cnt4x11520n256

private lemma cnt4x11776n128 : total 4 11776 128 = 0 := by decide +kernel

private lemma cnt4x11904n128 : total 4 11904 128 = 0 := by decide +kernel

private lemma cnt4x11776n256 : total 4 11776 256 = 0 :=
  joinCount 4 11776 128 128 11904 256 0 0 0 rfl rfl rfl cnt4x11776n128 cnt4x11904n128

private lemma cnt4x12032n128 : total 4 12032 128 = 0 := by decide +kernel

private lemma cnt4x12160n128 : total 4 12160 128 = 0 := by decide +kernel

private lemma cnt4x12032n256 : total 4 12032 256 = 0 :=
  joinCount 4 12032 128 128 12160 256 0 0 0 rfl rfl rfl cnt4x12032n128 cnt4x12160n128

private lemma cnt4x11776n512 : total 4 11776 512 = 0 :=
  joinCount 4 11776 256 256 12032 512 0 0 0 rfl rfl rfl cnt4x11776n256 cnt4x12032n256

private lemma cnt4x11264n1024 : total 4 11264 1024 = 0 :=
  joinCount 4 11264 512 512 11776 1024 0 0 0 rfl rfl rfl cnt4x11264n512 cnt4x11776n512

private lemma cnt4x10240n2048 : total 4 10240 2048 = 0 :=
  joinCount 4 10240 1024 1024 11264 2048 0 0 0 rfl rfl rfl cnt4x10240n1024 cnt4x11264n1024

private lemma cnt4x8192n4096 : total 4 8192 4096 = 0 :=
  joinCount 4 8192 2048 2048 10240 4096 0 0 0 rfl rfl rfl cnt4x8192n2048 cnt4x10240n2048

private lemma cnt4x12288n128 : total 4 12288 128 = 0 := by decide +kernel

private lemma cnt4x12416n128 : total 4 12416 128 = 0 := by decide +kernel

private lemma cnt4x12288n256 : total 4 12288 256 = 0 :=
  joinCount 4 12288 128 128 12416 256 0 0 0 rfl rfl rfl cnt4x12288n128 cnt4x12416n128

private lemma cnt4x12544n128 : total 4 12544 128 = 0 := by decide +kernel

private lemma cnt4x12672n128 : total 4 12672 128 = 0 := by decide +kernel

private lemma cnt4x12544n256 : total 4 12544 256 = 0 :=
  joinCount 4 12544 128 128 12672 256 0 0 0 rfl rfl rfl cnt4x12544n128 cnt4x12672n128

private lemma cnt4x12288n512 : total 4 12288 512 = 0 :=
  joinCount 4 12288 256 256 12544 512 0 0 0 rfl rfl rfl cnt4x12288n256 cnt4x12544n256

private lemma cnt4x12800n128 : total 4 12800 128 = 0 := by decide +kernel

private lemma cnt4x12928n128 : total 4 12928 128 = 0 := by decide +kernel

private lemma cnt4x12800n256 : total 4 12800 256 = 0 :=
  joinCount 4 12800 128 128 12928 256 0 0 0 rfl rfl rfl cnt4x12800n128 cnt4x12928n128

private lemma cnt4x13056n128 : total 4 13056 128 = 0 := by decide +kernel

private lemma cnt4x13184n128 : total 4 13184 128 = 0 := by decide +kernel

private lemma cnt4x13056n256 : total 4 13056 256 = 0 :=
  joinCount 4 13056 128 128 13184 256 0 0 0 rfl rfl rfl cnt4x13056n128 cnt4x13184n128

private lemma cnt4x12800n512 : total 4 12800 512 = 0 :=
  joinCount 4 12800 256 256 13056 512 0 0 0 rfl rfl rfl cnt4x12800n256 cnt4x13056n256

private lemma cnt4x12288n1024 : total 4 12288 1024 = 0 :=
  joinCount 4 12288 512 512 12800 1024 0 0 0 rfl rfl rfl cnt4x12288n512 cnt4x12800n512

private lemma cnt4x13312n128 : total 4 13312 128 = 0 := by decide +kernel

private lemma cnt4x13440n128 : total 4 13440 128 = 0 := by decide +kernel

private lemma cnt4x13312n256 : total 4 13312 256 = 0 :=
  joinCount 4 13312 128 128 13440 256 0 0 0 rfl rfl rfl cnt4x13312n128 cnt4x13440n128

private lemma cnt4x13568n128 : total 4 13568 128 = 0 := by decide +kernel

private lemma cnt4x13696n128 : total 4 13696 128 = 0 := by decide +kernel

private lemma cnt4x13568n256 : total 4 13568 256 = 0 :=
  joinCount 4 13568 128 128 13696 256 0 0 0 rfl rfl rfl cnt4x13568n128 cnt4x13696n128

private lemma cnt4x13312n512 : total 4 13312 512 = 0 :=
  joinCount 4 13312 256 256 13568 512 0 0 0 rfl rfl rfl cnt4x13312n256 cnt4x13568n256

private lemma cnt4x13824n128 : total 4 13824 128 = 0 := by decide +kernel

private lemma cnt4x13952n128 : total 4 13952 128 = 0 := by decide +kernel

private lemma cnt4x13824n256 : total 4 13824 256 = 0 :=
  joinCount 4 13824 128 128 13952 256 0 0 0 rfl rfl rfl cnt4x13824n128 cnt4x13952n128

private lemma cnt4x14080n128 : total 4 14080 128 = 0 := by decide +kernel

private lemma cnt4x14208n128 : total 4 14208 128 = 0 := by decide +kernel

private lemma cnt4x14080n256 : total 4 14080 256 = 0 :=
  joinCount 4 14080 128 128 14208 256 0 0 0 rfl rfl rfl cnt4x14080n128 cnt4x14208n128

private lemma cnt4x13824n512 : total 4 13824 512 = 0 :=
  joinCount 4 13824 256 256 14080 512 0 0 0 rfl rfl rfl cnt4x13824n256 cnt4x14080n256

private lemma cnt4x13312n1024 : total 4 13312 1024 = 0 :=
  joinCount 4 13312 512 512 13824 1024 0 0 0 rfl rfl rfl cnt4x13312n512 cnt4x13824n512

private lemma cnt4x12288n2048 : total 4 12288 2048 = 0 :=
  joinCount 4 12288 1024 1024 13312 2048 0 0 0 rfl rfl rfl cnt4x12288n1024 cnt4x13312n1024

private lemma cnt4x14336n128 : total 4 14336 128 = 0 := by decide +kernel

private lemma cnt4x14464n128 : total 4 14464 128 = 0 := by decide +kernel

private lemma cnt4x14336n256 : total 4 14336 256 = 0 :=
  joinCount 4 14336 128 128 14464 256 0 0 0 rfl rfl rfl cnt4x14336n128 cnt4x14464n128

private lemma cnt4x14592n128 : total 4 14592 128 = 0 := by decide +kernel

private lemma cnt4x14720n128 : total 4 14720 128 = 0 := by decide +kernel

private lemma cnt4x14592n256 : total 4 14592 256 = 0 :=
  joinCount 4 14592 128 128 14720 256 0 0 0 rfl rfl rfl cnt4x14592n128 cnt4x14720n128

private lemma cnt4x14336n512 : total 4 14336 512 = 0 :=
  joinCount 4 14336 256 256 14592 512 0 0 0 rfl rfl rfl cnt4x14336n256 cnt4x14592n256

private lemma cnt4x14848n128 : total 4 14848 128 = 0 := by decide +kernel

private lemma cnt4x14976n128 : total 4 14976 128 = 0 := by decide +kernel

private lemma cnt4x14848n256 : total 4 14848 256 = 0 :=
  joinCount 4 14848 128 128 14976 256 0 0 0 rfl rfl rfl cnt4x14848n128 cnt4x14976n128

private lemma cnt4x15104n128 : total 4 15104 128 = 0 := by decide +kernel

private lemma cnt4x15232n128 : total 4 15232 128 = 0 := by decide +kernel

private lemma cnt4x15104n256 : total 4 15104 256 = 0 :=
  joinCount 4 15104 128 128 15232 256 0 0 0 rfl rfl rfl cnt4x15104n128 cnt4x15232n128

private lemma cnt4x14848n512 : total 4 14848 512 = 0 :=
  joinCount 4 14848 256 256 15104 512 0 0 0 rfl rfl rfl cnt4x14848n256 cnt4x15104n256

private lemma cnt4x14336n1024 : total 4 14336 1024 = 0 :=
  joinCount 4 14336 512 512 14848 1024 0 0 0 rfl rfl rfl cnt4x14336n512 cnt4x14848n512

private lemma cnt4x15360n128 : total 4 15360 128 = 0 := by decide +kernel

private lemma cnt4x15488n128 : total 4 15488 128 = 0 := by decide +kernel

private lemma cnt4x15360n256 : total 4 15360 256 = 0 :=
  joinCount 4 15360 128 128 15488 256 0 0 0 rfl rfl rfl cnt4x15360n128 cnt4x15488n128

private lemma cnt4x15616n128 : total 4 15616 128 = 0 := by decide +kernel

private lemma cnt4x15744n128 : total 4 15744 128 = 0 := by decide +kernel

private lemma cnt4x15616n256 : total 4 15616 256 = 0 :=
  joinCount 4 15616 128 128 15744 256 0 0 0 rfl rfl rfl cnt4x15616n128 cnt4x15744n128

private lemma cnt4x15360n512 : total 4 15360 512 = 0 :=
  joinCount 4 15360 256 256 15616 512 0 0 0 rfl rfl rfl cnt4x15360n256 cnt4x15616n256

private lemma cnt4x15872n128 : total 4 15872 128 = 0 := by decide +kernel

private lemma cnt4x16000n128 : total 4 16000 128 = 0 := by decide +kernel

private lemma cnt4x15872n256 : total 4 15872 256 = 0 :=
  joinCount 4 15872 128 128 16000 256 0 0 0 rfl rfl rfl cnt4x15872n128 cnt4x16000n128

private lemma cnt4x16128n128 : total 4 16128 128 = 0 := by decide +kernel

private lemma cnt4x16256n128 : total 4 16256 128 = 0 := by decide +kernel

private lemma cnt4x16128n256 : total 4 16128 256 = 0 :=
  joinCount 4 16128 128 128 16256 256 0 0 0 rfl rfl rfl cnt4x16128n128 cnt4x16256n128

private lemma cnt4x15872n512 : total 4 15872 512 = 0 :=
  joinCount 4 15872 256 256 16128 512 0 0 0 rfl rfl rfl cnt4x15872n256 cnt4x16128n256

private lemma cnt4x15360n1024 : total 4 15360 1024 = 0 :=
  joinCount 4 15360 512 512 15872 1024 0 0 0 rfl rfl rfl cnt4x15360n512 cnt4x15872n512

private lemma cnt4x14336n2048 : total 4 14336 2048 = 0 :=
  joinCount 4 14336 1024 1024 15360 2048 0 0 0 rfl rfl rfl cnt4x14336n1024 cnt4x15360n1024

private lemma cnt4x12288n4096 : total 4 12288 4096 = 0 :=
  joinCount 4 12288 2048 2048 14336 4096 0 0 0 rfl rfl rfl cnt4x12288n2048 cnt4x14336n2048

private lemma cnt4x8192n8192 : total 4 8192 8192 = 0 :=
  joinCount 4 8192 4096 4096 12288 8192 0 0 0 rfl rfl rfl cnt4x8192n4096 cnt4x12288n4096

private lemma cnt4x0n16384 : total 4 0 16384 = 0 :=
  joinCount 4 0 8192 8192 8192 16384 0 0 0 rfl rfl rfl cnt4x0n8192 cnt4x8192n8192

private lemma cnt4x16384n128 : total 4 16384 128 = 62 := by decide +kernel

private lemma cnt4x16512n128 : total 4 16512 128 = 64 := by decide +kernel

private lemma cnt4x16384n256 : total 4 16384 256 = 126 :=
  joinCount 4 16384 128 128 16512 256 62 64 126 rfl rfl rfl cnt4x16384n128 cnt4x16512n128

private lemma cnt4x16640n128 : total 4 16640 128 = 64 := by decide +kernel

private lemma cnt4x16768n128 : total 4 16768 128 = 64 := by decide +kernel

private lemma cnt4x16640n256 : total 4 16640 256 = 128 :=
  joinCount 4 16640 128 128 16768 256 64 64 128 rfl rfl rfl cnt4x16640n128 cnt4x16768n128

private lemma cnt4x16384n512 : total 4 16384 512 = 254 :=
  joinCount 4 16384 256 256 16640 512 126 128 254 rfl rfl rfl cnt4x16384n256 cnt4x16640n256

private lemma cnt4x16896n128 : total 4 16896 128 = 64 := by decide +kernel

private lemma cnt4x17024n128 : total 4 17024 128 = 64 := by decide +kernel

private lemma cnt4x16896n256 : total 4 16896 256 = 128 :=
  joinCount 4 16896 128 128 17024 256 64 64 128 rfl rfl rfl cnt4x16896n128 cnt4x17024n128

private lemma cnt4x17152n128 : total 4 17152 128 = 64 := by decide +kernel

private lemma cnt4x17280n128 : total 4 17280 128 = 64 := by decide +kernel

private lemma cnt4x17152n256 : total 4 17152 256 = 128 :=
  joinCount 4 17152 128 128 17280 256 64 64 128 rfl rfl rfl cnt4x17152n128 cnt4x17280n128

private lemma cnt4x16896n512 : total 4 16896 512 = 256 :=
  joinCount 4 16896 256 256 17152 512 128 128 256 rfl rfl rfl cnt4x16896n256 cnt4x17152n256

private lemma cnt4x16384n1024 : total 4 16384 1024 = 510 :=
  joinCount 4 16384 512 512 16896 1024 254 256 510 rfl rfl rfl cnt4x16384n512 cnt4x16896n512

private lemma cnt4x17408n128 : total 4 17408 128 = 64 := by decide +kernel

private lemma cnt4x17536n128 : total 4 17536 128 = 64 := by decide +kernel

private lemma cnt4x17408n256 : total 4 17408 256 = 128 :=
  joinCount 4 17408 128 128 17536 256 64 64 128 rfl rfl rfl cnt4x17408n128 cnt4x17536n128

private lemma cnt4x17664n128 : total 4 17664 128 = 64 := by decide +kernel

private lemma cnt4x17792n128 : total 4 17792 128 = 64 := by decide +kernel

private lemma cnt4x17664n256 : total 4 17664 256 = 128 :=
  joinCount 4 17664 128 128 17792 256 64 64 128 rfl rfl rfl cnt4x17664n128 cnt4x17792n128

private lemma cnt4x17408n512 : total 4 17408 512 = 256 :=
  joinCount 4 17408 256 256 17664 512 128 128 256 rfl rfl rfl cnt4x17408n256 cnt4x17664n256

private lemma cnt4x17920n128 : total 4 17920 128 = 64 := by decide +kernel

private lemma cnt4x18048n128 : total 4 18048 128 = 64 := by decide +kernel

private lemma cnt4x17920n256 : total 4 17920 256 = 128 :=
  joinCount 4 17920 128 128 18048 256 64 64 128 rfl rfl rfl cnt4x17920n128 cnt4x18048n128

private lemma cnt4x18176n128 : total 4 18176 128 = 64 := by decide +kernel

private lemma cnt4x18304n128 : total 4 18304 128 = 64 := by decide +kernel

private lemma cnt4x18176n256 : total 4 18176 256 = 128 :=
  joinCount 4 18176 128 128 18304 256 64 64 128 rfl rfl rfl cnt4x18176n128 cnt4x18304n128

private lemma cnt4x17920n512 : total 4 17920 512 = 256 :=
  joinCount 4 17920 256 256 18176 512 128 128 256 rfl rfl rfl cnt4x17920n256 cnt4x18176n256

private lemma cnt4x17408n1024 : total 4 17408 1024 = 512 :=
  joinCount 4 17408 512 512 17920 1024 256 256 512 rfl rfl rfl cnt4x17408n512 cnt4x17920n512

private lemma cnt4x16384n2048 : total 4 16384 2048 = 1022 :=
  joinCount 4 16384 1024 1024 17408 2048 510 512 1022 rfl rfl rfl cnt4x16384n1024 cnt4x17408n1024

private lemma cnt4x18432n128 : total 4 18432 128 = 64 := by decide +kernel

private lemma cnt4x18560n128 : total 4 18560 128 = 64 := by decide +kernel

private lemma cnt4x18432n256 : total 4 18432 256 = 128 :=
  joinCount 4 18432 128 128 18560 256 64 64 128 rfl rfl rfl cnt4x18432n128 cnt4x18560n128

private lemma cnt4x18688n128 : total 4 18688 128 = 64 := by decide +kernel

private lemma cnt4x18816n128 : total 4 18816 128 = 64 := by decide +kernel

private lemma cnt4x18688n256 : total 4 18688 256 = 128 :=
  joinCount 4 18688 128 128 18816 256 64 64 128 rfl rfl rfl cnt4x18688n128 cnt4x18816n128

private lemma cnt4x18432n512 : total 4 18432 512 = 256 :=
  joinCount 4 18432 256 256 18688 512 128 128 256 rfl rfl rfl cnt4x18432n256 cnt4x18688n256

private lemma cnt4x18944n128 : total 4 18944 128 = 64 := by decide +kernel

private lemma cnt4x19072n128 : total 4 19072 128 = 64 := by decide +kernel

private lemma cnt4x18944n256 : total 4 18944 256 = 128 :=
  joinCount 4 18944 128 128 19072 256 64 64 128 rfl rfl rfl cnt4x18944n128 cnt4x19072n128

private lemma cnt4x19200n128 : total 4 19200 128 = 64 := by decide +kernel

private lemma cnt4x19328n128 : total 4 19328 128 = 64 := by decide +kernel

private lemma cnt4x19200n256 : total 4 19200 256 = 128 :=
  joinCount 4 19200 128 128 19328 256 64 64 128 rfl rfl rfl cnt4x19200n128 cnt4x19328n128

private lemma cnt4x18944n512 : total 4 18944 512 = 256 :=
  joinCount 4 18944 256 256 19200 512 128 128 256 rfl rfl rfl cnt4x18944n256 cnt4x19200n256

private lemma cnt4x18432n1024 : total 4 18432 1024 = 512 :=
  joinCount 4 18432 512 512 18944 1024 256 256 512 rfl rfl rfl cnt4x18432n512 cnt4x18944n512

private lemma cnt4x19456n128 : total 4 19456 128 = 64 := by decide +kernel

private lemma cnt4x19584n128 : total 4 19584 128 = 64 := by decide +kernel

private lemma cnt4x19456n256 : total 4 19456 256 = 128 :=
  joinCount 4 19456 128 128 19584 256 64 64 128 rfl rfl rfl cnt4x19456n128 cnt4x19584n128

private lemma cnt4x19712n128 : total 4 19712 128 = 64 := by decide +kernel

private lemma cnt4x19840n128 : total 4 19840 128 = 64 := by decide +kernel

private lemma cnt4x19712n256 : total 4 19712 256 = 128 :=
  joinCount 4 19712 128 128 19840 256 64 64 128 rfl rfl rfl cnt4x19712n128 cnt4x19840n128

private lemma cnt4x19456n512 : total 4 19456 512 = 256 :=
  joinCount 4 19456 256 256 19712 512 128 128 256 rfl rfl rfl cnt4x19456n256 cnt4x19712n256

private lemma cnt4x19968n128 : total 4 19968 128 = 64 := by decide +kernel

private lemma cnt4x20096n128 : total 4 20096 128 = 64 := by decide +kernel

private lemma cnt4x19968n256 : total 4 19968 256 = 128 :=
  joinCount 4 19968 128 128 20096 256 64 64 128 rfl rfl rfl cnt4x19968n128 cnt4x20096n128

private lemma cnt4x20224n128 : total 4 20224 128 = 64 := by decide +kernel

private lemma cnt4x20352n128 : total 4 20352 128 = 64 := by decide +kernel

private lemma cnt4x20224n256 : total 4 20224 256 = 128 :=
  joinCount 4 20224 128 128 20352 256 64 64 128 rfl rfl rfl cnt4x20224n128 cnt4x20352n128

private lemma cnt4x19968n512 : total 4 19968 512 = 256 :=
  joinCount 4 19968 256 256 20224 512 128 128 256 rfl rfl rfl cnt4x19968n256 cnt4x20224n256

private lemma cnt4x19456n1024 : total 4 19456 1024 = 512 :=
  joinCount 4 19456 512 512 19968 1024 256 256 512 rfl rfl rfl cnt4x19456n512 cnt4x19968n512

private lemma cnt4x18432n2048 : total 4 18432 2048 = 1024 :=
  joinCount 4 18432 1024 1024 19456 2048 512 512 1024 rfl rfl rfl cnt4x18432n1024 cnt4x19456n1024

private lemma cnt4x16384n4096 : total 4 16384 4096 = 2046 :=
  joinCount 4 16384 2048 2048 18432 4096 1022 1024 2046 rfl rfl rfl cnt4x16384n2048 cnt4x18432n2048

private lemma cnt4x20480n128 : total 4 20480 128 = 64 := by decide +kernel

private lemma cnt4x20608n128 : total 4 20608 128 = 64 := by decide +kernel

private lemma cnt4x20480n256 : total 4 20480 256 = 128 :=
  joinCount 4 20480 128 128 20608 256 64 64 128 rfl rfl rfl cnt4x20480n128 cnt4x20608n128

private lemma cnt4x20736n128 : total 4 20736 128 = 64 := by decide +kernel

private lemma cnt4x20864n128 : total 4 20864 128 = 64 := by decide +kernel

private lemma cnt4x20736n256 : total 4 20736 256 = 128 :=
  joinCount 4 20736 128 128 20864 256 64 64 128 rfl rfl rfl cnt4x20736n128 cnt4x20864n128

private lemma cnt4x20480n512 : total 4 20480 512 = 256 :=
  joinCount 4 20480 256 256 20736 512 128 128 256 rfl rfl rfl cnt4x20480n256 cnt4x20736n256

private lemma cnt4x20992n128 : total 4 20992 128 = 64 := by decide +kernel

private lemma cnt4x21120n128 : total 4 21120 128 = 64 := by decide +kernel

private lemma cnt4x20992n256 : total 4 20992 256 = 128 :=
  joinCount 4 20992 128 128 21120 256 64 64 128 rfl rfl rfl cnt4x20992n128 cnt4x21120n128

private lemma cnt4x21248n128 : total 4 21248 128 = 64 := by decide +kernel

private lemma cnt4x21376n128 : total 4 21376 128 = 64 := by decide +kernel

private lemma cnt4x21248n256 : total 4 21248 256 = 128 :=
  joinCount 4 21248 128 128 21376 256 64 64 128 rfl rfl rfl cnt4x21248n128 cnt4x21376n128

private lemma cnt4x20992n512 : total 4 20992 512 = 256 :=
  joinCount 4 20992 256 256 21248 512 128 128 256 rfl rfl rfl cnt4x20992n256 cnt4x21248n256

private lemma cnt4x20480n1024 : total 4 20480 1024 = 512 :=
  joinCount 4 20480 512 512 20992 1024 256 256 512 rfl rfl rfl cnt4x20480n512 cnt4x20992n512

private lemma cnt4x21504n128 : total 4 21504 128 = 64 := by decide +kernel

private lemma cnt4x21632n128 : total 4 21632 128 = 64 := by decide +kernel

private lemma cnt4x21504n256 : total 4 21504 256 = 128 :=
  joinCount 4 21504 128 128 21632 256 64 64 128 rfl rfl rfl cnt4x21504n128 cnt4x21632n128

private lemma cnt4x21760n128 : total 4 21760 128 = 64 := by decide +kernel

private lemma cnt4x21888n128 : total 4 21888 128 = 64 := by decide +kernel

private lemma cnt4x21760n256 : total 4 21760 256 = 128 :=
  joinCount 4 21760 128 128 21888 256 64 64 128 rfl rfl rfl cnt4x21760n128 cnt4x21888n128

private lemma cnt4x21504n512 : total 4 21504 512 = 256 :=
  joinCount 4 21504 256 256 21760 512 128 128 256 rfl rfl rfl cnt4x21504n256 cnt4x21760n256

private lemma cnt4x22016n128 : total 4 22016 128 = 64 := by decide +kernel

private lemma cnt4x22144n128 : total 4 22144 128 = 64 := by decide +kernel

private lemma cnt4x22016n256 : total 4 22016 256 = 128 :=
  joinCount 4 22016 128 128 22144 256 64 64 128 rfl rfl rfl cnt4x22016n128 cnt4x22144n128

private lemma cnt4x22272n128 : total 4 22272 128 = 64 := by decide +kernel

private lemma cnt4x22400n128 : total 4 22400 128 = 64 := by decide +kernel

private lemma cnt4x22272n256 : total 4 22272 256 = 128 :=
  joinCount 4 22272 128 128 22400 256 64 64 128 rfl rfl rfl cnt4x22272n128 cnt4x22400n128

private lemma cnt4x22016n512 : total 4 22016 512 = 256 :=
  joinCount 4 22016 256 256 22272 512 128 128 256 rfl rfl rfl cnt4x22016n256 cnt4x22272n256

private lemma cnt4x21504n1024 : total 4 21504 1024 = 512 :=
  joinCount 4 21504 512 512 22016 1024 256 256 512 rfl rfl rfl cnt4x21504n512 cnt4x22016n512

private lemma cnt4x20480n2048 : total 4 20480 2048 = 1024 :=
  joinCount 4 20480 1024 1024 21504 2048 512 512 1024 rfl rfl rfl cnt4x20480n1024 cnt4x21504n1024

private lemma cnt4x22528n128 : total 4 22528 128 = 64 := by decide +kernel

private lemma cnt4x22656n128 : total 4 22656 128 = 64 := by decide +kernel

private lemma cnt4x22528n256 : total 4 22528 256 = 128 :=
  joinCount 4 22528 128 128 22656 256 64 64 128 rfl rfl rfl cnt4x22528n128 cnt4x22656n128

private lemma cnt4x22784n128 : total 4 22784 128 = 64 := by decide +kernel

private lemma cnt4x22912n128 : total 4 22912 128 = 64 := by decide +kernel

private lemma cnt4x22784n256 : total 4 22784 256 = 128 :=
  joinCount 4 22784 128 128 22912 256 64 64 128 rfl rfl rfl cnt4x22784n128 cnt4x22912n128

private lemma cnt4x22528n512 : total 4 22528 512 = 256 :=
  joinCount 4 22528 256 256 22784 512 128 128 256 rfl rfl rfl cnt4x22528n256 cnt4x22784n256

private lemma cnt4x23040n128 : total 4 23040 128 = 64 := by decide +kernel

private lemma cnt4x23168n128 : total 4 23168 128 = 64 := by decide +kernel

private lemma cnt4x23040n256 : total 4 23040 256 = 128 :=
  joinCount 4 23040 128 128 23168 256 64 64 128 rfl rfl rfl cnt4x23040n128 cnt4x23168n128

private lemma cnt4x23296n128 : total 4 23296 128 = 64 := by decide +kernel

private lemma cnt4x23424n128 : total 4 23424 128 = 64 := by decide +kernel

private lemma cnt4x23296n256 : total 4 23296 256 = 128 :=
  joinCount 4 23296 128 128 23424 256 64 64 128 rfl rfl rfl cnt4x23296n128 cnt4x23424n128

private lemma cnt4x23040n512 : total 4 23040 512 = 256 :=
  joinCount 4 23040 256 256 23296 512 128 128 256 rfl rfl rfl cnt4x23040n256 cnt4x23296n256

private lemma cnt4x22528n1024 : total 4 22528 1024 = 512 :=
  joinCount 4 22528 512 512 23040 1024 256 256 512 rfl rfl rfl cnt4x22528n512 cnt4x23040n512

private lemma cnt4x23552n128 : total 4 23552 128 = 64 := by decide +kernel

private lemma cnt4x23680n128 : total 4 23680 128 = 64 := by decide +kernel

private lemma cnt4x23552n256 : total 4 23552 256 = 128 :=
  joinCount 4 23552 128 128 23680 256 64 64 128 rfl rfl rfl cnt4x23552n128 cnt4x23680n128

private lemma cnt4x23808n128 : total 4 23808 128 = 64 := by decide +kernel

private lemma cnt4x23936n128 : total 4 23936 128 = 64 := by decide +kernel

private lemma cnt4x23808n256 : total 4 23808 256 = 128 :=
  joinCount 4 23808 128 128 23936 256 64 64 128 rfl rfl rfl cnt4x23808n128 cnt4x23936n128

private lemma cnt4x23552n512 : total 4 23552 512 = 256 :=
  joinCount 4 23552 256 256 23808 512 128 128 256 rfl rfl rfl cnt4x23552n256 cnt4x23808n256

private lemma cnt4x24064n128 : total 4 24064 128 = 64 := by decide +kernel

private lemma cnt4x24192n128 : total 4 24192 128 = 64 := by decide +kernel

private lemma cnt4x24064n256 : total 4 24064 256 = 128 :=
  joinCount 4 24064 128 128 24192 256 64 64 128 rfl rfl rfl cnt4x24064n128 cnt4x24192n128

private lemma cnt4x24320n128 : total 4 24320 128 = 64 := by decide +kernel

private lemma cnt4x24448n128 : total 4 24448 128 = 64 := by decide +kernel

private lemma cnt4x24320n256 : total 4 24320 256 = 128 :=
  joinCount 4 24320 128 128 24448 256 64 64 128 rfl rfl rfl cnt4x24320n128 cnt4x24448n128

private lemma cnt4x24064n512 : total 4 24064 512 = 256 :=
  joinCount 4 24064 256 256 24320 512 128 128 256 rfl rfl rfl cnt4x24064n256 cnt4x24320n256

private lemma cnt4x23552n1024 : total 4 23552 1024 = 512 :=
  joinCount 4 23552 512 512 24064 1024 256 256 512 rfl rfl rfl cnt4x23552n512 cnt4x24064n512

private lemma cnt4x22528n2048 : total 4 22528 2048 = 1024 :=
  joinCount 4 22528 1024 1024 23552 2048 512 512 1024 rfl rfl rfl cnt4x22528n1024 cnt4x23552n1024

private lemma cnt4x20480n4096 : total 4 20480 4096 = 2048 :=
  joinCount 4 20480 2048 2048 22528 4096 1024 1024 2048 rfl rfl rfl cnt4x20480n2048 cnt4x22528n2048

private lemma cnt4x16384n8192 : total 4 16384 8192 = 4094 :=
  joinCount 4 16384 4096 4096 20480 8192 2046 2048 4094 rfl rfl rfl cnt4x16384n4096 cnt4x20480n4096

private lemma cnt4x24576n128 : total 4 24576 128 = 64 := by decide +kernel

private lemma cnt4x24704n128 : total 4 24704 128 = 64 := by decide +kernel

private lemma cnt4x24576n256 : total 4 24576 256 = 128 :=
  joinCount 4 24576 128 128 24704 256 64 64 128 rfl rfl rfl cnt4x24576n128 cnt4x24704n128

private lemma cnt4x24832n128 : total 4 24832 128 = 64 := by decide +kernel

private lemma cnt4x24960n128 : total 4 24960 128 = 64 := by decide +kernel

private lemma cnt4x24832n256 : total 4 24832 256 = 128 :=
  joinCount 4 24832 128 128 24960 256 64 64 128 rfl rfl rfl cnt4x24832n128 cnt4x24960n128

private lemma cnt4x24576n512 : total 4 24576 512 = 256 :=
  joinCount 4 24576 256 256 24832 512 128 128 256 rfl rfl rfl cnt4x24576n256 cnt4x24832n256

private lemma cnt4x25088n128 : total 4 25088 128 = 64 := by decide +kernel

private lemma cnt4x25216n128 : total 4 25216 128 = 64 := by decide +kernel

private lemma cnt4x25088n256 : total 4 25088 256 = 128 :=
  joinCount 4 25088 128 128 25216 256 64 64 128 rfl rfl rfl cnt4x25088n128 cnt4x25216n128

private lemma cnt4x25344n128 : total 4 25344 128 = 64 := by decide +kernel

private lemma cnt4x25472n128 : total 4 25472 128 = 64 := by decide +kernel

private lemma cnt4x25344n256 : total 4 25344 256 = 128 :=
  joinCount 4 25344 128 128 25472 256 64 64 128 rfl rfl rfl cnt4x25344n128 cnt4x25472n128

private lemma cnt4x25088n512 : total 4 25088 512 = 256 :=
  joinCount 4 25088 256 256 25344 512 128 128 256 rfl rfl rfl cnt4x25088n256 cnt4x25344n256

private lemma cnt4x24576n1024 : total 4 24576 1024 = 512 :=
  joinCount 4 24576 512 512 25088 1024 256 256 512 rfl rfl rfl cnt4x24576n512 cnt4x25088n512

private lemma cnt4x25600n128 : total 4 25600 128 = 64 := by decide +kernel

private lemma cnt4x25728n128 : total 4 25728 128 = 64 := by decide +kernel

private lemma cnt4x25600n256 : total 4 25600 256 = 128 :=
  joinCount 4 25600 128 128 25728 256 64 64 128 rfl rfl rfl cnt4x25600n128 cnt4x25728n128

private lemma cnt4x25856n128 : total 4 25856 128 = 64 := by decide +kernel

private lemma cnt4x25984n128 : total 4 25984 128 = 64 := by decide +kernel

private lemma cnt4x25856n256 : total 4 25856 256 = 128 :=
  joinCount 4 25856 128 128 25984 256 64 64 128 rfl rfl rfl cnt4x25856n128 cnt4x25984n128

private lemma cnt4x25600n512 : total 4 25600 512 = 256 :=
  joinCount 4 25600 256 256 25856 512 128 128 256 rfl rfl rfl cnt4x25600n256 cnt4x25856n256

private lemma cnt4x26112n128 : total 4 26112 128 = 64 := by decide +kernel

private lemma cnt4x26240n128 : total 4 26240 128 = 64 := by decide +kernel

private lemma cnt4x26112n256 : total 4 26112 256 = 128 :=
  joinCount 4 26112 128 128 26240 256 64 64 128 rfl rfl rfl cnt4x26112n128 cnt4x26240n128

private lemma cnt4x26368n128 : total 4 26368 128 = 64 := by decide +kernel

private lemma cnt4x26496n128 : total 4 26496 128 = 64 := by decide +kernel

private lemma cnt4x26368n256 : total 4 26368 256 = 128 :=
  joinCount 4 26368 128 128 26496 256 64 64 128 rfl rfl rfl cnt4x26368n128 cnt4x26496n128

private lemma cnt4x26112n512 : total 4 26112 512 = 256 :=
  joinCount 4 26112 256 256 26368 512 128 128 256 rfl rfl rfl cnt4x26112n256 cnt4x26368n256

private lemma cnt4x25600n1024 : total 4 25600 1024 = 512 :=
  joinCount 4 25600 512 512 26112 1024 256 256 512 rfl rfl rfl cnt4x25600n512 cnt4x26112n512

private lemma cnt4x24576n2048 : total 4 24576 2048 = 1024 :=
  joinCount 4 24576 1024 1024 25600 2048 512 512 1024 rfl rfl rfl cnt4x24576n1024 cnt4x25600n1024

private lemma cnt4x26624n128 : total 4 26624 128 = 64 := by decide +kernel

private lemma cnt4x26752n128 : total 4 26752 128 = 64 := by decide +kernel

private lemma cnt4x26624n256 : total 4 26624 256 = 128 :=
  joinCount 4 26624 128 128 26752 256 64 64 128 rfl rfl rfl cnt4x26624n128 cnt4x26752n128

private lemma cnt4x26880n128 : total 4 26880 128 = 64 := by decide +kernel

private lemma cnt4x27008n128 : total 4 27008 128 = 64 := by decide +kernel

private lemma cnt4x26880n256 : total 4 26880 256 = 128 :=
  joinCount 4 26880 128 128 27008 256 64 64 128 rfl rfl rfl cnt4x26880n128 cnt4x27008n128

private lemma cnt4x26624n512 : total 4 26624 512 = 256 :=
  joinCount 4 26624 256 256 26880 512 128 128 256 rfl rfl rfl cnt4x26624n256 cnt4x26880n256

private lemma cnt4x27136n128 : total 4 27136 128 = 64 := by decide +kernel

private lemma cnt4x27264n128 : total 4 27264 128 = 64 := by decide +kernel

private lemma cnt4x27136n256 : total 4 27136 256 = 128 :=
  joinCount 4 27136 128 128 27264 256 64 64 128 rfl rfl rfl cnt4x27136n128 cnt4x27264n128

private lemma cnt4x27392n128 : total 4 27392 128 = 64 := by decide +kernel

private lemma cnt4x27520n128 : total 4 27520 128 = 64 := by decide +kernel

private lemma cnt4x27392n256 : total 4 27392 256 = 128 :=
  joinCount 4 27392 128 128 27520 256 64 64 128 rfl rfl rfl cnt4x27392n128 cnt4x27520n128

private lemma cnt4x27136n512 : total 4 27136 512 = 256 :=
  joinCount 4 27136 256 256 27392 512 128 128 256 rfl rfl rfl cnt4x27136n256 cnt4x27392n256

private lemma cnt4x26624n1024 : total 4 26624 1024 = 512 :=
  joinCount 4 26624 512 512 27136 1024 256 256 512 rfl rfl rfl cnt4x26624n512 cnt4x27136n512

private lemma cnt4x27648n128 : total 4 27648 128 = 64 := by decide +kernel

private lemma cnt4x27776n128 : total 4 27776 128 = 64 := by decide +kernel

private lemma cnt4x27648n256 : total 4 27648 256 = 128 :=
  joinCount 4 27648 128 128 27776 256 64 64 128 rfl rfl rfl cnt4x27648n128 cnt4x27776n128

private lemma cnt4x27904n128 : total 4 27904 128 = 64 := by decide +kernel

private lemma cnt4x28032n128 : total 4 28032 128 = 64 := by decide +kernel

private lemma cnt4x27904n256 : total 4 27904 256 = 128 :=
  joinCount 4 27904 128 128 28032 256 64 64 128 rfl rfl rfl cnt4x27904n128 cnt4x28032n128

private lemma cnt4x27648n512 : total 4 27648 512 = 256 :=
  joinCount 4 27648 256 256 27904 512 128 128 256 rfl rfl rfl cnt4x27648n256 cnt4x27904n256

private lemma cnt4x28160n128 : total 4 28160 128 = 64 := by decide +kernel

private lemma cnt4x28288n128 : total 4 28288 128 = 64 := by decide +kernel

private lemma cnt4x28160n256 : total 4 28160 256 = 128 :=
  joinCount 4 28160 128 128 28288 256 64 64 128 rfl rfl rfl cnt4x28160n128 cnt4x28288n128

private lemma cnt4x28416n128 : total 4 28416 128 = 64 := by decide +kernel

private lemma cnt4x28544n128 : total 4 28544 128 = 64 := by decide +kernel

private lemma cnt4x28416n256 : total 4 28416 256 = 128 :=
  joinCount 4 28416 128 128 28544 256 64 64 128 rfl rfl rfl cnt4x28416n128 cnt4x28544n128

private lemma cnt4x28160n512 : total 4 28160 512 = 256 :=
  joinCount 4 28160 256 256 28416 512 128 128 256 rfl rfl rfl cnt4x28160n256 cnt4x28416n256

private lemma cnt4x27648n1024 : total 4 27648 1024 = 512 :=
  joinCount 4 27648 512 512 28160 1024 256 256 512 rfl rfl rfl cnt4x27648n512 cnt4x28160n512

private lemma cnt4x26624n2048 : total 4 26624 2048 = 1024 :=
  joinCount 4 26624 1024 1024 27648 2048 512 512 1024 rfl rfl rfl cnt4x26624n1024 cnt4x27648n1024

private lemma cnt4x24576n4096 : total 4 24576 4096 = 2048 :=
  joinCount 4 24576 2048 2048 26624 4096 1024 1024 2048 rfl rfl rfl cnt4x24576n2048 cnt4x26624n2048

private lemma cnt4x28672n128 : total 4 28672 128 = 64 := by decide +kernel

private lemma cnt4x28800n128 : total 4 28800 128 = 64 := by decide +kernel

private lemma cnt4x28672n256 : total 4 28672 256 = 128 :=
  joinCount 4 28672 128 128 28800 256 64 64 128 rfl rfl rfl cnt4x28672n128 cnt4x28800n128

private lemma cnt4x28928n128 : total 4 28928 128 = 64 := by decide +kernel

private lemma cnt4x29056n128 : total 4 29056 128 = 64 := by decide +kernel

private lemma cnt4x28928n256 : total 4 28928 256 = 128 :=
  joinCount 4 28928 128 128 29056 256 64 64 128 rfl rfl rfl cnt4x28928n128 cnt4x29056n128

private lemma cnt4x28672n512 : total 4 28672 512 = 256 :=
  joinCount 4 28672 256 256 28928 512 128 128 256 rfl rfl rfl cnt4x28672n256 cnt4x28928n256

private lemma cnt4x29184n128 : total 4 29184 128 = 64 := by decide +kernel

private lemma cnt4x29312n128 : total 4 29312 128 = 64 := by decide +kernel

private lemma cnt4x29184n256 : total 4 29184 256 = 128 :=
  joinCount 4 29184 128 128 29312 256 64 64 128 rfl rfl rfl cnt4x29184n128 cnt4x29312n128

private lemma cnt4x29440n128 : total 4 29440 128 = 64 := by decide +kernel

private lemma cnt4x29568n128 : total 4 29568 128 = 64 := by decide +kernel

private lemma cnt4x29440n256 : total 4 29440 256 = 128 :=
  joinCount 4 29440 128 128 29568 256 64 64 128 rfl rfl rfl cnt4x29440n128 cnt4x29568n128

private lemma cnt4x29184n512 : total 4 29184 512 = 256 :=
  joinCount 4 29184 256 256 29440 512 128 128 256 rfl rfl rfl cnt4x29184n256 cnt4x29440n256

private lemma cnt4x28672n1024 : total 4 28672 1024 = 512 :=
  joinCount 4 28672 512 512 29184 1024 256 256 512 rfl rfl rfl cnt4x28672n512 cnt4x29184n512

private lemma cnt4x29696n128 : total 4 29696 128 = 64 := by decide +kernel

private lemma cnt4x29824n128 : total 4 29824 128 = 64 := by decide +kernel

private lemma cnt4x29696n256 : total 4 29696 256 = 128 :=
  joinCount 4 29696 128 128 29824 256 64 64 128 rfl rfl rfl cnt4x29696n128 cnt4x29824n128

private lemma cnt4x29952n128 : total 4 29952 128 = 64 := by decide +kernel

private lemma cnt4x30080n128 : total 4 30080 128 = 64 := by decide +kernel

private lemma cnt4x29952n256 : total 4 29952 256 = 128 :=
  joinCount 4 29952 128 128 30080 256 64 64 128 rfl rfl rfl cnt4x29952n128 cnt4x30080n128

private lemma cnt4x29696n512 : total 4 29696 512 = 256 :=
  joinCount 4 29696 256 256 29952 512 128 128 256 rfl rfl rfl cnt4x29696n256 cnt4x29952n256

private lemma cnt4x30208n128 : total 4 30208 128 = 64 := by decide +kernel

private lemma cnt4x30336n128 : total 4 30336 128 = 64 := by decide +kernel

private lemma cnt4x30208n256 : total 4 30208 256 = 128 :=
  joinCount 4 30208 128 128 30336 256 64 64 128 rfl rfl rfl cnt4x30208n128 cnt4x30336n128

private lemma cnt4x30464n128 : total 4 30464 128 = 64 := by decide +kernel

private lemma cnt4x30592n128 : total 4 30592 128 = 64 := by decide +kernel

private lemma cnt4x30464n256 : total 4 30464 256 = 128 :=
  joinCount 4 30464 128 128 30592 256 64 64 128 rfl rfl rfl cnt4x30464n128 cnt4x30592n128

private lemma cnt4x30208n512 : total 4 30208 512 = 256 :=
  joinCount 4 30208 256 256 30464 512 128 128 256 rfl rfl rfl cnt4x30208n256 cnt4x30464n256

private lemma cnt4x29696n1024 : total 4 29696 1024 = 512 :=
  joinCount 4 29696 512 512 30208 1024 256 256 512 rfl rfl rfl cnt4x29696n512 cnt4x30208n512

private lemma cnt4x28672n2048 : total 4 28672 2048 = 1024 :=
  joinCount 4 28672 1024 1024 29696 2048 512 512 1024 rfl rfl rfl cnt4x28672n1024 cnt4x29696n1024

private lemma cnt4x30720n128 : total 4 30720 128 = 64 := by decide +kernel

private lemma cnt4x30848n128 : total 4 30848 128 = 64 := by decide +kernel

private lemma cnt4x30720n256 : total 4 30720 256 = 128 :=
  joinCount 4 30720 128 128 30848 256 64 64 128 rfl rfl rfl cnt4x30720n128 cnt4x30848n128

private lemma cnt4x30976n128 : total 4 30976 128 = 64 := by decide +kernel

private lemma cnt4x31104n128 : total 4 31104 128 = 64 := by decide +kernel

private lemma cnt4x30976n256 : total 4 30976 256 = 128 :=
  joinCount 4 30976 128 128 31104 256 64 64 128 rfl rfl rfl cnt4x30976n128 cnt4x31104n128

private lemma cnt4x30720n512 : total 4 30720 512 = 256 :=
  joinCount 4 30720 256 256 30976 512 128 128 256 rfl rfl rfl cnt4x30720n256 cnt4x30976n256

private lemma cnt4x31232n128 : total 4 31232 128 = 64 := by decide +kernel

private lemma cnt4x31360n128 : total 4 31360 128 = 64 := by decide +kernel

private lemma cnt4x31232n256 : total 4 31232 256 = 128 :=
  joinCount 4 31232 128 128 31360 256 64 64 128 rfl rfl rfl cnt4x31232n128 cnt4x31360n128

private lemma cnt4x31488n128 : total 4 31488 128 = 64 := by decide +kernel

private lemma cnt4x31616n128 : total 4 31616 128 = 64 := by decide +kernel

private lemma cnt4x31488n256 : total 4 31488 256 = 128 :=
  joinCount 4 31488 128 128 31616 256 64 64 128 rfl rfl rfl cnt4x31488n128 cnt4x31616n128

private lemma cnt4x31232n512 : total 4 31232 512 = 256 :=
  joinCount 4 31232 256 256 31488 512 128 128 256 rfl rfl rfl cnt4x31232n256 cnt4x31488n256

private lemma cnt4x30720n1024 : total 4 30720 1024 = 512 :=
  joinCount 4 30720 512 512 31232 1024 256 256 512 rfl rfl rfl cnt4x30720n512 cnt4x31232n512

private lemma cnt4x31744n128 : total 4 31744 128 = 64 := by decide +kernel

private lemma cnt4x31872n128 : total 4 31872 128 = 64 := by decide +kernel

private lemma cnt4x31744n256 : total 4 31744 256 = 128 :=
  joinCount 4 31744 128 128 31872 256 64 64 128 rfl rfl rfl cnt4x31744n128 cnt4x31872n128

private lemma cnt4x32000n128 : total 4 32000 128 = 64 := by decide +kernel

private lemma cnt4x32128n128 : total 4 32128 128 = 64 := by decide +kernel

private lemma cnt4x32000n256 : total 4 32000 256 = 128 :=
  joinCount 4 32000 128 128 32128 256 64 64 128 rfl rfl rfl cnt4x32000n128 cnt4x32128n128

private lemma cnt4x31744n512 : total 4 31744 512 = 256 :=
  joinCount 4 31744 256 256 32000 512 128 128 256 rfl rfl rfl cnt4x31744n256 cnt4x32000n256

private lemma cnt4x32256n128 : total 4 32256 128 = 64 := by decide +kernel

private lemma cnt4x32384n128 : total 4 32384 128 = 64 := by decide +kernel

private lemma cnt4x32256n256 : total 4 32256 256 = 128 :=
  joinCount 4 32256 128 128 32384 256 64 64 128 rfl rfl rfl cnt4x32256n128 cnt4x32384n128

private lemma cnt4x32512n128 : total 4 32512 128 = 64 := by decide +kernel

private lemma cnt4x32640n128 : total 4 32640 128 = 64 := by decide +kernel

private lemma cnt4x32512n256 : total 4 32512 256 = 128 :=
  joinCount 4 32512 128 128 32640 256 64 64 128 rfl rfl rfl cnt4x32512n128 cnt4x32640n128

private lemma cnt4x32256n512 : total 4 32256 512 = 256 :=
  joinCount 4 32256 256 256 32512 512 128 128 256 rfl rfl rfl cnt4x32256n256 cnt4x32512n256

private lemma cnt4x31744n1024 : total 4 31744 1024 = 512 :=
  joinCount 4 31744 512 512 32256 1024 256 256 512 rfl rfl rfl cnt4x31744n512 cnt4x32256n512

private lemma cnt4x30720n2048 : total 4 30720 2048 = 1024 :=
  joinCount 4 30720 1024 1024 31744 2048 512 512 1024 rfl rfl rfl cnt4x30720n1024 cnt4x31744n1024

private lemma cnt4x28672n4096 : total 4 28672 4096 = 2048 :=
  joinCount 4 28672 2048 2048 30720 4096 1024 1024 2048 rfl rfl rfl cnt4x28672n2048 cnt4x30720n2048

private lemma cnt4x24576n8192 : total 4 24576 8192 = 4096 :=
  joinCount 4 24576 4096 4096 28672 8192 2048 2048 4096 rfl rfl rfl cnt4x24576n4096 cnt4x28672n4096

private lemma cnt4x16384n16384 : total 4 16384 16384 = 8190 :=
  joinCount 4 16384 8192 8192 24576 16384 4094 4096 8190 rfl rfl rfl cnt4x16384n8192 cnt4x24576n8192

private lemma cnt4x0n32768 : total 4 0 32768 = 8190 :=
  joinCount 4 0 16384 16384 16384 32768 0 8190 8190 rfl rfl rfl cnt4x0n16384 cnt4x16384n16384

private lemma winners (i : I) :
    (univ.filter (fun k : V i => win i k.val)).card = jointCount i := by
  have h : total i 0 (M i) = jointCount i := by
    fin_cases i
    · exact cnt0x0n8
    · exact cnt1x0n64
    · exact cnt2x0n512
    · exact cnt3x0n4096
    · exact cnt4x0n32768
  rw [← h, Finset.card_filter, total]; simp only [Nat.zero_add]
  exact Fin.sum_univ_eq_sum_range (fun k => if win i k then 1 else 0) (M i)

private def proj3 (i : I) (x : V i) (j : Fin (d i)) : ZMod 2 :=
  if x.val.testBit j.val then 1 else 0

private def matB (i : I) : Matrix (Fin (d i)) (Fin (d i)) (ZMod 2) := fun r c =>
  if (basis i c.val).testBit r.val then 1 else 0

private def matInv (i : I) : Matrix (Fin (d i)) (Fin (d i)) (ZMod 2) := fun r c =>
  if (inv i c.val).testBit r.val then 1 else 0

private def checkB (i : I) (r c : Fin (d i)) : Prop :=
  (matB i * matInv i) r c = (1 : Matrix (Fin (d i)) (Fin (d i)) (ZMod 2)) r c ∧
    (matInv i * matB i) r c = (1 : Matrix (Fin (d i)) (Fin (d i)) (ZMod 2)) r c

private instance instCarlitzMatrixCert (i : I) (r c : Fin (d i)) :
    Decidable (checkB i r c) := by unfold checkB; infer_instance

private lemma goodMatrix0 : ∀ r c : Fin (d 0), checkB 0 r c := by decide +kernel

private lemma goodMatrix1 : ∀ r c : Fin (d 1), checkB 1 r c := by decide +kernel

private lemma goodMatrix2 : ∀ r c : Fin (d 2), checkB 2 r c := by decide +kernel

private lemma goodMatrix3 : ∀ r c : Fin (d 3), checkB 3 r c := by decide +kernel

private lemma goodMatrix4 : ∀ r c : Fin (d 4), checkB 4 r c := by decide +kernel

private lemma basisInv (i : I) : matB i * matInv i = 1 ∧ matInv i * matB i = 1 := by
  have z : ∀ r c : Fin (d i), checkB i r c := by
    fin_cases i
    · exact goodMatrix0
    · exact goodMatrix1
    · exact goodMatrix2
    · exact goodMatrix3
    · exact goodMatrix4
  exact ⟨Matrix.ext fun r c => (z r c).1, Matrix.ext fun r c => (z r c).2⟩

private noncomputable def cpoly (i : I) : (ZMod 2)[X] :=
  (Polynomial.X ^ 3 + Polynomial.X + 1) ^ (n i) - 1

private lemma cp0 (j : Fin (d 0)) :
    (cpoly 0).coeff j.val = (if (rel 0).testBit j.val then 1 else 0) := by
  have hz : (2 : (ZMod 2)[X]) = 0 := by exact CharP.cast_eq_zero _ 2
  have eq : cpoly 0 = X ^ 3 + X := by
    change (X ^ 3 + X + 1) ^ 1 - 1 = _
    linear_combination (0) * hz
  rw [eq]; change Fin 3 at j
  fin_cases j <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, rel] <;>
    decide

private lemma cp1 (j : Fin (d 1)) :
    (cpoly 1).coeff j.val = (if (rel 1).testBit j.val then 1 else 0) := by
  have hz : (2 : (ZMod 2)[X]) = 0 := by exact CharP.cast_eq_zero _ 2
  have eq : cpoly 1 = X ^ 6 + X ^ 2 := by
    change (X ^ 3 + X + 1) ^ 2 - 1 = _
    linear_combination (X ^ 4 + X ^ 3 + X) * hz
  rw [eq]; change Fin 6 at j
  fin_cases j <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, rel] <;>
    decide

private lemma cp2 (j : Fin (d 2)) :
    (cpoly 2).coeff j.val = (if (rel 2).testBit j.val then 1 else 0) := by
  have hz : (2 : (ZMod 2)[X]) = 0 := by exact CharP.cast_eq_zero _ 2
  have eq : cpoly 2 = X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2 + X := by
    change (X ^ 3 + X + 1) ^ 3 - 1 = _
    linear_combination (X ^ 7 + X ^ 6 + X ^ 5 + 3 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X) * hz
  rw [eq]; change Fin 9 at j
  fin_cases j <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, rel] <;>
    decide

private lemma cp3 (j : Fin (d 3)) :
    (cpoly 3).coeff j.val = (if (rel 3).testBit j.val then 1 else 0) := by
  have hz : (2 : (ZMod 2)[X]) = 0 := by exact CharP.cast_eq_zero _ 2
  have eq : cpoly 3 = X ^ 12 + X ^ 4 := by
    change (X ^ 3 + X + 1) ^ 4 - 1 = _
    linear_combination
      (2 * X ^ 10 + 2 * X ^ 9 + 3 * X ^ 8 + 6 * X ^ 7 + 5 * X ^ 6 + 6 * X ^ 5 +
                6 * X ^ 4 +
              4 * X ^ 3 +
            3 * X ^ 2 +
          2 * X) *
        hz
  rw [eq]; change Fin 12 at j
  fin_cases j <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, rel] <;>
    decide

private lemma cp4 (j : Fin (d 4)) :
    (cpoly 4).coeff j.val = (if (rel 4).testBit j.val then 1 else 0) := by
  have hz : (2 : (ZMod 2)[X]) = 0 := by exact CharP.cast_eq_zero _ 2
  have eq : cpoly 4 = X ^ 15 + X ^ 13 + X ^ 12 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + X := by
    change (X ^ 3 + X + 1) ^ 5 - 1 = _
    linear_combination
      (2 * X ^ 13 + 2 * X ^ 12 + 5 * X ^ 11 + 10 * X ^ 10 + 10 * X ^ 9 + 15 * X ^ 8 +
                      17 * X ^ 7 +
                    15 * X ^ 6 +
                  15 * X ^ 5 +
                12 * X ^ 4 +
              7 * X ^ 3 +
            5 * X ^ 2 +
          2 * X) *
        hz
  rw [eq]; change Fin 15 at j
  fin_cases j <;>
      norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, rel] <;>
    decide

private lemma cpBits (i : I) :
    ∀ j : Fin (d i), (cpoly i).coeff j.val = (if (rel i).testBit j.val then 1 else 0) := by
  fin_cases i
  · exact cp0
  · exact cp1
  · exact cp2
  · exact cp3
  · exact cp4

private def generator (i : I) : V i :=
  Fin.ofNat (M i) (seed i)

private lemma basisFacts (i : I) :
    (∀ j : Fin (d i),
        basis i j.val < M i ∧ ((act i)^[j.val] (generator i)).val = basis i j.val) ∧
      (∀ r : Fin (d i),
        proj3 i ((act i)^[d i] (generator i)) r =
          ∑ j : Fin (d i), matB i r j * (if (rel i).testBit j.val then 1 else 0)) :=
  by fin_cases i <;> decide +kernel

private lemma evalInj {K : Type*} [Field K] (t : K) (hz : (2 : K) = 0)
    (ht : t ^ 3 = t + 1) : Function.Injective (fun a : Fin 8 => eval t a.val) := by
  have nz (a : Fin 8) (ha : a ≠ 0) : eval t a.val ≠ 0 := by
    fin_cases a
    · exact False.elim (ha rfl)
    · apply left_ne_zero_of_mul_eq_one (b := eval t 1); norm_num [eval, Fin.ofNat]
    · apply left_ne_zero_of_mul_eq_one (b := eval t 5); norm_num [eval, Fin.ofNat]
      linear_combination (1) * ht + (t) * hz
    · apply left_ne_zero_of_mul_eq_one (b := eval t 6); norm_num [eval, Fin.ofNat]
      linear_combination (1) * ht + (t ^ 2 + t) * hz
    · apply left_ne_zero_of_mul_eq_one (b := eval t 7); norm_num [eval, Fin.ofNat]
      linear_combination (t + 1) * ht + (t ^ 2 + t) * hz
    · apply left_ne_zero_of_mul_eq_one (b := eval t 2); norm_num [eval, Fin.ofNat]
      linear_combination (1) * ht + (t) * hz
    · apply left_ne_zero_of_mul_eq_one (b := eval t 3); norm_num [eval, Fin.ofNat]
      linear_combination (1) * ht + (t ^ 2 + t) * hz
    · apply left_ne_zero_of_mul_eq_one (b := eval t 4); norm_num [eval, Fin.ofNat]
      linear_combination (t + 1) * ht + (t ^ 2 + t) * hz
  intro a b h
  have z : ∀ a b : Fin 8, (a.val ^^^ b.val) < 8 ∧ ((a.val ^^^ b.val) = 0 ↔ a = b) := by
    decide +kernel
  have q := arithmetic t hz ht; by_contra ne; let w : Fin 8 := ⟨_, (z a b).1⟩
  have non : w ≠ 0 := fun h0 => ne ((z a b).2.mp (congrArg Fin.val h0)); apply nz w non
  change eval t (a.val ^^^ b.val) = 0; change eval t a.val = eval t b.val at h
  rw [q.1 a b, h]; linear_combination (eval t b.val) * hz

private def values {K : Type*} [Field K] (i : I) (t : K) (v : V i) (j : Fin (n i)) : K :=
  eval t (coord v.val j.val)

private lemma digitsInj (i : I) : Function.Injective (fun v : V i => digits i v.val) := by
  intro a b h; have ha := (certified i _ a.isLt).2.2.2.2.1
  have hb := (certified i _ b.isLt).2.2.2.2.1; apply Fin.ext
  exact ha.symm.trans ((congrArg (sumCoords i) h).trans hb)

private lemma valuesBij {K : Type*} [Field K] [Fintype K] (i : I) (t : K)
    (hz : (2 : K) = 0) (ht : t ^ 3 = t + 1) (hc : Fintype.card K = 8) :
    Function.Bijective (values i t) := by
  have inj : Function.Injective (values i t) := by
    intro a b h; apply digitsInj i
    funext j; exact evalInj t hz ht (congrFun h j)
  apply (Fintype.bijective_iff_injective_and_card _).mpr; exact ⟨inj, by simp [M, hc]⟩

private instance instCarlitzRankNe (i : I) : NeZero (n i) :=
  ⟨Nat.succ_ne_zero _⟩

private def tensor {K : Type*} [Field K] (i : I) (t : K) (v : Fin (n i) → K)
    (j : Fin (n i)) : K :=
  t * v j + (if h : j.val + 1 < n i then v ⟨j.val + 1, h⟩ else (v 0) ^ 2)

private lemma intertwines {K : Type*} [Field K] (i : I) (t : K) (hz : (2 : K) = 0)
    (ht : t ^ 3 = t + 1) (v : V i) : values i t (act i v) = tensor i t (values i t v) := by
  funext j; have q := arithmetic t hz ht; have t0 := (certified i _ v.isLt).2.2.2
  have e := t0.2.2 j
  have small : ∀ a : Fin 8, timesTheta a.val < 8 ∧ sq a.val < 8 := by decide +kernel
  change eval t (coord (step i v.val % M i) j.val) = _; rw [Nat.mod_eq_of_lt t0.1, e]
  let a := digits i v.val j; let b := digits i v.val 0; unfold tensor; split_ifs with h
  · let c := digits i v.val ⟨j.val + 1, h⟩
    exact (q.1 ⟨_, (small a).1⟩ c).trans (congrArg (· + eval t c.val) (q.2.1 a))
  · exact
      (q.1 ⟨_, (small a).1⟩ ⟨_, (small b).2⟩).trans
        (congrArg₂ (· + ·) (q.2.1 a) (q.2.2 b))

private lemma sizePow (i : I) : M i = 2 ^ (d i) :=
  (by decide : ∀ s : I, M s = 2 ^ (d s)) i

private def plus (i : I) (x y : V i) : V i :=
  ⟨x.val ^^^ y.val, by
    exact
      (Nat.xor_lt_two_pow (x.isLt.trans_eq (sizePow i))
            (y.isLt.trans_eq (sizePow i))).trans_eq
        (sizePow i).symm⟩

private lemma encAdd {K : Type*} [Field K] (i : I) (t : K) (hz : (2 : K) = 0)
    (ht : t ^ 3 = t + 1) (x y : V i) :
    values i t (plus i x y) = values i t x + values i t y := by
  funext j
  change eval t (((x.val ^^^ y.val) >>> (3 * j.val)) % 2 ^ 3) = _
  rw [Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]
  exact (arithmetic t hz ht).1 (digits i x.val j) (digits i y.val j)

private lemma projAdd (i : I) (x y : V i) :
    proj3 i (plus i x y) = proj3 i x + proj3 i y := by
  funext j
  change (if (x.val ^^^ y.val).testBit j.val then (1 : ZMod 2) else 0) = _
  rw [Nat.testBit_xor]
  change
    (if _ then (1 : ZMod 2) else 0) =
      (if x.val.testBit j.val then 1 else 0) + (if y.val.testBit j.val then 1 else 0)
  cases x.val.testBit j.val <;> cases y.val.testBit j.val <;> decide

private lemma projBij (i : I) : Function.Bijective (proj3 i) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr; constructor
  · intro x y eq; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < d i
    · have e := congrFun eq ⟨k, hk⟩
      change
        (if x.val.testBit k then (1 : ZMod 2) else 0) =
          (if y.val.testBit k then 1 else 0) at e
      cases a : x.val.testBit k <;> cases b : y.val.testBit k <;> simp_all
    · have le : M i ≤ 2 ^ k := by
        rw [sizePow]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le le),
        Nat.testBit_lt_two_pow (y.isLt.trans_le le)]
  · simp [sizePow]

private noncomputable def coordsIso {K : Type*} [Field K] [Fintype K] (i : I) (t : K)
    (hz : (2 : K) = 0) (ht : t ^ 3 = t + 1) (hc : Fintype.card K = 8) :
    (Fin (n i) → K) ≃ (Fin (d i) → ZMod 2) :=
  (Equiv.ofBijective _ (valuesBij i t hz ht hc)).symm.trans
    (Equiv.ofBijective _ (projBij i))

private lemma coordsApply {K : Type*} [Field K] [Fintype K] (i : I) (t : K)
    (hz : (2 : K) = 0) (ht : t ^ 3 = t + 1) (hc : Fintype.card K = 8) (x : V i) :
    coordsIso i t hz ht hc (values i t x) = proj3 i x := by
  let e := Equiv.ofBijective _ (valuesBij i t hz ht hc)
  change (Equiv.ofBijective _ (projBij i)) (e.symm (e x)) = _; rw [e.symm_apply_apply]
  rfl

private lemma isoAdd {K : Type*} [Field K] [Fintype K] (i : I) (t : K) (hz : (2 : K) = 0)
    (ht : t ^ 3 = t + 1) (hc : Fintype.card K = 8) (x y : Fin (n i) → K) :
    coordsIso i t hz ht hc (x + y) =
      coordsIso i t hz ht hc x + coordsIso i t hz ht hc y := by
  obtain ⟨a, rfl⟩ := (valuesBij i t hz ht hc).2 x
  obtain ⟨b, rfl⟩ := (valuesBij i t hz ht hc).2 y
  rw [← encAdd i t hz ht, coordsApply, coordsApply, coordsApply, projAdd]

private lemma interIter {K : Type*} [Field K] (i : I) (t : K) (hz : (2 : K) = 0)
    (ht : t ^ 3 = t + 1) (m : ℕ) (x : V i) :
    values i t ((act i)^[m] x) = (tensor i t)^[m] (values i t x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', intertwines _ _ hz ht,
      ih]

private def init {K : Type*} [Field K] (i : I) (t : K) (j : Fin (n i)) : K :=
  if j.val = 0 then (![t ^ 2, t, 1 + t, t, t ^ 2] : Fin 5 → K) i else 0

private lemma initEq {K : Type*} [Field K] (i : I) (t : K) :
    values i t (generator i) = init i t := by
  funext j; revert j
  fin_cases i <;> intro j <;> fin_cases j <;>
    norm_num [values, eval, coord, generator, seed, init, n, M, Fin.ofNat]

private noncomputable def krylov {K : Type*} [Field K] [Fintype K] (i : I) (t : K)
    (hz : (2 : K) = 0) (ht : t ^ 3 = t + 1) (hc : Fintype.card K = 8) :
    Matrix (Fin (d i)) (Fin (d i)) (ZMod 2) := fun r c =>
  coordsIso i t hz ht hc ((tensor i t)^[c.val] (init i t)) r

private lemma krylovEq {K : Type*} [Field K] [Fintype K] (i : I) (t : K)
    (hz : (2 : K) = 0) (ht : t ^ 3 = t + 1) (hc : Fintype.card K = 8) :
    krylov i t hz ht hc = matB i := by
  apply Matrix.ext; intro r c
  change coordsIso i t hz ht hc ((tensor i t)^[c.val] (init i t)) r = _
  rw [← initEq, ← interIter _ _ hz ht, coordsApply]
  change (if ((act i)^[c.val] (generator i)).val.testBit r.val then 1 else 0) = _
  rw [((basisFacts i).1 c).2]; rfl

private lemma relationAt {K : Type*} [Field K] [Fintype K] (i : I) (t : K)
    (hz : (2 : K) = 0) (ht : t ^ 3 = t + 1) (hc : Fintype.card K = 8) (r : Fin (d i)) :
    coordsIso i t hz ht hc ((tensor i t)^[d i] (init i t)) r =
      ∑ j : Fin (d i), krylov i t hz ht hc r j * (cpoly i).coeff j.val := by
  rw [← initEq, ← interIter _ _ hz ht, coordsApply, krylovEq]; simp_rw [cpBits]
  exact (basisFacts i).2 r

private lemma results {K : Type*} [Field K] [Fintype K] (i : I) (t : K) (hz : (2 : K) = 0)
    (ht : t ^ 3 = t + 1) (hc : Fintype.card K = 8) :
    ∃ (f : V i ≃ (Fin (n i) → K)) (a b : V i → ℕ),
      (∀ v,
          a v ≤ h i ∧
            0 < b v ∧
              b v ≤ period i ∧
                ∀ m p : ℕ,
                  0 < p →
                    ((tensor i t)^[m + p] (f v) = (tensor i t)^[m] (f v) ↔
                      a v ≤ m ∧ b v ∣ p)) ∧
        ∃ S : Finset (V i),
          S.card = jointCount i ∧ ∀ v, v ∈ S ↔ a v = h i ∧ b v = period i := by
  let iso : V i ≃ (Fin (n i) → K) :=
    (Equiv.ofBijective (pt i) ⟨pointInj i, pointSurj i⟩).trans
      (Equiv.ofBijective _ (valuesBij i t hz ht hc))
  refine
    ⟨iso, tailChart i, perChart i, ?_, univ.filter (fun k : V i => win i k.val),
      winners i, ?_⟩
  · intro v; have h0 := chartStats i v; refine ⟨h0.1, h0.2.1, h0.2.2.1, ?_⟩; intro m p hp
    change
      (tensor i t)^[m + p] (values i t (pt i v)) =
          (tensor i t)^[m] (values i t (pt i v)) ↔
        _
    rw [← interIter _ _ hz ht, ← interIter _ _ hz ht, (valuesBij i t hz ht hc).1.eq_iff]
    exact h0.2.2.2 _ _ hp
  · intro v; simp [win, tailChart, perChart]

/-- **Eventual periods of five Carlitz tensor powers over eight elements.**
Let $K=\mathbf F_2[\theta]/(\theta^3+\theta+1)$ and $1\le n\le5$.
On $K^n$ the Carlitz action is $T(x)_j=\theta x_j+x_{j+1}$ for $j<n$,
and $T(x)_n=\theta x_n+x_1^2$. Place $\theta^2,\theta,1+\theta,\theta,\theta^2$,
respectively, in the first coordinate and zero elsewhere. In each case the
first $3n$ iterates, starting with the vector itself, form a basis over
$\mathbf F_2$. The next iterate satisfies the relation $(t^3+t+1)^n-1$;
consequently this is both the characteristic and the minimal polynomial.

In order of increasing $n$, the largest preperiods are $1,2,1,4,1$ and the
largest periods are $2,4,30,8,8190$. The numbers of vectors attaining both
maxima are $2,24,120,1920,8190$. More precisely, a vector of preperiod $a$
and period $b$ satisfies $T^{m+p}x=T^m x$ for positive $p$ exactly when
$m\ge a$ and $b$ divides $p$. On the nilpotent summand an iterate eventually
vanishes; on each periodic orbit the action is rotation by one.

Source: W. Dale Brownawell and Matthew Papanikolas,
[Transcendence in positive characteristic](https://swc-math.github.io/aws/2008/08BrownawellPapanikolasNotes.pdf#page=23),
§5.4.1, p. 23. The tensor-power formula comes from the lecture. The cyclic
vectors, periods, preperiods and counts are derived for this reduction. -/
public theorem eventual_periods_of_five_carlitz_tensor_powers_over_eight {K : Type*}
    [Field K] [Fintype K] (t : K) (hz : (2 : K) = 0) (ht : t ^ 3 = t + 1)
    (hc : Fintype.card K = 8) (i : Fin 5) :
    let n := i.val + 1
    let d := 3 * n
    let T (v : Fin n → K) (j : Fin n) :=
      t * v j +
        (if h : j.val + 1 < n then v ⟨j.val + 1, h⟩ else (v ⟨0, Nat.succ_pos _⟩) ^ 2)
    let v (j : Fin n) : K :=
      if j.val = 0 then (![t ^ 2, t, 1 + t, t, t ^ 2] : Fin 5 → K) i else 0
    let P : (ZMod 2)[X] := (X ^ 3 + X + 1) ^ n - 1
    (∃ e : (Fin n → K) ≃ (Fin d → ZMod 2),
        (∀ x y, e (x + y) = e x + e y) ∧
          let B : Matrix (Fin d) (Fin d) (ZMod 2) := fun r j => e (T^[j.val] v) r
          (∃ C : Matrix (Fin d) (Fin d) (ZMod 2), B * C = 1 ∧ C * B = 1) ∧
            ∀ r, e (T^[d] v) r = ∑ j : Fin d, B r j * P.coeff j.val) ∧
      let h := (![1, 2, 1, 4, 1] : Fin 5 → ℕ) i
      let p := (![2, 4, 30, 8, 8190] : Fin 5 → ℕ) i
      ∃ (f : Fin (8 ^ n) ≃ (Fin n → K)) (a b : Fin (8 ^ n) → ℕ),
        (∀ x,
            a x ≤ h ∧
              0 < b x ∧
                b x ≤ p ∧
                  ∀ m k : ℕ,
                    0 < k → (T^[m + k] (f x) = T^[m] (f x) ↔ a x ≤ m ∧ b x ∣ k)) ∧
          ∃ S : Finset (Fin (8 ^ n)),
            S.card = (![2, 24, 120, 1920, 8190] : Fin 5 → ℕ) i ∧
              ∀ x, x ∈ S ↔ a x = h ∧ b x = p := by
  intro nn dd T v P
  refine
    ⟨⟨coordsIso i t hz ht hc, isoAdd i t hz ht hc, ?_, relationAt i t hz ht hc⟩,
      results i t hz ht hc⟩
  have eq := krylovEq i t hz ht hc
  change
    ∃ C : Matrix (Fin (d i)) (Fin (d i)) (ZMod 2),
      krylov i t hz ht hc * C = 1 ∧ C * krylov i t hz ht hc = 1
  rw [eq]; exact ⟨matInv i, basisInv i⟩


end CarlitzTensorDynamics
