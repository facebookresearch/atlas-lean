/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Fivefold division of a rational point at five primes -/

namespace MetaMathlibExt

open WeierstrassCurve WeierstrassCurve.Affine

set_option maxRecDepth 32768

private def curve (K : Type*) [Field K] : WeierstrassCurve.Affine K := ⟨0, -1, 1, 0, 0⟩
private def coords {K : Type*} [Field K] : (curve K).Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)
private theorem coInj {K : Type*} [Field K] : Function.Injective (@coords K _) := by
  intro P Q e; cases P <;> cases Q <;> simp_all [coords]
private def addC {K : Type*} [Field K] [DecidableEq K] :
    Option (K × K) → Option (K × K) → Option (K × K)
  | none, q => q
  | q, none => q
  | some (x, y), some (u, v) =>
    if x = u ∧ y = (curve K).negY u v then none else
      let l := (curve K).slope x u y v
      some ((curve K).addX x u l, (curve K).addY x u y l)

private theorem coAdd {K : Type*} [Field K] [DecidableEq K] (P Q : (curve K).Point) :
    coords (P + Q) = addC (coords P) (coords Q) := by
  cases P with
  | zero => rfl
  | some x y h =>
    cases Q with
    | zero => rfl
    | some u v h' =>
      by_cases he : x = u ∧ y = (curve K).negY u v
      · rw [Point.add_of_Y_eq he.1 he.2]; simp [coords, addC, he]
      · rw [Point.add_some he]; simp only [coords, addC, ite_eq_right he]

private def fiveC {K : Type*} [Field K] [DecidableEq K] (z : Option (K × K)) :=
  let b := addC z z
  addC z (addC b b)
private theorem coFive {K : Type*} [Field K] [DecidableEq K] (P : (curve K).Point) :
    coords (5 • P) = fiveC (coords P) := by
  rw [show 5 • P = P + ((P + P) + (P + P)) by abel]; simp [coAdd, fiveC]

private def rhs {K : Type*} [Field K] (x : K) := x ^ 3 - x ^ 2
private def lhs {K : Type*} [Field K] (y : K) := y ^ 2 + y
private theorem ns {K : Type*} [Field K] (x y : K) (hd : (curve K).Δ ≠ 0) :
    (curve K).Nonsingular x y ↔ lhs y = rhs x := by
  rw [← equation_iff_nonsingular_of_Δ_ne_zero hd, equation_iff]
  simp [curve, lhs, rhs, sub_eq_add_neg]

private theorem zeros {K : Type*} [Field K] (hd : (curve K).Δ ≠ 0) : (curve K).Nonsingular 0 0 :=
  (ns 0 0 hd).mpr (by simp [lhs, rhs])

private def pOf : Fin 5 → ℕ := ![23, 101, 151, 941, 991]
private instance primeAt (i : Fin 5) : Fact (pOf i).Prime := ⟨by fin_cases i <;> norm_num [pOf]⟩
private abbrev KK (i : Fin 5) := ZMod (pOf i)
private theorem delta (i : Fin 5) : (curve (KK i)).Δ ≠ 0 := by fin_cases i <;> decide +kernel

private def yy0b0 : Fin 8 → ℕ :=
  ![0x480605403000000000003c09058020000005c01,
    0x500400000040080000000000,
    0x380a04c05044070340b0000c00000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0]

private def yy0 (n : ℕ) : ℕ :=
  let f := match n / 64 with
    | 0 => yy0b0
    | _ => fun _ ↦ 0
  (f ⟨n / 8 % 8, by omega⟩ >>> (20 * (n % 8))) % 2 ^ 20

private def yy1b0 : Fin 8 → ℕ :=
  ![0x18c030f02a1241d150121900213c1719401,
    0x18804110220000016c0b15c0f,
    0x11c1f1840510425000000000014415,
    0x1680c180060d43100000000000d032000330f429,
    0x14c13158100000000000000000d8300000000000,
    0x13818114210f8281301a0000017c070dc2f00000,
    0x1640d000000000000000000000e02e1281c10824,
    0x1201e0e42d0000000000140160000017808]

private def yy1b1 : Fin 8 → ℕ :=
  ![0x15411000000fc2700000000000000000000,
    0x10c23000001481400000000000e82c0000017409,
    0x11820000001600e00000,
    0x13419000001002600000000001700a0ec2b00000,
    0x12c1b,
    0x0,
    0x0,
    0x0]

private def yy1 (n : ℕ) : ℕ :=
  let f := match n / 64 with
    | 0 => yy1b0
    | 1 => yy1b1
    | _ => fun _ ↦ 0
  (f ⟨n / 8 % 8, by omega⟩ >>> (20 * (n % 8))) % 2 ^ 20

private def yy2b0 : Fin 8 → ℕ :=
  ![0x1683e2540322c0d2181200000258021f01c25c01,
    0x2500414c45000002081600000,
    0x17c3924c0500000000001ac2d00000,
    0x2280e2480600000000000000015044000001e41f,
    0x18c350000016c3d00000198320000000000,
    0x1c8261f81a000000000015443244070000021413,
    0x204171d024000001c028000001a42f,
    0x158421b82a180382240f000001ec1d24008]

private def yy2b1 : Fin 8 → ℕ :=
  ![0x1703c000001d82200000,
    0x21014000000000000000000000000023c09,
    0x19c311e020190340000015c4100000000001b02c,
    0x2380a2201000000,
    0x184371743b200181f41b0000000000,
    0x2340b00000000001a82e160400000000000,
    0x20c151384a000001e81e1344b0004c00000,
    0x1cc251c42713c4921c1100000]

private def yy2b2 : Fin 8 → ℕ :=
  ![0x1783a194331d4232300c1643f1bc291404800000,
    0x1a030000000000000000144470000000000,
    0x1dc2114846000001fc19000001b42b18836,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0]

private def yy2 (n : ℕ) : ℕ :=
  let f := match n / 64 with
    | 0 => yy2b0
    | 1 => yy2b1
    | 2 => yy2b2
    | _ => fun _ ↦ 0
  (f ⟨n / 8 % 8, by omega⟩ >>> (20 * (n % 8))) % 2 ^ 20

private def yy3b0 : Fin 8 → ℕ :=
  ![0xbe0b6eac03cbc7f0000000000eb002b28e4eb401,
    0xa451d829a4ea804aad03e082cae8f4b88cc,
    0x7c9bc0000000000ea40586994dc03ea591800000,
    0xba4c5ea006000000000000000c449d0000000000,
    0xde03600000c509ab30e200000801aec38a000000,
    0x8c97cae0f6971529356100000e9c078dd77a890c,
    0xd7052d884c00000a112ae3820d0c6b0000089d87,
    0x9455d00000a31220000000000c2ca392565e9808]

private def yy3b1 : Fin 8 → ℕ :=
  ![0x84d9ba6d13000000000000000c5c978858d00000,
    0xb38e07cdbb00000000000000098d4b00000e9409,
    0xd445dc908a8f17200000b6cd3000000000000000,
    0xcac83ad8f8e900a0000000000,
    0x8b58191569c20a600000bf4b1e042d00000d3062,
    0xe8c0b9d938aa50500000000009cd3b00000,
    0x9c13e00000805ad82da3e342195559c689400000,
    0xda0460000000000000000000000000]

private def yy3b2 : Fin 8 → ℕ :=
  ![0x7d1ba0000000000e880c9e535b40de00000d5858,
    0xdbc3f0000000000b90ca000000000000000,
    0x9b541000000000000000ddc370000000000ad0fa,
    0xa1d2700000e840dd1c6786d9300000bc0be,
    0xce874cd878bd4b900000c14a90000000000,
    0xa810e000009f132000000000000000,
    0xe800ee3022000009056dc74910000000000,
    0xbacc3b48dce002e00000b74d1000009814e]

private def yy3b3 : Fin 8 → ℕ :=
  ![0xcf870a511a96555cc87c000007d5b9000008519a,
    0xd844dac8fc0000000000809ac9a94400000,
    0xa3d1f8898ca9d0700000c9c87e7c0f8a18600000,
    0x831a200000d6c53000000000000000,
    0xa65158cd7b9fd2f0000000000be8b40000000000,
    0x765d50000000000761d6001d78e1760000000000,
    0x769d40000000000c08ace7810,
    0x7d9b800000000000000076dd300000e2c2300000]

private def yy3b4 : Fin 8 → ℕ :=
  ![0xc808e771d2cb88000000dd838b50da,
    0x775d10000099d47db8400000000000d9c47d086c,
    0xb98c8000008b98000000ac0fed405ee7411,
    0x9296400000779d000000a292493960dfc2f,
    0xd2c63871920000080dab8f571,
    0x77dcf00000b7ccf00000,
    0x9495c00000e7012a092cd5459,
    0xe28247ddb700000781ce85599a79100000097551]

private def yy3b5 : Fin 8 → ℕ :=
  ![0xa9509000000000091968000000000000000,
    0x785cd000000000000000b58d80000000000835a1,
    0xe6c1300000c409ebc8bcbfcaf0000000000,
    0xab9000000000000000000000000000c4c9b00000,
    0xbb4c1789cc9914aca884c34a100000,
    0x959580000088d8b0000000000c8c8bd1868d804e,
    0xdf830000008a585bdcb700000dd439c5898,
    0x7e1b60000000000e681478dcb811aa0000000000]

private def yy3b6 : Fin 8 → ℕ :=
  ![0xe2425000000000000000a491c00000d6854c28a4,
    0xa1529ce47500000db4410000000000000009096c,
    0xd984800000cd479791ca000000000000000a5d17,
    0x8d17ab60d6b04edb0ceb0000000000c649500000,
    0xcf471afcef00000e6415b14e99d13a00000b84cd,
    0x795c9875918e5759dd37000009c53dba0c6a3521,
    0xaf4f100000839a0ab10200000b1ce7c1ca700000,
    0xa8d0b0000000000cc47d00000000000000085998]

private def yy3b7 : Fin 8 → ℕ :=
  ![0xbf0b29b9408bd7f7e5b50000000000,
    0xa7112e6016d3c5f799c89854d96954b24e59e934,
    0xdf431815a9c70920000000000e2026aecf3,
    0x0,
    0xdd03ad505ac9888d046d,
    0x8f9700000079dc7d286400000b2ce3,
    0x9f53100000c10aa0000000000ae4f59ad43,
    0xa212600000000000000000000e5c17b68d400000]

private def yy3b8 : Fin 8 → ℕ :=
  ![0x7e9b48918a92d63d7c4fcb481000000000000000,
    0xb34e1db042000007a1c600000000000000093d5f,
    0xbd0ba00000bbcbf0000000000aa90400000,
    0xb8ccb00000e1c270000000000adcf78a98400000,
    0xd9449000000000083d9f0000091d67c7c8f00000,
    0x7a5c59a146000000000094d5b00000d6455e5818,
    0x85d97a012e000000000000000819a80000000000,
    0xb3cdf00000000008799000000d1469df032]

private def yy3b9 : Fin 8 → ℕ :=
  ![0x97950ba8c40000000000a5519a850d,
    0x7edb30000000000ad4f9be4b5c04ada411e,
    0xdcc3b00000000007a9c400000000000000000000,
    0x90d6b0000000000b70d2000008d57900000e5419,
    0x0,
    0x95d5700000a6914e1828ca4850000000000,
    0xaa106b44dd8c17e000008e9740000000000,
    0x9954900000000007adc30000000000ce076]

private def yy3b10 : Fin 8 → ℕ :=
  ![0xcd07a0000000000accfb0000000000a2d23c888c,
    0xc489c000000000000000d3860e501acf072a0d2b,
    0x7f1b2d4c5b8419e0000000000dac4381da7c3c9f,
    0xdec3300000000000000000000,
    0xb94c9000007b1c2c30a2d785089589c5499,
    0x0,
    0xcc07e00000b4cdb00000d246500000bf8b0,
    0xe4c1b000008fd6fe1429d006ed904a86196]

private def yy3b11 : Fin 8 → ℕ :=
  ![0xb78d000000ac4fd00000c609600000000008ad83,
    0x7b5c100000dc83c00000bc4bd87d8fa7d0fc24a5,
    0xd60560000096d5300000,
    0x9c93c000009d5390000000000000000000000000,
    0xbb0c2000000000000000a99087f5b1bd8b89894c,
    0x931629e136a192800000000000000000000,
    0xe481c9bd3f821a6c948900000,
    0xc18a800000000007b9c0b54d9a4d1b9415ec6c93]

private def yy3b12 : Fin 8 → ℕ :=
  ![0xcb0820000092166de8340000000000,
    0x9ed33abcffe102a00000d106a00000000008459d,
    0x8d97800000a3920000000000000000a611600000,
    0x9b142da844,
    0x8c57d00000000009515a00000000000000000000,
    0x7f9b00000000000e441d7bdbf00000becb300000,
    0xb9cc70000000000000000000000000,
    0xc789089988000000000086595b80ce8ed739116a]

private def yy3b13 : Fin 8 → ℕ :=
  ![0xdc43d000009f930d74510000000000,
    0xd8c4bd485cd3461b5cd700000c0cab,
    0x825a597d4f00000000009a54500000,
    0xab50100000000007c1be8818ea751100000a910a,
    0xe401e00000cdc7700000a2525e0c2b00000,
    0x9615600000cec730000000000de4358b18200000,
    0xb00ee00000b10eaca08600000b08ec0000000000,
    0xd5c577fdaf8499cd2066ccc7b000000000000000]

private def yy3b14 : Fin 8 → ℕ :=
  ![0xaf8f0000000000000000b18e8,
    0x7c5bd000009016e0000000000bccbba052d00000,
    0xcfc6f0000000000b20e6bb8c00000000000,
    0x9994800000af0f2c848d,
    0xc00aee3c1fb64d5da445,
    0x0,
    0x0,
    0x0]

private def yy3 (n : ℕ) : ℕ :=
  let f := match n / 64 with
    | 0 => yy3b0
    | 1 => yy3b1
    | 2 => yy3b2
    | 3 => yy3b3
    | 4 => yy3b4
    | 5 => yy3b5
    | 6 => yy3b6
    | 7 => yy3b7
    | 8 => yy3b8
    | 9 => yy3b9
    | 10 => yy3b10
    | 11 => yy3b11
    | 12 => yy3b12
    | 13 => yy3b13
    | 14 => yy3b14
    | _ => fun _ ↦ 0
  (f ⟨n / 8 % 8, by omega⟩ >>> (20 * (n % 8))) % 2 ^ 20

private def yy4b0 : Fin 8 → ℕ :=
  ![0xa8140f7403c80c000000b6906f7802f0020f7c01,
    0xe6447000008c5aff7004e045f0000000000801e0,
    0xf6c05ddc6900000bd8ea9ad75,
    0xd089ef6806c44cf8a5b700000cccad9bd7100000,
    0x99d790000000000aad35e3054b35130000000000,
    0x8fda10000000000000009558bf6407805df9159b,
    0x9419000000,
    0xa2158b6108c0cdde484e0000000000851ccf6008]

private def yy4b1 : Fin 8 → ℕ :=
  ![0xd3c91e8040000009cd6defc2100000,
    0xcc0b0be0e8d588a809de00000881c000000f5c09,
    0x96986d149b000000000000000e185aa8d3d00000,
    0x98d7d000000000000000f580a00000ec82e,
    0xb111c0000000000dc86ec94bb9f962,
    0xf540b0000000000ea0380000092d9500000,
    0xacd2d000000000000000000000000080dddae128,
    0x8e5a7000000000000000000000000000000]

private def yy4b2 : Fin 8 → ℕ :=
  ![0xf500cef822855cbb590a00000,
    0x8a9b600000d947b000009dd6900000c30d400000,
    0xa155bcb4b30000000000be8e6d847fb2d158c9ae,
    0xd209800000e6048f4c0daf5230000000000811dc,
    0xc60c8,
    0xc14dba993ac74c3885bf0000000000da477,
    0xd7483f480e97d81ec42f000000000000000ab932,
    0xdec65000000000000000000000000000000]

private def yy4b3 : Fin 8 → ℕ :=
  ![0xef423c4ccd00000e7c410000000000815db00000,
    0x901a0859cab510ce2c55d488ee006000000,
    0x9199af440f0000000000,
    0xa554be9c390000000000e444f,
    0xa494edd86aa6148db4730000000000bf0e4,
    0xca8b60000000000819da00000c88be0000000000,
    0x9598a000009ed65000009458f00000f4010,
    0xa6d4500000d648700000d2c9500000b091e]

private def yy4b4 : Fin 8 → ℕ :=
  ![0x9b174e145b000008adb500000a3d51a095e00000,
    0x889beef02400000000000000000000b2517,
    0x9a1788cdad0000000000ec0308e9a6f3c11,
    0xb490ec38d20000000000aa53785dc981dd99c170,
    0xc1cd900000000000000000000000000000093194,
    0xceca500000e5c4996d8500000a79420000000000,
    0xba4f7b9cf9bf8e2ce0a8ad92af381200000a3154,
    0xdc46fb94fbcf8a200000000000000000000]

private def yy4b5 : Fin 8 → ℕ :=
  ![0xe78429917c00000000000000000000bacf5,
    0xac52fe983ab8cfdcd4abaed259d16c821d8,
    0xf3413eec25000000000000000bb4f300000,
    0xd049fc9cb90000000000,
    0xd389200000c68c600000b84ff00000d548b00000,
    0x9059f00000000000000000000bbcf1861c8a853f,
    0xc54cbe4050e2856cc8ae88dbdebc3100000a2557,
    0x9fd61f30148b1b4b4110825d700000]

private def yy4b6 : Fin 8 → ℕ :=
  ![0xb1d1900000c7cc100000d907cb7d010000091d99,
    0xd109cbc4ef00000dfc61de866,
    0xda0780000098180b0120c00e000000d8080,
    0xee82600000000008d1acab1349e1680000000000,
    0x8eda500000f2c1500000000000000000000,
    0xcbcb10000000000829d60000000000b7503c24d7,
    0x9498ebcced00000000000000000000,
    0xe584a00000d7084e105cc40d0865c7dd46ba913c]

private def yy4b7 : Fin 8 → ℕ :=
  ![0x95d89a195ae943b00000,
    0xd1c99f2816000000000000000e7443db07400000,
    0xc90bc0000000000eb83200000000000000000000,
    0xb39120000000000891bc93593b6d05,
    0xd448fbd4eb00000000000000082dd500000,
    0xee427000000000000000,
    0xc08de00000000008b5b300000000000000000000,
    0xad12c00000cb0b400000f24170000000000]

private def yy4b8 : Fin 8 → ℕ :=
  ![0x9a5770000000000000009718400000ae5279b573,
    0xb6507b151b869c6000009f164d60880000000000,
    0xe3c510000000000000009099e0000000000,
    0xbdce900000dc07000000a9d399c56f831d4,
    0xa594aa0d5d8d5abd28960000000000e245700000,
    0x921989957babd3100000a4d4d0000000000f2018,
    0xe903caf922a65470000000000c70c4c2cd5c5cc9,
    0x8f1a4000000000000000ee028eb433]

private def yy4b9 : Fin 8 → ℕ :=
  ![0x895bb00000a415000000,
    0xb5d090000000000df8620000000000b3114,
    0xa7144de467e544b9d56b835d3e7044,
    0xbe4e7000000000000000ca4b70000000000f1c19,
    0xc84bf00000c10dc0000086dc500000c48ce,
    0x8b9b20000000000000000000000000a355300000,
    0xd508c000009857fe0c5d00000000000000000000,
    0xd8c7d94d8dce8a600000]

private def yy4b10 : Fin 8 → ℕ :=
  ![0xa7d41d9c7900000cdca9000000000000000cf4a3,
    0xdd06caa93600000839d2d3493f181aedc2900000,
    0xb550b93992000009618800000d7c81,
    0xeb034b0d1da01600000000000d00a000000,
    0xa295600000cd0ac00000,
    0xe8c3d899ba00000000009e5670000000000bece5,
    0x90d9d0000000000000000000000000dac758d9aa,
    0xf141b0000000000b291600000871c4e3852]

private def yy4b11 : Fin 8 → ℕ :=
  ![0xd6c85d0c9d00000c34d300000add29,
    0xe20580000000000c98baa893e0000083dd100000,
    0x8f5a300000000000000000000ac92ecc4af,
    0x97583ed82a00000c18dae6c45,
    0x1f00000000000b4d0d0000000000af12492597,
    0xa1d5900000000008bdb17c9ee00000e504c7c5ef,
    0x7d1ec0000000000f101c0000000000c64c77cded,
    0xdbc719b9729a976bf4e300000]

private def yy4b12 : Fin 8 → ℕ :=
  ![0xc78c2eac3500000d40900000000000d189a7d5eb,
    0xdf46300000c50cc000007d9ea0000000000841d0,
    0xab53300000875c3cb8b200000,
    0x9c96e89db9d5c899997a7dde9,
    0x7e1e800000ba0f89f56300000de068a953b00000,
    0xed42be085e00000f0c1d00000ba8f6e883eb98fa,
    0xbb0f4b211800000b051fb90fc000000000000000,
    0x8dda900000b450f00000000007e5e7]

private def yy4b13 : Fin 8 → ℕ :=
  ![0xb88fe000000000000000000009518c00000,
    0xc8cbd00000a115cbb8f27e9e600000845cf00000,
    0xc20d8000000000000000bfce193d91d2497,
    0x9119c9d96ae3453c3cd100000000009897e,
    0xdcc6df081e00000cacb596587e6846b81007ede5,
    0x879c2000008c1b000000bc0f000000,
    0x7f1e400000d887ea5d4900000a514c8f9a2ea836,
    0xe1c59000000000000000000000000000000d987a]

private def yy4b14 : Fin 8 → ℕ :=
  ![0xad52b00000ed02cb790200000a454fe4c4d00000,
    0xd4c8dbc8ee00000849ce000008a1b8aa138a6946,
    0xae92692996d7882000007f5e3,
    0xda876b3d110000000000,
    0xe843fa395200000f041f0000000000,
    0xb7104a754300000ac1307f9e2000000000000000,
    0x97982000000000000000c04df00000d309400000,
    0x9e966a055f00000bd0ecc6cc5b191a00000]

private def yy4b15 : Fin 8 → ℕ :=
  ![0xcf0a4ce4a70000000000c58ca0000000000,
    0xd688600000000008e1a80000087dc1ca0b87fde1,
    0xcd8aadf06400000afd210000084dcd00000,
    0xdb872ecc2dea437c28d600000cfca1a2d55,
    0x0,
    0x0,
    0x0,
    0x0]

private def yy4 (n : ℕ) : ℕ :=
  let f := match n / 64 with
    | 0 => yy4b0
    | 1 => yy4b1
    | 2 => yy4b2
    | 3 => yy4b3
    | 4 => yy4b4
    | 5 => yy4b5
    | 6 => yy4b6
    | 7 => yy4b7
    | 8 => yy4b8
    | 9 => yy4b9
    | 10 => yy4b10
    | 11 => yy4b11
    | 12 => yy4b12
    | 13 => yy4b13
    | 14 => yy4b14
    | 15 => yy4b15
    | _ => fun _ ↦ 0
  (f ⟨n / 8 % 8, by omega⟩ >>> (20 * (n % 8))) % 2 ^ 20

private def bucket (i : Fin 5) (b : KK i) : List (KK i) :=
  let code := ![yy0, yy1, yy2, yy3, yy4] i b.val
  let a := code % 1024
  let d := code / 1024
  if a = 0 then [] else if d = 0 then [↑(a - 1)] else [↑(a - 1), ↑(d - 1)]
private def ax (i : Fin 5) := (List.range (pOf i)).map (fun x : ℕ ↦ (x : KK i))
private def shell (i : Fin 5) : List (Option (KK i × KK i)) :=
  none :: (ax i).flatMap fun x ↦ (bucket i (rhs x)).map fun y ↦ some (x, y)

private theorem axMem (i : Fin 5) (x : KK i) : x ∈ ax i := by
  exact List.mem_map.mpr ⟨x.val, List.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
private def validY (i : Fin 5) (v : KK i) : Prop :=
  v ∈ bucket i (lhs v) ∧ (bucket i v).all (fun y ↦ decide (lhs y = v)) ∧ (bucket i v).Nodup
private instance instDecY (i : Fin 5) (v : KK i) : Decidable (validY i v) := by
  unfold validY; infer_instance

private theorem valid0c0 : ∀ t : Fin 32, validY 0 (↑(0 + t.val) : KK 0) :=
  by decide +kernel

private theorem valid0 (x : KK 0) : validY 0 x := by
  let t : Fin 32 := ⟨x.val % 32, by omega⟩
  have bound : x.val < 23 := x.val_lt
  let b : Fin 1 := ⟨x.val / 32, by omega⟩
  have h : ∀ i : Fin 1, validY 0 (↑(32 * i.val + t.val) : KK 0) := by
    intro i; fin_cases i
    · exact valid0c0 t
  have eq : 32 * b.val + t.val = x.val := by dsimp [b, t]; omega
  simpa only [eq, ZMod.natCast_zmod_val] using h b

private theorem valid1c0 : ∀ t : Fin 32, validY 1 (↑(0 + t.val) : KK 1) :=
  by decide +kernel
private theorem valid1c1 : ∀ t : Fin 32, validY 1 (↑(32 + t.val) : KK 1) :=
  by decide +kernel
private theorem valid1c2 : ∀ t : Fin 32, validY 1 (↑(64 + t.val) : KK 1) :=
  by decide +kernel
private theorem valid1c3 : ∀ t : Fin 32, validY 1 (↑(96 + t.val) : KK 1) :=
  by decide +kernel

private theorem valid1 (x : KK 1) : validY 1 x := by
  let t : Fin 32 := ⟨x.val % 32, by omega⟩
  have bound : x.val < 101 := x.val_lt
  let b : Fin 4 := ⟨x.val / 32, by omega⟩
  have h : ∀ i : Fin 4, validY 1 (↑(32 * i.val + t.val) : KK 1) := by
    intro i; fin_cases i
    · exact valid1c0 t
    · exact valid1c1 t
    · exact valid1c2 t
    · exact valid1c3 t
  have eq : 32 * b.val + t.val = x.val := by dsimp [b, t]; omega
  simpa only [eq, ZMod.natCast_zmod_val] using h b

private theorem valid2c0 : ∀ t : Fin 32, validY 2 (↑(0 + t.val) : KK 2) :=
  by decide +kernel
private theorem valid2c1 : ∀ t : Fin 32, validY 2 (↑(32 + t.val) : KK 2) :=
  by decide +kernel
private theorem valid2c2 : ∀ t : Fin 32, validY 2 (↑(64 + t.val) : KK 2) :=
  by decide +kernel
private theorem valid2c3 : ∀ t : Fin 32, validY 2 (↑(96 + t.val) : KK 2) :=
  by decide +kernel
private theorem valid2c4 : ∀ t : Fin 32, validY 2 (↑(128 + t.val) : KK 2) :=
  by decide +kernel

private theorem valid2 (x : KK 2) : validY 2 x := by
  let t : Fin 32 := ⟨x.val % 32, by omega⟩
  have bound : x.val < 151 := x.val_lt
  let b : Fin 5 := ⟨x.val / 32, by omega⟩
  have h : ∀ i : Fin 5, validY 2 (↑(32 * i.val + t.val) : KK 2) := by
    intro i; fin_cases i
    · exact valid2c0 t
    · exact valid2c1 t
    · exact valid2c2 t
    · exact valid2c3 t
    · exact valid2c4 t
  have eq : 32 * b.val + t.val = x.val := by dsimp [b, t]; omega
  simpa only [eq, ZMod.natCast_zmod_val] using h b

private theorem valid3c0 : ∀ t : Fin 32, validY 3 (↑(0 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c1 : ∀ t : Fin 32, validY 3 (↑(32 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c2 : ∀ t : Fin 32, validY 3 (↑(64 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c3 : ∀ t : Fin 32, validY 3 (↑(96 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c4 : ∀ t : Fin 32, validY 3 (↑(128 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c5 : ∀ t : Fin 32, validY 3 (↑(160 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c6 : ∀ t : Fin 32, validY 3 (↑(192 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c7 : ∀ t : Fin 32, validY 3 (↑(224 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c8 : ∀ t : Fin 32, validY 3 (↑(256 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c9 : ∀ t : Fin 32, validY 3 (↑(288 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c10 : ∀ t : Fin 32, validY 3 (↑(320 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c11 : ∀ t : Fin 32, validY 3 (↑(352 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c12 : ∀ t : Fin 32, validY 3 (↑(384 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c13 : ∀ t : Fin 32, validY 3 (↑(416 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c14 : ∀ t : Fin 32, validY 3 (↑(448 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c15 : ∀ t : Fin 32, validY 3 (↑(480 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c16 : ∀ t : Fin 32, validY 3 (↑(512 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c17 : ∀ t : Fin 32, validY 3 (↑(544 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c18 : ∀ t : Fin 32, validY 3 (↑(576 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c19 : ∀ t : Fin 32, validY 3 (↑(608 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c20 : ∀ t : Fin 32, validY 3 (↑(640 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c21 : ∀ t : Fin 32, validY 3 (↑(672 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c22 : ∀ t : Fin 32, validY 3 (↑(704 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c23 : ∀ t : Fin 32, validY 3 (↑(736 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c24 : ∀ t : Fin 32, validY 3 (↑(768 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c25 : ∀ t : Fin 32, validY 3 (↑(800 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c26 : ∀ t : Fin 32, validY 3 (↑(832 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c27 : ∀ t : Fin 32, validY 3 (↑(864 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c28 : ∀ t : Fin 32, validY 3 (↑(896 + t.val) : KK 3) :=
  by decide +kernel
private theorem valid3c29 : ∀ t : Fin 32, validY 3 (↑(928 + t.val) : KK 3) :=
  by decide +kernel

private theorem valid3 (x : KK 3) : validY 3 x := by
  let t : Fin 32 := ⟨x.val % 32, by omega⟩
  have bound : x.val < 941 := x.val_lt
  let b : Fin 30 := ⟨x.val / 32, by omega⟩
  have h : ∀ i : Fin 30, validY 3 (↑(32 * i.val + t.val) : KK 3) := by
    intro i; fin_cases i
    · exact valid3c0 t
    · exact valid3c1 t
    · exact valid3c2 t
    · exact valid3c3 t
    · exact valid3c4 t
    · exact valid3c5 t
    · exact valid3c6 t
    · exact valid3c7 t
    · exact valid3c8 t
    · exact valid3c9 t
    · exact valid3c10 t
    · exact valid3c11 t
    · exact valid3c12 t
    · exact valid3c13 t
    · exact valid3c14 t
    · exact valid3c15 t
    · exact valid3c16 t
    · exact valid3c17 t
    · exact valid3c18 t
    · exact valid3c19 t
    · exact valid3c20 t
    · exact valid3c21 t
    · exact valid3c22 t
    · exact valid3c23 t
    · exact valid3c24 t
    · exact valid3c25 t
    · exact valid3c26 t
    · exact valid3c27 t
    · exact valid3c28 t
    · exact valid3c29 t
  have eq : 32 * b.val + t.val = x.val := by dsimp [b, t]; omega
  simpa only [eq, ZMod.natCast_zmod_val] using h b

private theorem valid4c0 : ∀ t : Fin 32, validY 4 (↑(0 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c1 : ∀ t : Fin 32, validY 4 (↑(32 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c2 : ∀ t : Fin 32, validY 4 (↑(64 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c3 : ∀ t : Fin 32, validY 4 (↑(96 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c4 : ∀ t : Fin 32, validY 4 (↑(128 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c5 : ∀ t : Fin 32, validY 4 (↑(160 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c6 : ∀ t : Fin 32, validY 4 (↑(192 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c7 : ∀ t : Fin 32, validY 4 (↑(224 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c8 : ∀ t : Fin 32, validY 4 (↑(256 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c9 : ∀ t : Fin 32, validY 4 (↑(288 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c10 : ∀ t : Fin 32, validY 4 (↑(320 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c11 : ∀ t : Fin 32, validY 4 (↑(352 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c12 : ∀ t : Fin 32, validY 4 (↑(384 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c13 : ∀ t : Fin 32, validY 4 (↑(416 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c14 : ∀ t : Fin 32, validY 4 (↑(448 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c15 : ∀ t : Fin 32, validY 4 (↑(480 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c16 : ∀ t : Fin 32, validY 4 (↑(512 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c17 : ∀ t : Fin 32, validY 4 (↑(544 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c18 : ∀ t : Fin 32, validY 4 (↑(576 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c19 : ∀ t : Fin 32, validY 4 (↑(608 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c20 : ∀ t : Fin 32, validY 4 (↑(640 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c21 : ∀ t : Fin 32, validY 4 (↑(672 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c22 : ∀ t : Fin 32, validY 4 (↑(704 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c23 : ∀ t : Fin 32, validY 4 (↑(736 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c24 : ∀ t : Fin 32, validY 4 (↑(768 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c25 : ∀ t : Fin 32, validY 4 (↑(800 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c26 : ∀ t : Fin 32, validY 4 (↑(832 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c27 : ∀ t : Fin 32, validY 4 (↑(864 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c28 : ∀ t : Fin 32, validY 4 (↑(896 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c29 : ∀ t : Fin 32, validY 4 (↑(928 + t.val) : KK 4) :=
  by decide +kernel
private theorem valid4c30 : ∀ t : Fin 32, validY 4 (↑(960 + t.val) : KK 4) :=
  by decide +kernel

private theorem valid4 (x : KK 4) : validY 4 x := by
  let t : Fin 32 := ⟨x.val % 32, by omega⟩
  have bound : x.val < 991 := x.val_lt
  let b : Fin 31 := ⟨x.val / 32, by omega⟩
  have h : ∀ i : Fin 31, validY 4 (↑(32 * i.val + t.val) : KK 4) := by
    intro i; fin_cases i
    · exact valid4c0 t
    · exact valid4c1 t
    · exact valid4c2 t
    · exact valid4c3 t
    · exact valid4c4 t
    · exact valid4c5 t
    · exact valid4c6 t
    · exact valid4c7 t
    · exact valid4c8 t
    · exact valid4c9 t
    · exact valid4c10 t
    · exact valid4c11 t
    · exact valid4c12 t
    · exact valid4c13 t
    · exact valid4c14 t
    · exact valid4c15 t
    · exact valid4c16 t
    · exact valid4c17 t
    · exact valid4c18 t
    · exact valid4c19 t
    · exact valid4c20 t
    · exact valid4c21 t
    · exact valid4c22 t
    · exact valid4c23 t
    · exact valid4c24 t
    · exact valid4c25 t
    · exact valid4c26 t
    · exact valid4c27 t
    · exact valid4c28 t
    · exact valid4c29 t
    · exact valid4c30 t
  have eq : 32 * b.val + t.val = x.val := by dsimp [b, t]; omega
  simpa only [eq, ZMod.natCast_zmod_val] using h b

private theorem valid (i : Fin 5) (v : KK i) : validY i v := by
  fin_cases i
  · exact valid0 v
  · exact valid1 v
  · exact valid2 v
  · exact valid3 v
  · exact valid4 v

private theorem bucketSpec (i : Fin 5) (b y : KK i) : y ∈ bucket i b ↔ lhs y = b :=
  ⟨fun h ↦ of_decide_eq_true (List.all_eq_true.mp (valid i b).2.1 y h),
    fun e ↦ e ▸ (valid i y).1⟩
private theorem memShell (i : Fin 5) (x y : KK i) : some (x, y) ∈ shell i ↔ lhs y = rhs x := by
  simp [shell, List.mem_flatMap, List.mem_map, axMem, bucketSpec]

private theorem shellFull (i : Fin 5) (P : (curve (KK i)).Point) : coords P ∈ shell i := by
  cases P with
  | zero => simp [coords, shell]
  | some x y h => exact (memShell i x y).mpr ((ns x y (delta i)).mp h)
private theorem fromShell (i : Fin 5) (z : Option (KK i × KK i)) (hz : z ∈ shell i) :
    ∃ P : (curve (KK i)).Point, coords P = z := by
  cases z with
  | none => exact ⟨.zero, rfl⟩
  | some p => exact ⟨.some p.1 p.2 ((ns _ _ (delta i)).mpr ((memShell i _ _).mp ‹_›)), rfl⟩

private theorem shellCount (i : Fin 5) (pred : Option (KK i × KK i) → Bool) :
    Nat.card {P : (curve (KK i)).Point // pred (coords P) = true} =
      ((shell i).filter pred).toFinset.card := by
  let s := ((shell i).filter pred).toFinset
  let f (P : {P : (curve (KK i)).Point // pred (coords P) = true}) : s :=
    ⟨coords P.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨shellFull i _, P.2⟩)⟩
  have inj : Function.Injective f := fun P Q h ↦ Subtype.ext (coInj (congrArg Subtype.val h))
  have sur : Function.Surjective f := by
    intro z; obtain ⟨hm, hp⟩ := List.mem_filter.mp (List.mem_toFinset.mp z.2)
    obtain ⟨P, hP⟩ := fromShell i z hm
    exact ⟨⟨P, hP ▸ hp⟩, Subtype.ext hP⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩), Nat.card_eq_fintype_card, Fintype.card_coe]

private def isFive (i : Fin 5) (z : Option (KK i × KK i)) (P : Option (KK i × KK i)) :=
  decide (fiveC P = z)
private theorem fiber (i : Fin 5) (P : (curve (KK i)).Point) :
    Nat.card {Q : (curve (KK i)).Point // 5 • Q = P} =
      ((shell i).filter (isFive i (coords P))).toFinset.card := by
  rw [← shellCount]
  apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro Q
  simp only [isFive, decide_eq_true_eq, ← coFive, coInj.eq_iff]
private theorem totalEq (i : Fin 5) : Nat.card (curve (KK i)).Point = (shell i).toFinset.card := by
  have e := shellCount i (fun _ ↦ true)
  simpa only [List.filter_true] using
    (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ ↦ rfl))).symm.trans e

private theorem cleanShell (i : Fin 5) : (shell i).Nodup := by
  have hb (j : Fin 5) (b : KK j) : (bucket j b).Nodup := (valid j b).2.2
  have hx : (ax i).Nodup := by
    unfold ax; apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hba he; apply_fun ZMod.val at he
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.mp ha),
      Nat.mod_eq_of_lt (List.mem_range.mp hba)] using he
  unfold shell; rw [List.nodup_cons]; constructor
  · simp [List.mem_flatMap, List.mem_map]
  · apply List.nodup_flatMap.mpr; constructor
    · intro x _; apply List.Nodup.map _ (hb _ _); intro y z h; simpa using h
    · apply hx.imp; intro x y h z h₁ h₂
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨b, _, he⟩ := List.mem_map.mp h₂
      exact h ((Prod.mk.inj (Option.some.inj he)).1.symm)

set_option maxHeartbeats 2000000 in
-- Evaluate the five complete finite groups under multiplication by five.
private theorem dataC (i : Fin 5) :
    (shell i).length = ![25, 100, 150, 900, 1000] i ∧
    ((shell i).filter (isFive i none)).length = ![5, 25, 25, 25, 25] i ∧
    ((shell i).filter (isFive i (some (0, 0)))).length = ![5, 0, 0, 0, 25] i := by
  fin_cases i <;> decide +kernel

private theorem finalC (i : Fin 5) :
    ∃ h : (curve (KK i)).Nonsingular 0 0,
      Nat.card (curve (KK i)).Point = ![25, 100, 150, 900, 1000] i ∧
      Nat.card {Q : (curve (KK i)).Point // 5 • Q = 0} = ![5, 25, 25, 25, 25] i ∧
      Nat.card {Q : (curve (KK i)).Point // 5 • Q = .some 0 0 h} = ![5, 0, 0, 0, 25] i := by
  refine ⟨zeros (delta i), ?_⟩
  rw [totalEq, fiber, fiber, List.toFinset_card_of_nodup (cleanShell i),
    List.toFinset_card_of_nodup ((cleanShell i).filter _),
    List.toFinset_card_of_nodup ((cleanShell i).filter _)]
  exact dataC i

/-- **Fivefold division of a rational point at five primes**

Let $E:y^2+y=x^3-x^2$ have its origin at infinity, and put $P=(0,0)$. At the primes
$23,101,151,941,991$ the orders of $E(\mathbb F_p)$ are $25,100,150,900,1000$, respectively.
The numbers of solutions of $5Q=0$ are $5,25,25,25,25$. For $5Q=P$ the counts are
$5,0,0,0,25$. Thus at 101, 151 and 941 there are 25 points of $E(\mathbb F_p)$ killed by five,
but $P$ is not divisible by five in $E(\mathbb F_p)$; at 991 there are again 25 such points and
$P$ is divisible by five.

Source: Barry Mazur, [*Finding Meaning in Error Terms*](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Finding-Meaning-in-Error-Terms.pdf#page=17)
§2.1, pp. 17–18, for the equation, the rational subgroup of order five and the point-count
question. The point counts at these primes and the comparison of the two multiplication-by-five
fibers are derived here. -/
public theorem fivefold_division_of_a_rational_point_at_five_primes :
    ∀ i : Fin 5, let p : ℕ := ![23, 101, 151, 941, 991] i
    ∀ [Fact p.Prime], let E : WeierstrassCurve.Affine (ZMod p) := ⟨0, -1, 1, 0, 0⟩
      ∃ h : E.Nonsingular 0 0, Nat.card E.Point = ![25, 100, 150, 900, 1000] i ∧
        Nat.card {Q : E.Point // 5 • Q = 0} = ![5, 25, 25, 25, 25] i ∧
        Nat.card {Q : E.Point // 5 • Q = .some 0 0 h} = ![5, 0, 0, 0, 25] i := by
  intro i p _ E; exact finalC i

end MetaMathlibExt
