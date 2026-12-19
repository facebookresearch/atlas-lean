/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Two integral intersections of consecutive roots of unity
-/
namespace WendtIntegralIntersections
open Finset Matrix Polynomial
local macro "wendtDigits%[" ns:num,* "]" : term => do
  let v := ns.getElems.foldl (fun a n => a * 2 ^ 192 + n.getNat) 0
  return Lean.quote v

private abbrev k (b : Bool) : ℕ :=
  if b then 18 else 12

private abbrev J (b : Bool) :=
  Fin (k b)

private def h (b : Bool) : Matrix (J b) (J b) ℤ := fun i j =>
  let r := (i.val + k b - j.val) % k b
  ((k b).choose r : ℤ)

private def mU0r0 : Array ℤ :=
  #[0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def mU0r1 : Array ℤ :=
  #[0x0, (-0xb), 0x2, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def mU0r2 : Array ℤ :=
  #[0x26, (-0xc0), 0x79, (-0x1a), 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def mU0r3 : Array ℤ :=
  #[0x315f0d8, (-0x1721724e), 0x4359dc29, (-0x2075edf7), 0x600577a, 0x0, 0x1, 0x0, 0x0,
    0x0, 0x0, 0x0]

private def mU0r4 : Array ℤ :=
  #[(-0x3b06f5cb9484a22fefa0), 0x146d133f2f17da5868d32, (-0x2ceff723deeb114c5b8cd),
    0x1882e3e3f3f034b10142b, (-0x6db79a7fd3ea444a98d2), 0xeac658dfd6476b43760,
    0x2bebec94a2d63, (-0x1), 0x0, 0x0, 0x0, 0x0]

private def mU0r5 : Array ℤ :=
  #[0x14e5e44eed6ae56246ae3ae431065ad68e3c7854912955e96443f93,
    (-0x3dc8b493ec1e14d61ff0917054e76e57e74ad261331cb3934b0a786),
    0x237569dcaf949a6d88502f8b1a62abe19a40c22d76918aeee63d04f,
    0x7ecaa1532e03da9eef2e402e7c7b741b160e29bd28f65888d11ce1b,
    (-0xa2400b2fdd98750c777e70f76cf460d1749af268a52956ebac62e2e),
    0x5b8a8c128bd09e59776bc1b2cb3001b0233258c9576664ae85e7c74,
    (-0x177c501727d376e821c4138ba495796642f5845e7298d6a50adf19f),
    0x4a4ca4c9564f22654207f7324300c2eeb, (-0x1), 0x0, 0x0, 0x0]

private def mU0r6 : Array ℤ :=
  #[(-0x16ff7), 0x3b9ac, (-0x46150), 0x49322, (-0x9381f), 0xacb10, (-0x6f1a4), 0x21c12,
    0x0, 0x0, 0x0, 0x0]

private def mU0r7 : Array ℤ :=
  #[0xdf44, (-0x22cd5), 0x2a8cc, (-0x1b120), (-0x526a), 0x2a643, (-0x3ae90), 0x2c3f4,
    (-0x1054e), 0x0, 0x0, 0x0]

private def mU0r8 : Array ℤ :=
  #[0x2c9, (-0x531), 0x42b, (-0xd), (-0x3c6), 0x436, (-0xd3), (-0x363), 0x4c5, (-0x2ad),
    0x0, 0x0]

private def mU0r9 : Array ℤ :=
  #[0x6dd, (-0xc3c), 0x8e5, 0x194, (-0xa2c), 0x906, 0x173, (-0xc3c), 0xe4f, (-0x772), 0x0,
    0x0]

private def mU0r10 : Array ℤ :=
  #[(-0x1), 0x0, 0x1, (-0x1), 0x0, 0x1, (-0x1), 0x0, 0x1, (-0x1), 0x0, 0x1]

private def mU0r11 : Array ℤ :=
  #[(-0x1), 0x1, 0x0, (-0x1), 0x1, 0x0, (-0x1), 0x1, 0x0, (-0x1), 0x1, 0x0]

private def mU0 : Array (Array ℤ) :=
  #[mU0r0, mU0r1, mU0r2, mU0r3, mU0r4, mU0r5, mU0r6, mU0r7, mU0r8, mU0r9, mU0r10, mU0r11]

private def mV0r0 : Array ℤ :=
  #[0x1, (-0xc), (-0xba), (-0xa4b0), 0x18c236759a99, 0x4515d1496550bf70f72e7d214a05978f,
    (-wendtDigits%[0x403e427cbb4f48584362c2ad6e97102276be26e,
        0xa55cf6a453ca0c0d549362f30601dfae56969e989f96eaa0]),
    (-wendtDigits%[0x2e00fa88d98923292a37b68017a8dbbee15809fba3a9,
        0x16af074432e5168f1c868f0ded19ccb19f1df22ccc6e62e8]),
    wendtDigits%[0x1f7c2159367e121264b61dd8709cb08557ea1499f6b890e,
      0x41aec2f39c6d8d710566139ba31ef60b08f876951f95da17],
    (-wendtDigits%[0x21f239720cf3a5145e58e73ae340fb079308dee005d82fb,
        0x17008518a72ddb4081410fc4ae653599bb5e1603a2977e37]),
    (-0x1), (-0x1)]

private def mV0r1 : Array ℤ :=
  #[0x0, 0x1, 0xa, 0x8e2, (-0x155ddd9563c), (-0x3b9ed3b4064c86ddc9e5d43e45e2c83),
    wendtDigits%[0x3771174704c8468628512449dd1cb922e466d1,
      0x389c1889baaf125d4171ec4ae9e24008625a8314c28b044],
    wendtDigits%[0x27b3829e530e951c191b86f74dcb98107d6ca816ca2,
      0xd0fc8af6bee86e9c0a3f86d634ea65348f90f3f9724acaf6],
    (-wendtDigits%[0x1b2be08b5d48e39174d2728abc9fb2d61ef22d8952c22b,
        0x861983bab680ddf7b2a5d73c9f219a246b9d43d0c5414802]),
    wendtDigits%[0x1d4ba5ac8e146df8901634d901e6797f2b92aceeb82fe7,
      0xbd93da737bb44f380e616967e88c9703cf174adced6387cd],
    0x0, 0x1]

private def mV0r2 : Array ℤ :=
  #[0x0, 0x0, 0x1, 0xde, (-0x215ff57880), (-0x5d209dc34a109db9dafa2144bdd5f8),
    wendtDigits%[0x5699aed4221cb33cc260c76881ebed8034176,
      0x737ea72ed359fe174f55254994e0f22539923dc3890e1aed],
    wendtDigits%[0x3e0374e44e769426e8f1520f34e3f190e7ed6566ef,
      0xf1f0ee159e0c9e1b157aee875fb8dfc83ca5e57e9b10f302],
    (-wendtDigits%[0x2a711de51cf76920fe4161241cf4b1b00c4128ca6bf49,
        0xffc1865efce7273de354564e92f3e4e885ccb34a590c97fd]),
    wendtDigits%[0x2dc27d0ac491decfe5456a7b2678ea056620a5438c08b,
      0x408ee39040c4bc0d87dfc59487b01aeadcede515e66171b],
    0x1, 0x0]

private def mV0r3 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x1, (-0x267c7e42), (-0x6b63e1cdd6729c01dd17d5223d76),
    wendtDigits%[0x63dd0a3c7224c6f836c2c4353c5bc374dc4,
      0xea4bdf437f766e466e536ec898f251fe6687873f86bf3ac],
    wendtDigits%[0x4782d53f8aeb9c069cfbe81ce3e6ff26217d548d,
      0xe2dc365a0f2194f58e2c73b535511e3c7194ed3a586e8d89],
    (-wendtDigits%[0x30f124ce91910332fc34d37f1f0e3081c9b90fc6ab9,
        0xefcc3b7ebfe7c8a53e65909fbe3d004d3dedb3fd421ca8c2]),
    wendtDigits%[0x34c4997275feccc8b33f2259ea47d8291474a861370,
      0x5cefac66f218edf48312b59565d2d3de28d8ee846e5d7d45],
    (-0x1), (-0x1)]

private def mV0r4 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x1, 0x2ca543aa07a3ea28c077b,
    (-wendtDigits%[0x298436b93891b0fc96ec26bb1d1d,
        0xbf46695de32897dad8a8cf880f0229b960b15cdc0788cf8a]),
    (-wendtDigits%[0x1dbabe0fb8702c5f6405c976333465599,
        0x1b94e018d2e1039b97a50fe6e7aaba0d72c6b26758d7dc00]),
    wendtDigits%[0x1458c52b94999dc260bd18eeeda209553440,
      0xc1e1eb5e4b6a1e2278db309cbe24c7a6eace2a2170fd47e8],
    (-wendtDigits%[0x15eff6297b031b514df9d09b87540ade4852,
        0x2d2d78207eb52ab2bb8570fcce9ea7fb492e99ae210aa246]),
    0x0, 0x1]

private def mV0r5 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x1,
    (-0xee0ebbf4fd944c1abbd972191a2986eaf6e4c1c6a4a400c649702b8),
    (-wendtDigits%[0xaa7865442e44, 0xc1d873cd56de11be5ac91c1a8ca39a23fc94c3176c9387a4]),
    wendtDigits%[0x74ab5c6ca3916cf, 0x131ebbd2b60eef8eb3098f5eee650e0ef2544da0af997b5a],
    (-wendtDigits%[0x7dca37bab4a722d,
        0xb381b5041706f85871c9f8bb5f518e15380b1ca0c19ff92e]),
    0x1, 0x0]

private def mV0r6 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0xb7516, (-0x7d76543b), 0x8745273d, (-0x1), (-0x1)]

private def mV0r7 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0xaf6), 0xbd3, 0x0, 0x1]

private def mV0r8 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0x3), 0x1, 0x0]

private def mV0r9 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0x1), (-0x1)]

private def mV0r10 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1]

private def mV0r11 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x0]

private def mV0 : Array (Array ℤ) :=
  #[mV0r0, mV0r1, mV0r2, mV0r3, mV0r4, mV0r5, mV0r6, mV0r7, mV0r8, mV0r9, mV0r10, mV0r11]

private def iU0r0 : Array ℤ :=
  #[0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def iU0r1 : Array ℤ :=
  #[0xc, (-0xb), (-0xaa), (-0x9684), 0xb5065144bf4, 0x1f91f2e3150c4ec7f7dfc33f322c5d74,
    (-wendtDigits%[0x1d5b80f838c97f87bbd695e7f2b6ac9ed70d82e,
        0xd1ec988b9665305d55781a950c77a1f0c56d70f5a44ea5a8]),
    (-wendtDigits%[0x99c3c6e76bae7534c09566ba039611d7ae5065b289,
        0xd7c128d3605b86883e4fc4b0d0a79a1ebef5541f044845c8]),
    wendtDigits%[0x1a4f1d2833a94760f0584ae75adfdb92bc74be1681e53,
      0x59c395330f9f3c031eef6445a878b28f0b42c4346b0a5678],
    (-wendtDigits%[0x9748abf568761829a9bd626d2e477127c68d089d5c4a,
        0xd0e1b0c9268561fde5e9c77ed7f26dd6bba709ce120dc9ec]),
    0x0, 0x0]

private def iU0r2 : Array ℤ :=
  #[0x42, (-0x3c), (-0x3a7), (-0x33bd6), 0x3e3a2befa1be,
    0xada2b7e0f3c3b14bd34eb1db93f401fe,
    (-wendtDigits%[0xa177455538543d6a891c387bb6ecb5699eca501,
        0x829546ffbb2c8a0156149233c491faac3dd9ed4707b08f1c]),
    (-wendtDigits%[0x34db4c5f8d03f84a22335b4ff13b962223eba2f55f6,
        0x22a6608a91f763ed56b6b9cc7b99cfa91a454eaa978d7fcc]),
    wendtDigits%[0x90b3205d1c23089529e59bf873cf37a70c82157bca6ca,
      0x6db3b498d5ebca112a24a77f1e97d612bdef37204cb8db94],
    (-wendtDigits%[0x3400fb1c5be8984e525919d587e88ee5ac407af617b9b,
        0x7cd94c5253dd9af47085c939a3b55c1d0816b5ed634bd692]),
    0x0, 0x0]

private def iU0r3 : Array ℤ :=
  #[0xdc, (-0xc6), (-0xc18), (-0xab51f), 0xce0bce5904c3,
    0x23ef0b893d3029ab9bac899e647e30863,
    (-wendtDigits%[0x216a4e2e39406d28575703db6491c5187cc71240,
        0xf8e38b509077baa3c0d51f2e1933ec920b7566b497abfa16]),
    (-wendtDigits%[0xaf04af0319a46af1e3d16fb1e1014627a57c200fd4e,
        0x544c801d2e82d209d140656cb089d44d781b32212b86a80e]),
    wendtDigits%[0x1df20c925fb9998d6a2e57b7f2d1e062671eb997c5b21f,
      0x2c962bebbef65d879ac2c4921e96164a96ec3a1d13861ce2],
    (-wendtDigits%[0xac31cb1c8f352fcf6bf87c07f6d464cbbc2610e1e15b4,
        0xf99804c569d5b894cc4dc9bc2b7f019076faa3cb52a27fc5]),
    0x0, 0x0]

private def iU0r4 : Array ℤ :=
  #[0x1ef, (-0x1b8), (-0x1afc), (-0x17e410), 0x1cbbc4fd3b978,
    0x502d279b79011a147f9a63571f42638f6,
    (-wendtDigits%[0x4a8e98286b6307f6f27fa69ce3c5e805195a3c2e,
        0x110e50e51e2797c4b7cbd5369d959ed4cd66e1a0e173cc73]),
    (-wendtDigits%[0x1868167be02835cd9434138163f34818e4804ee537ba,
        0x53f581684c7580300287d81b748d081031679e6d4236b1ac]),
    wendtDigits%[0x42d0b178f90984a6b5980c00b72395108980a77645fa4f,
      0x6ce315742484f9a3b685d029db7b9417b04c62e4f4082324],
    (-wendtDigits%[0x180347927e9276b9a16e62552489d545345f42e668ee5f,
        0xf842081cfb207a7d97277eca8b2fc55738829acfbb5ce9fa]),
    0x0, 0x0]

private def iU0r5 : Array ℤ :=
  #[0x318, (-0x2b5), (-0x2ab6), (-0x25d058), 0x2d7a8500f3f66,
    0x7ee6ad92912a1064debb5de1cb187e6d2,
    (-wendtDigits%[0x7601c327b35407e6b0ed9bc0f6f7d9f3e47d4bce,
        0x6c4f83e4673bcd0f720573b2a6aaa74440a8f547b50c881a]),
    (-wendtDigits%[0x26a14f5b331ab77abadab9849ff561c39539f5b97dce,
        0x31ff7cf08aeb86ffdb16305b5d021822e1cbc22c44a3b8b5]),
    wendtDigits%[0x69c0dc6fbd2d831e39a2eb0647ff405dacb4cb9b8b7fdf,
      0xaab8f8fe4855682da69fc609efed79cb623a42b5c73b8128],
    (-wendtDigits%[0x2601c0d9fceffcc164c3af42dca0e7fd21ff6e8385017f,
        0xcbdcab25ee35cbdaae73b684c7b8df5913db2f13a9c8f624]),
    0x0, 0x0]

private def iU0r6 : Array ℤ :=
  #[0x39c, (-0x318), (-0x311d), (-0x2b7b3a), 0x344b7de8490df,
    0x91ebc1e90ea6ef2b22a6e6bfa987a86f3,
    (-wendtDigits%[0x87b1944e224295a1bf31047e99681893371120e0,
        0xe315e6037cda095fbace792b3faa156fe36a4fa6993c7320]),
    (-wendtDigits%[0x2c6b8333720bc38751a40334e8efaec389302d347092,
        0x1dbf89f893f2c30727eaae6733e687a8186473daccec86ce]),
    wendtDigits%[0x799a8588bd9d3f345fdf53269ff866b43a04fe0ee6ebab,
      0x46b70e2ea522edd1c28b0a0e0e472c68b6d0c21076f88ac2],
    (-wendtDigits%[0x2bb40aa6ef875acfcd08675a4e2d15996b14991715be89,
        0x2c5a3bc3218f820fe2a8f87737a20a74126c9aa1738df975]),
    0x0, 0x0]

private def iU0r7 : Array ℤ :=
  #[0x318, (-0x294), (-0x2940), (-0x2484ed), 0x2bebec96eb24f,
    0x7a8e755589616adea01946e4c68d0ead0,
    (-wendtDigits%[0x71f77edb49492e506062e7ecb212acc14df7be51,
        0x15406525e028031084cdb2c8eb0fad8c5e3312d23a01a9e0]),
    (-wendtDigits%[0x254ebce135c36fab9eb9fb2a093058d1bd6628c624c8,
        0x51f8d6463b04e983954673187a8e98fcb4358d1814b0c480]),
    wendtDigits%[0x6621fd635d2e950a755f140ba932203022db025f2c0650,
      0xd9a85f0efdda9f58b09862f1ed690c89a74ec5cf4772de60],
    (-wendtDigits%[0x24b4a4cd9dba60d00c5d66f81a4a05ed4dcd8050ad1a2d,
        0x716a0b0fbadd13a901f39c2c3c34ee58274f7bbdde7236f0]),
    0x0, 0x0]

private def iU0r8 : Array ℤ :=
  #[0x1ef, (-0x18c), (-0x1902), (-0x1623c0), 0x1aa095deafc27,
    0x4a4ca4c9564f2265420811d2d8df72b11,
    (-wendtDigits%[0x451787f148453580d86592063614dbdd89bd6028,
        0xd999d78529cf0d09d6951ca9e4d46fe5598e3e50425c1ce4]),
    (-wendtDigits%[0x169e1906d7ff0ef250a44b93e3de1a57c2320d5daed7,
        0x4f5db66d859ad427600455a57f30294146f3553156c97168]),
    wendtDigits%[0x3deae7a8eb321696ff0200b671fa3930b43749a9a31717,
      0x1efa398567493276b5c8a1913f6a0bcdff60d363ac290efc],
    (-wendtDigits%[0x1640adc8870763fd0cabf7edc2143847e6828b297da29f,
        0xae0de8597259915491a686e48da842d50c2220744655ac56]),
    0x0, 0x0]

private def iU0r9 : Array ℤ :=
  #[0xdc, (-0xa5), (-0xa92), (-0x95bae), 0xb4146ccf54dc,
    0x1f67c376b7a1e3623777671a8ffbb717f,
    (-wendtDigits%[0x1d344673e9004f09700f3b215821628e526e1887,
        0xbd93eaa43112ad9b4b574c2863295fce61fa211d8a312a9c]),
    (-wendtDigits%[0x98f64f7348c13ceda29d7f8232924fdcd6e3e7d9139,
        0x36ff790265eba499869a726febd40892884cb79c992da12]),
    wendtDigits%[0x1a2bf56dab24a9c31d9865576561c965f506f8e5d4d92f,
      0x915d39a2bdf41a1658a596876e319f336cc3d09da5dbc63],
    (-wendtDigits%[0x967e852873ebce072ba87d007d3c3d06daf5dbfee12f4,
        0xd532271cadfcd407199d0991658e53dea973d827224a4014]),
    0x0, 0x0]

private def iU0r10 : Array ℤ :=
  #[0x42, (-0x2c), (-0x2e1), (-0x28c86), 0x310c9b5632c3,
    0x88dd4c9cfc5b25956993108c50f57f9b,
    (-wendtDigits%[0x7f459dd0c4a8393b7f74b93411740a9b18378fb,
        0xa1520d61a9afa66c34e941ed26ea737e5fd2720ffb557bd7]),
    (-wendtDigits%[0x29a9bf6dadaca16e25c4e160301b127576165a1f00c,
        0xf7cc812400fe5f1ebb76ab16236a61531471f1d166d64cfa]),
    wendtDigits%[0x720e6d9ef08d45dada96b7b22285d82be07bad5a75805,
      0xdc1403fe5df9b7fb3cca90a73263097621ab4c4ebe570c0b],
    (-wendtDigits%[0x28fda9f2e041d0b5f0cf03b296bfd12ea9307a56e825a,
        0xc096a3af5cdf1e87498ee94f29583e5d1761f6383c9dce78]),
    0x0, 0x1]

private def iU0r11 : Array ℤ :=
  #[0xc, (-0x6), (-0x68), (-0x5c19), 0x6ec3fc30d33, 0x135130f0cc38e5a17d27ca640ca5ecf4,
    (-wendtDigits%[0x11f6981f564d09554b2522c6d9fbf11fe1efab0,
        0xd10eb98ef22d0d84284bc1f16bf64ffa78c8b699bc0063b8]),
    (-wendtDigits%[0x5e15f2d44818139c68b75aa741b2a6574b706c7c7d,
        0xd1786dbd46569045ffc37b2d8b618b7176000b6d8f0b5f05]),
    wendtDigits%[0x101916a4e59b8465c62cab9b6f5a373c47679ef963938,
      0x44fc26980a6e28453c4b18ee55d100fa64feebfda4bef84f],
    (-wendtDigits%[0x5c9156f6038069dfed3e1cde3a768331405688bdc778,
        0x46087d384f5168817f3c521cf98e1980ac7111e95104042]),
    0x1, 0x0]

private def iU0 : Array (Array ℤ) :=
  #[iU0r0, iU0r1, iU0r2, iU0r3, iU0r4, iU0r5, iU0r6, iU0r7, iU0r8, iU0r9, iU0r10, iU0r11]

private def iV0r0 : Array ℤ :=
  #[0x1, 0xc, 0x42, 0xdc, 0x1ef, 0x318, 0x39c, 0x318, 0x1ef, 0xdc, 0x42, 0xc]

private def iV0r1 : Array ℤ :=
  #[0x0, 0x1, (-0xa), (-0x36), (-0xb0), (-0x181), (-0x252), (-0x294), (-0x210), (-0x129),
    (-0x6e), (-0x16)]

private def iV0r2 : Array ℤ :=
  #[0x0, 0x0, 0x1, (-0xde), (-0x4bc), (-0xc08), (-0x12dd), (-0x1356), (-0xca2), (-0x478),
    (-0x21), 0x76]

private def iV0r3 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x1, 0x267c7e42, 0x11fc5c5c0, 0x357c91be8, 0x5e8b9ab87, 0x6d250d1a4,
    0x5351f5ea6, 0x27db250c6, 0x9ad1e32b]

private def iV0r4 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x1, (-0x2ca543aa07a3ea28c077b), (-0xae0484e08aab65ab886de),
    (-0x1585df05d282fde366beb8), (-0x1a52c542be70e403f1efa4), (-0x14b87177a82bacb5651932),
    (-0xa12dabfde53652cb6e159), (-0x27ba04851eb40699fa8f1)]

private def iV0r5 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x1,
    0xee0ebbf4fd944c1abbd972191a2986eaf6e4c1c6a4a400c649702b8,
    0x30f90dffa46da685700f7b4ffa63e2accb2781ee2a654590a57333d4,
    0x4f0359482a839ff36b810cfa08f82daf690937622ea91fa0a1a29ac6,
    0x4a458daf2c8170f6146eed33f4519eac5bb19c5c08bb08c4985c47ec,
    0x282d6b6ed7ed0f32501d09058b90546e3ff8668a48a00340578016d0,
    0xa23202651d715c454ab775b7cfc096ba216b116445c29305b50afdd]

private def iV0r6 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0xb7516), (-0x1f0ae9), (-0x28d4d6), (-0x1d5fbf),
    (-0x9c9ec)]

private def iV0r7 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0xaf6, 0x150f, 0x150e, 0xa19]

private def iV0r8 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x3, 0x3, 0x2]

private def iV0r9 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x1, 0x1]

private def iV0r10 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1]

private def iV0r11 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x0]

private def iV0 : Array (Array ℤ) :=
  #[iV0r0, iV0r1, iV0r2, iV0r3, iV0r4, iV0r5, iV0r6, iV0r7, iV0r8, iV0r9, iV0r10, iV0r11]

private def left0r0 : Array ℤ :=
  #[0x1, 0xc, 0x42, 0xdc, 0x1ef, 0x318, 0x39c, 0x318, 0x1ef, 0xdc, 0x42, 0xc]

private def left0r1 : Array ℤ :=
  #[0x0, 0xd, (-0x82), (-0x2be), (-0x8f0), (-0x138d), (-0x1e2a), (-0x2184), (-0x1ad0),
    (-0xf15), (-0x596), (-0x11e)]

private def left0r2 : Array ℤ :=
  #[0x0, 0x0, 0xd, (-0xb46), (-0x3d8c), (-0x9c68), (-0xf539), (-0xfb5e), (-0xa43a),
    (-0x3a18), (-0x1ad), 0x5fe]

private def left0r3 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0xd, 0x1f452695a, 0xe9d0b0ac0, 0x2b75366ac8, 0x4cd16db5db,
    0x58ae1aa554, 0x43b297ce6e, 0x20620e1a0e, 0x7dca8892f]

private def left0r4 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x1a, (-0x488c8df44c6a5c8238c27e), (-0x11ac757ece1568536bdb28c),
    (-0x22f98a697614dc9186f5eb0), (-0x2ac6808c7577728669256a8),
    (-0x21abb8627146f8a6c448f14), (-0x105ea377c9478468a92e30a),
    (-0x408e475851e48aba37287a)]

private def left0r5 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x1a,
    0x182d7f16e1c10fbab71415968ca837b3dd133bae2cb8a8142375646b0,
    0x4f94b6bf6b322e98d6192861f6e25058ca20332304e4910b0cdb34388,
    0x806571154515e3eb8eb1b5164e934a3d0aaef9ff8bd2d36506a83b81c,
    0x78b1063ca852578fe13441746d04a1d815009e158e2fee3f7795f4df8,
    0x4149ce941ee138b1c22f2ea902ca893327f3a6a0b60405488e3025120,
    0x1079143e44fd835f0996a1f4ab198f4ee764dfc42f15c2ee94631dc72]

private def left0r6 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1a, (-0x129e43c), (-0x3271baa), (-0x4259dbc),
    (-0x2fbb966), (-0xfe81f8)]

private def left0r7 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x38e, 0x26f674, 0x4adb52, 0x4ad7c4, 0x23e4de]

private def left0r8 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xe38, 0x2aa8, 0x2aa8, 0x1c70]

private def left0r9 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x2aa8, 0x2aa8, 0x2aa8]

private def left0r10 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def left0r11 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def left0 : Array (Array ℤ) :=
  #[left0r0, left0r1, left0r2, left0r3, left0r4, left0r5, left0r6, left0r7, left0r8,
    left0r9, left0r10, left0r11]

private def ds0 : Array ℕ :=
  #[1, 13, 13, 13, 26, 26, 26, 910, 3640, 10920, 0, 0]

private def mU1r0 : Array ℤ :=
  #[0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0]

private def mU1r1 : Array ℤ :=
  #[0x0, (-0x11), 0x2, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0]

private def mU1r2 : Array ℤ :=
  #[(-0x29ce14), 0x1579a4c, (-0x920810), 0x13da4c, (-0x1), 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def mU1r3 : Array ℤ :=
  #[0xf7e0bd0c4d04f, (-0xc060586c0086e1), 0x390ab50241a507b, (-0x1328caa6db51c7f),
    0x253d5863611d8e, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def mU1r4 : Array ℤ :=
  #[0x6028b, (-0x321bdf), 0x9b3133, (-0x44876d), 0xf1702, (-0x18786), 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def mU1r5 : Array ℤ :=
  #[(-0x288947d), 0xadf5bbd, 0x43ec45f, (-0x6ba70d49), 0x4e0cf74a, (-0x198243fe),
    0x3982b49, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def mU1r6 : Array ℤ :=
  #[(-0x3bede2633), 0x177efc82b1, (-0x44176352bb), 0x7559ab3c4f, (-0x87891a52ee),
    0x53babccb36, (-0x1c6d7688b5), 0x460b077d5, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0]

private def mU1r7 : Array ℤ :=
  #[(-0x29fdb8444b), 0x1011a08ba5d, (-0x2c16b988915), 0x3f8e16176a7, (-0x27d9554f630),
    0x59754a44a2, 0x7ad8ba5f23, (-0x524cb175db), 0x1234d4886f, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0]

private def mU1r8 : Array ℤ :=
  #[wendtDigits%[0x4ec93e02bb0eef03d0744759e,
      0x372c941681d433610e1ceaee9fafd40e61a25f91166070c4],
    (-wendtDigits%[0x37ece118745d75c1662e30e6c4,
        0xa75e0cf0be37450751565d532eb885dbd9de29e4eedfd97]),
    wendtDigits%[0xef5b5afe8051517154f86fef79,
      0x94f2038131f3fe85f008a12ea9bbb6ded6f6f4e858c2aee4],
    (-wendtDigits%[0x21d6056b2db4b439b95fffd67c6,
        0xadb7e96637beb3af8d64d0064d495a311f0d426443172d67]),
    wendtDigits%[0x282d7ba6e008b3d87e8f508576c,
      0xf8f56f3c6901a583eb56a93ed6ea0a3ccb2049f269fa22e2],
    (-wendtDigits%[0xec27cc932aafa789956aaa0356,
        0x4e63d8b26fb181de33e7254bce8bcfbf89bfe83ad8a6c0ce]),
    (-wendtDigits%[0x7710f59235c8eb73c771c8ab50,
        0x92e4771a0505165205f180a7ab6bff9cf608d6b0708f3b90]),
    wendtDigits%[0xa8075367d6ce3043acaf84e414,
      0xdbe0ea6637ebbcad4e6e3f1cb0ca091da1c5b9acb50199a1],
    (-wendtDigits%[0x4d573c2648820a3c8da3479757,
        0x19954249c2a5e2f45b6eecd104dd73e7121597ca03825c4c]),
    wendtDigits%[0xe98d32845371697a613788b81,
      0x91212272f61424224e6840c7979568e4c614c5c5b030b075],
    0x3, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def mU1r9 : Array ℤ :=
  #[(-wendtDigits%[0x55ea7, 0x8c72f12ad2828924c6b94416b8c652a961a57b0fab5f3112,
        0xa82bd14b69ff605fdfd4bc832973e7d28f6ef4a5d0621ffe,
        0x28ae257bbed713098abbda5e6a912d148490067715947978]),
    wendtDigits%[0x1dce84, 0x1a9ff60d00ef86bc56ad0478bf967b0a1a304efa2d6aa901,
      0x462249e190dd250c86acf16d7326203da1b191ca3156c4f5,
      0x9bbae5d4174a8d3c6a778ae94f568075338af6e2a0e1c046],
    (-wendtDigits%[0x4d3549, 0xd47fa5c55a695ea99028aaccbc34850397d6600cfdfa0d6f,
        0xbb58116f623423a44b74d5dc5c7b93a34eba352394876076,
        0x91ffbe477132d08feb9a2040c29a0a9753c0a54c481e0504]),
    wendtDigits%[0x6db1c2, 0x2b783af5ed0adbd3ddde94402e8a2082273d8d2de75cf55e,
      0x59fc8c0b4982a80feceba8a448b1172eb208f061da3cd40f,
      0xe09f534f2544ab77223133f5c949c9186d44ea9119c6cd4c],
    (-wendtDigits%[0x3e2a21, 0xef908df45edf4679b81c620267a260ceb536ca5ad13ea130,
        0x7dfe2038e547d15b95a4bd34c27d2d4c035cf6bbe4e015f7,
        0xce6fe0f007048f7d7079b29d10d2fe03dabf643b6d73e0fc]),
    (-wendtDigits%[0x3b824e, 0x237a8aea5d3540ec0bd68e79439f1c024776666398f14b24,
        0xb03fb5fab89e0c1f08d3c86d7af039135bf71fab9a0eba8b,
        0x7f014d5deb4093122ee466d3a436691576777fe7a6ec6760]),
    wendtDigits%[0x862458, 0x93b8881cb88737d574094c7e02bf011de1afaa30878bdf11,
      0x32ab7c13da04f9243fa35ce39fe1f54aeac91af5b5155ec4,
      0xf680eef54be5c8eb333132111215969d71084e24fe617dd8],
    (-wendtDigits%[0x78d472, 0x455ace1f65872c04ca403044acebbfda07341ff8947b15a2,
        0x77593b333db7d14b67f934094ebbfe3f9e0b802c2b3fe0e8,
        0x478bbf1ac8571344f123771d48da3c87acec9c641fd40250]),
    wendtDigits%[0x42d4a0, 0x4238decbb43ddfef2b3eca3c8595a6b293e5abfaefef7682,
      0x710e6641166f494f05f8916e8d2985a672f4c256833f9091,
      0x620affc42a3ddb3de3c7445c9e70ad485bb63dc0f56c265c],
    (-wendtDigits%[0x171a5c, 0xae755a64a2ad0546a68822c24bcad3af3e6b487caec415a2,
        0x1c81caa662c70f678ef5663585f0d488df38e89a31fbc293,
        0x9a22e06813302636be75816978e71932336310359a1597b4]),
    wendtDigits%[0x404ba, 0xffe1c5faa18293bde841a2ed77b201c24e08f62f47d99c07,
      0xeda1af044ad6572cdb2c67fb7beac9e1ba1a8c50b4103415,
      0xd6839a2a445b933088d2ef7dae899e9cd7b4bd5ac61d8514],
    0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def mU1r10 : Array ℤ :=
  #[(-0x40a42137c3053), 0x106b2a85130564, (-0x1d658a8256b72f), 0x179583419f6f1c,
    0x439096d4ce6e2, (-0x12fdf498bb56b6), (-0xcf47f38256e17), 0x3bccbfa1e8a934,
    (-0x4b94e7289d7497), 0x36c524f527dbb6, (-0x17e4ff7e41bbe0), 0x5185d913ecef8, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0]

private def mU1r11 : Array ℤ :=
  #[(-0x51f384d6b4279f), 0x126e16f83085171, (-0x20571b6b37c3659), 0x234dda5cc42ed71,
    (-0x1b7b6172c026ee2), 0x12ddb42356f23b8, (-0x72fbf95a90cb41), (-0x162b9838ecb297b),
    0x3b08bcd219e7db5, (-0x4b070e79d9a9ad5), 0x3b4720b9979667e, (-0x1d001a26544009c),
    0x70cc9a409be03f, 0x0, 0x0, 0x0, 0x0, 0x0]

private def mU1r12 : Array ℤ :=
  #[0xa808a83324cd9, (-0x22208673a6da88), 0x37a76b0d673cd1, (-0x3678fda224bc78),
    0x19659c2a2323d8, 0xfa91100483d4a, (-0x2c20e549839ba7), 0x28d5f5cde3de24,
    (-0x1a98eaa6c01e1), (-0x33fe340f25d8ce), 0x54bdf4fd240426, (-0x4d8fc335dd31b4),
    0x2bbf355f785fff, (-0xc7d59e82e0764), 0x0, 0x0, 0x0, 0x0]

private def mU1r13 : Array ℤ :=
  #[0x1f325229f, (-0x4fe1ebd41), 0x623c0a8b1, (-0x37ee42895), (-0x169055dca), 0x4b388248a,
    (-0x3a2d37d2d), (-0xd42ef879), 0x4b27a537b, (-0x44168e2f9), (-0x96e5cfa0),
    0x621f55f2e, (-0x83cc94e61), 0x602f76899, (-0x22f3302a7), 0x0, 0x0, 0x0]

private def mU1r14 : Array ℤ :=
  #[0x1330d9, (-0x23ff71), 0x1d0533, (-0x665), (-0x1a63d2), 0x1a893a, (-0x11a3f),
    (-0x190e4b), 0x1a9919, (-0x1dcd1), (-0x19789c), 0x1d2018, (-0x57227), (-0x17adf1),
    0x20ef67, (-0x125f49), 0x0, 0x0]

private def mU1r15 : Array ℤ :=
  #[0x2f7f85, (-0x54ec04), 0x3dd9b5, 0xadbb4, (-0x454a1c), 0x3b68c2, 0x849af, (-0x4361a0),
    0x3b985f, 0x81a12, (-0x454a1c), 0x3e2a64, 0xa8b05, (-0x54ec04), 0x62ce35, (-0x334eb0),
    0x0, 0x0]

private def mU1r16 : Array ℤ :=
  #[(-0x1), 0x0, 0x1, (-0x1), 0x0, 0x1, (-0x1), 0x0, 0x1, (-0x1), 0x0, 0x1, (-0x1), 0x0,
    0x1, (-0x1), 0x0, 0x1]

private def mU1r17 : Array ℤ :=
  #[(-0x1), 0x1, 0x0, (-0x1), 0x1, 0x0, (-0x1), 0x1, 0x0, (-0x1), 0x1, 0x0, (-0x1), 0x1,
    0x0, (-0x1), 0x1, 0x0]

private def mU1 : Array (Array ℤ) :=
  #[mU1r0, mU1r1, mU1r2, mU1r3, mU1r4, mU1r5, mU1r6, mU1r7, mU1r8, mU1r9, mU1r10, mU1r11,
    mU1r12, mU1r13, mU1r14, mU1r15, mU1r16, mU1r17]

private def mV1r0 : Array ℤ :=
  #[0x1, (-0x12), (-0x1b9), 0x59d0628a4, (-0x1c5f7eaa39b468d84b1af6cf),
    0x550f7395dc998beae5196fe0ad075f, 0x12d9216fb6c6d096c14912a3616175e0b34b14c,
    0x15ce74c255bd06842584c8f0eadc9dc6128c8cda32fd1a4c6,
    (-wendtDigits%[0x1c53862afdf1, 0x5ea241d9bde9cb03a4bac935917b2f4d7a255655ad5acea7]),
    wendtDigits%[0x1a24c3d51d3fec6907640ea52b609054a79f84e,
      0xf551338d7789236916e18195db50547553e029e3a63f47d7,
      0x286ecca3c3621a0485314d7d406099ff3f190f632f4e790],
    wendtDigits%[0x1bd4eccc34d02f08ae9c8e0956b8deb77b0e61d607b1d,
      0xc04cca9cc188d91064469fbbd62dddc7bd74e6d4668e0745,
      0x71018e8d9d750904ee7ebaa0540ffe5fd5bdc39d4ecd66cf,
      0xebd1c95f9e99b1114be249b7e447713bb79d9135fecc77c7,
      0xb18283592399846e21e13eabaa6406f6cc93866403c90aa1,
      0x64cdf07a3ac615ca9b9a626a77b4e6691f40fe3c02cb5e25],
    wendtDigits%[0x60813e775, 0x8ab32fcf64c3a2af270ed325882608c68ffd674e534d5c98,
      0x217d46e84268617e9920219c52e2fcb08641723af7c57a80,
      0x4a74356a700308629ea98ac35e1fef1e94c0bef6b106a7a2,
      0x314669e92bae1ea0755777ed373dc6e3b3d5e3c1a099f2c5,
      0x256d7c2332fa0a7fcd7c0d3c127463b7cb56cbabf14a2dda,
      0xe60d82263abef448668dac59dc376e7fd759597f6172ac89],
    wendtDigits%[0xda9d2c22e51bc74c42c074,
      0x6705cb6d3fac013a27efcc965e97351a59995538b770cd63,
      0xc85c021a232edda251d6135acb114f0ceefa26d0bc4d5c3a,
      0xe88b064a7ae6e1422854e0208449f0ba2c1e4109bd1640a1,
      0xb4de7cc9b848e25f2e5a7d52261316d055c7008e8a3a887,
      0x2de56f1e60ec65627c98084ec0e6e08d8689a5fb6649fa6c,
      0x30ffbe7c1a460be29e35d639f495dd194e778d4d3ac30034],
    (-wendtDigits%[0x55abeeaa60b69f42f2d650f4f1a1fbab07,
        0xb88b000cf6985d3a9c780396b79eb6810da9f2f07b643904,
        0x5f6e7901612eda981ec3baef279cd31e9a3eca31eb5ddf7d,
        0x4fce6a602b62da9135fdd1923f01b126454546778d441aa0,
        0x1d7990c1dd55cfe269fd5cf6bf8b57474be06912c3be1a4c,
        0x5da1ddfaff883f234681e3975a19279fde5cb288cb9e8142,
        0xf90bc08475d7a299ae02a61c1b39efd077a4341835009142]),
    wendtDigits%[0x99107870b32b85460d78b3dd347ff7c9ed8248,
      0xf2cf19eacd41798ece4f0f10f4a9ac4adedfc5428ee4027,
      0xba59e8f83473be5460f5e0318820464104c3d58ac983e30b,
      0x370363584e5bd3f006efc89e291d65468a091626e1ecd1b8,
      0xc97e7a8bb7ec4762f6942b0bb5906558f66959343e177406,
      0x7a3de1c1afa1e32ce2b1d085def8446d09ad03b30dfa7b38,
      0x213a7a112beb9c9aad9b80a88a04b16f9d795f29e43deb71],
    (-wendtDigits%[0xa46dabc9d14dfbe1fa133c7ffe1069491a342f,
        0xb70248a1adb8badd02ffed809cd1b5156490409d95553cfd,
        0x29eedd1955220ee5a5a3d8ae3f30965bf6730d4d3c526211,
        0x3f75436e3ba19a4666c36477eabb4a6120e7900cc89aba36,
        0xe6511df6f79b0ee8924b16adbce4f01bf195bfa62e117701,
        0xaa4e8ce2dbf7e014f963c3de05c2614cb33842d718e76f47,
        0xad7e84c44ee352601d7a29975ad84820408559f392412569]),
    (-0x1), (-0x1)]

private def mV1r1 : Array ℤ :=
  #[0x0, 0x1, 0x10, (-0x34230d99), 0x1078734db2dc2cbf178710d,
    (-0x31609fe9cba32a214674a5df9df51), (-0xaf0fb985f3daf6a24e8f20a0bc899c6a22ebd),
    (-0xca89bff7e64bcfe67a6eeee493e95201bedf0906e4c3b44),
    wendtDigits%[0x1071805dd37, 0xb1a5bd3f66d93e46d69e95da59c35d0993a0227569e6c6d6],
    (-wendtDigits%[0xf2d24745ff2c5da3fb33853cdba750af9cac5,
        0xfbe079b939fe053a5d32ead35d6c0b442f2efb4bfaba16d1,
        0xd7d1ad9954eada62a71046959cf3d0134798518e50d7ded7]),
    (-wendtDigits%[0x102802c3a1f891a0065c7b8d0d8c0b6322194ed41b9b,
        0x3954baecc3b24208c049ef453aba55eab4fb18c0c45ecaaf,
        0xf990e4b0196a988473de607f44c8fe0b27233209044911b1,
        0x3a345b9e5a502329ea2a4b6609efaa9fe24e62fc7919a8da,
        0xa30771e563c55d8b9d3d9bbb21e883448604f41d76500bb4,
        0x4d8f0dcd7f31f376842eb83c49563721506458f797500d68]),
    (-wendtDigits%[0x38055da8, 0x9b529a81729816258db5b9ed037997a19d6e98879fe224da,
        0x7c5c10223c272d9bd3c1c5f1727f21fa7e3d51dfa55d5b,
        0xa33e664ecd56c4187a962b5a2702595f03cfa4a10a079cfb,
        0x6708d9e42f0d1ee611a521ecbddcafdf725651d1eeb02874,
        0x603fc484bf528a192a2c262633e6a1441e2482ee64bd2d94,
        0xadaf5ef354178ea01ab1641538bfba0866f6dce6cb113d55]),
    (-wendtDigits%[0x7ee7b7eef54e6008d567b,
        0xbd8296487c03fb0505e94d0d6e6d72c0b2649a72901e37c8,
        0x22d0c1bfbe7af2442ac035947399ccb155f582f6da3323b5,
        0x37e49893bf668c1c03607eaefa53106d4ef5d5609a56455e,
        0xa78b81aed8c1cc72d20de6ade8e1c371c30b746247f2c80e,
        0x8ec002c7924141f0794383e409c6fa0ea020e3ff5d0d0e7f,
        0x7039e8ba3fb74483d998685ae4e94e8dd1b415e5d465db6d]),
    wendtDigits%[0x31bb7629d527d20378120516c0b10d782,
      0x51f76d0306428ba72e1735f6ea4bdefe506aca121edb4fd6,
      0x601bdd24f5a4e311ecdeff1b92306e31a77d3f5e4713278b,
      0x41e8a2dc2f3e865b2a65e3a487e27b06567532580f21f5d5,
      0xaa0535257014ed04c31c68c0c1b420283f2f7b84561b2b8f,
      0x1ec20505c82e358d5aa17dc90fd599e2db9a6378d773baa2,
      0x879ae8a0cdca7ebebd6d0989459082e5441d132489682a43],
    (-wendtDigits%[0x58da8a4cb0dce453db5bd8026e984a96f1acf,
        0xb8619477f12374675695bdc5a2d7ec624d97f277524b9b0b,
        0xcbe85e88deff73a2b6bd799fe471eb9c91d5bddcd989e3c6,
        0xab1e3b184f5508c5dd1c680933875e46803f446b7b05490f,
        0x15dac139ec1e2c3ac02a4640bd734aec28cd38a633b149a6,
        0xe3b9484daeea7f7f6233132725f7c3262418d84188a4d494,
        0x994139464492cd0b549386d03975ff6e02b43cc6d2ece9a4]),
    wendtDigits%[0x5f7353ed1e5e8107d7200912f005e7447357a,
      0xc84bd733f90eadbd312ed173b707f76d2b74a1fdb971f643,
      0x3c2ff15c5b68d6a634395d113246412b4e71fb7c9330b7cd,
      0x8d34ac917f656de70c635f03fddb5be5ffa7b848d415ba43,
      0x22b6ac439396ec9ce6bcb5f29c614d97391b712b3df2f82,
      0x3eb35344e6dc8feb90f5b69f22d2d94bbc8043aad3e1a4bd,
      0x30c19d0c283b3f6a5ea5a814a2bad5d266a1b97deb9e389f],
    0x0, 0x1]

private def mV1r2 : Array ℤ :=
  #[0x0, 0x0, 0x1, (-0x34230e2), 0x1078737858aa4ea22beea9,
    (-0x3160a069a674fe34c28b293d48b1), (-0xaf0fbb4b3eceb4a47f0a10b1cc951d428a22),
    (-0xca89c20456b33e6604d878f541bbcc9775507d51197ab6),
    0x10718088674af86be8af4dbf5a4b46266bf95df2e605b080b675ca2289,
    (-wendtDigits%[0xf2d249babe2cbd16e59e8e2848c2b556bd69,
        0x26c391f46e00270e290cad1e1b2487d8d5803bffc7400187,
        0x1ad55bfa85084be533f4d24fabe7f2771004aafe89481b2]),
    (-wendtDigits%[0x102802ed777db4ab1b1ecad7a00a0cdd7e1c1ae29df,
        0xda607debf5534ce4cfd71845ea31d286e682f420676a59db,
        0xbb62c264a90123678b44e434abc60050fa4b2e4f6c4f4384,
        0xc7a3947a5f21769625791534be06e205ba94183729d246b4,
        0x22ad58905c7cd113cce657488d9803c17a809599b09b7ce9,
        0x7a5eeed8190f286bb4303fa0f59c01f15ff8693f50e55dbd]),
    (-wendtDigits%[0x38055e3, 0x9a9ee9b3d4945769dfa018f34d352c99445ecdf354708952,
        0xd7b301f732d4727203d53e0ff335e040a980c21c329a6f0f,
        0xe0e4e1cffcfa8a779e80d3267e78b011f6cf048ff58ef840,
        0x7f065f7302b363739007869d2cf8efd894f699c29189c4c7,
        0xb567e1ade535be257c144bca9192822faf19f1fc8953d64c,
        0x8450ac12d6951992b666eb3854cab97ec6036cd5fdeafc8d]),
    (-wendtDigits%[0x7ee7b9378ee9a7e0b4bd,
        0x34d8ab146a6c8cc420cfef8e1dacde7d8330974fe294f9dc,
        0x8d7e9cbd105002194482c422cb711cffd795a1a0bb99ddfe,
        0x32dfa99096290648d3b4e73e7d1f19f82fa25c6756404dc8,
        0xbf331d05b1859ba77afc63c762ab9de2fe9d8c6447f44d2f,
        0xf8c9efee13827252e25c152a9ae9e44d6a7f0f2b32afa86b,
        0xc1d5edf0bf9090eee46d5880903d65ef06965024e3389afa]),
    wendtDigits%[0x31bb76aa9b2eb4f80675ddfbc821c64c,
      0xb8ebf6dd79201514c19265b0eced711cf63799a4713f5303,
      0xe99b27579b9107b593570f187b9f9c674dbcffabe51cb2b7,
      0xfe356c77c259c2f6fcdc36acd935bc9ecb47121935118557,
      0x1618e76b428b4a10c6ac72635028abb2b0fac5f695ebe091,
      0xc504c41420bbf6538bb5099017c2869affcb1269c338d409,
      0xee3b97fcf2b2913999d02dd2e1ead37857f15942ae0df3c0],
    (-wendtDigits%[0x58da8b32c34a24a71e06ce13d52c93af4366,
        0x5672256dd688d724b7abebf50e6e4e3756ee5178c0821411,
        0xb9ece4cee43c2535b3782bfdc33d8ffb1814c935fe0e9b99,
        0x2da5944475decafb00c69546d3959f61170490bf49f67e39,
        0x921c03d6ec2cb1ec75283563722bf800b349ff295c1ff65,
        0xa494c8aa2f56ba997f9f0a12da866598c6a359e3378e042c,
        0x8fcf88552ecc571fb24154fa914957f73987b16181d367bf]),
    wendtDigits%[0x5f7354e445a241646f549dabbcce48b76d64,
      0xfa383b0e3a50e473f755ab6b0b4afb2859cf3c2460e47ffc,
      0x5692e0c1951f5544af4d93c3835a50d8d389ea9101eb1178,
      0xf7f64c03538cc087f33bbdc459cf8d9bf80443bde1ae0ab2,
      0x3af3dd63132d25bd5c83d45d9dd2e94f830ca57433da4050,
      0xbc71a38aa2d121e7e93e69568c1bf1b6f0d38b27aebd08f0,
      0x331f8ce0380949044adac8ea81142b362a3288f9351e3f11],
    0x1, 0x0]

private def mV1r3 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x1, (-0x50df64c1353f58b), 0xf27355020a6692152414f,
    0x35b93d2000426d9ad46a9559512733, 0x3e27debf59124d3c8aa422883fc6b4e50efae3e2,
    (-0x50bd45e95d126ff9c85063e432d69002f3cb609b1943104c142),
    wendtDigits%[0x4a849f55449cbb730f4f4c619cca74,
      0x95c13bc73a3707fa00c5e31a9d796d46fef699faa1dec92f,
      0xc96a6de88d7a34a461da29f2eb13a603899c1875566f56b9],
    wendtDigits%[0x4f546c59354004b44576d4c074cfc019f4f8,
      0x44923d0e0be22ce498b8079be9b87530cb98590a5ed36c3b,
      0xef9d132dd2e27569859e2fc1269e87e51fee0fee3165aeee,
      0x480ef096e529b8265c6ef3fe172e38d9ed60b0868f1e2db,
      0x3c1df02580b4c32bfdf6cc8c25b499e861f712fc33ec566,
      0x9d5b180570c415fbbd14eb25f6725d92f4aa5f3bcd2b64b2],
    wendtDigits%[0x1, 0x131238e4f26b7b33adfd20eeed813df9ab1a7df5b74e09b7,
      0x5163901cef774b4acf907e80ed46fb3a20dabbcc6e4b8e75,
      0x96bc73737316969d83a8661d4be027d2a612d050cdb7b8ae,
      0x28321c37218b2fdb7015f20fef24f9682bb9b01a6effb49b,
      0x64a4e8d022d6e06103e6a113bb604fbdce0ac81c56be96c6,
      0x8934d9abb2551751b828a193e372c266a9bbb39bc2ec1cfd],
    wendtDigits%[0x26f1f7db00eeda, 0xe1c22cc8622f59773676144092e83e83cf2d20713c0daaea,
      0xccc555ebe3d09492b8917e8ab9b1a541409eb562400a95ef,
      0xacd6f0a0b5f1ac3d3cb3daa2bb5055875ac8561366b13b18,
      0x1a7d3a8812c6753910cbd34f99f702bb716403f5a445c9b7,
      0x2b1deafcc4a94a8d04d96cceca755c985587a0ee4fe0aaa,
      0x74a41efd1b44d084a7d73a62b5e40f5e8d11fd5563cbac2d],
    (-wendtDigits%[0xf4315ace9c8d11c66d0a81c36,
        0xf9c253efe70e24a2143c439a3cff039ed3635b8f31e69e82,
        0x64f84ade1335020860810ed14de041b4ff2170458c962211,
        0xecdeb6b85d5bb5972fe084bc8db7bd4d641a6b2053dff664,
        0xae94fa657b5c2012f08bb6a8b8e2a89b0ff9fd6202630928,
        0xee794edb46f9a5e6d0582cbe1173a855d9d3657e9f0b222d,
        0xec4ec047df6af1c16fd11b151a28f5b487b4585e75e5d821]),
    wendtDigits%[0x1b448de57d8abf0a49ca783e061a64,
      0xfe97bf1f1efa624d35cbae1cb2b84961b7de9550c64504a6,
      0x320c9ecc7e9030fe87127e8c38e5ec4ab93c2552d6d8860,
      0x276bf92edddd1a85e714d96e808942797859f54f92a7ffdb,
      0xea3eabe9f8cf0a0a47392d7111cd6f17f781379be7a8bcd7,
      0xae500cefd366cdd0e19a97197ac1f294c04c3589047190bb,
      0x8eda446a12ed311580e9418633c33e9811e44a47d9857ef4],
    (-wendtDigits%[0x1d4ad109863bc215b6b505aa89430a,
        0x9d9439f8e1d7e1956d54a3603205170c3b1d3c6f466b92c6,
        0x91cb305735be69f07ec034e24264caea38f1305b3050f960,
        0x299247fbcd788552860832c4487143a37e553c5e9bd919ef,
        0xe2dd4b6f976942b88c52e4186faaf38146eaffccf9692ee9,
        0x46cb520d7e259441e7df61df1566ce227aca3f3e27704876,
        0x4fbe317a9cc7af93210e80adc896b4d33bef55535c252735]),
    (-0x1), (-0x1)]

private def mV1r4 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x1, (-0x2ff7867), (-0xaa0f7e0b924ad27),
    (-0xc4c094565333d9dc03c8fa1a5), 0xff940163c11e5810915ce5c68fc38af2d976,
    (-wendtDigits%[0xebe283a446a67b1, 0xd2f3c5b346e75cf82a73635e8954ef1b169b64ea02facb2e,
        0x2d641429eeab2f84d0670db1ad5fb11e0925595b739b1ca2]),
    (-wendtDigits%[0xfb1dbecca21b19d87193f,
        0x2121b0d573e78df2fe3b1e31d7885c1099cf5602f7ca6db4,
        0x46e188e828f9e33b25e1a57817b08a73d3de54583485cfe1,
        0x5287b0cffb765d6ac413ae84bdc449a932ef854aa77f1cac,
        0x6d6093fa12d0f9c21199183ed0c8450491370d273fad73ca,
        0xfb1ce06e85daf97534350c9aa84b2c1e5cd7dace6c4aec5]),
    (-wendtDigits%[0x366bae955d226fbd0fe08e36be7680a809,
        0x36d57c8b273da6e31255e60225e85633d5ce119f6e65bb1f,
        0x7dfe558b7dd3276b02ae400f46c6992e07ed007231382528,
        0x5d3fa042936dc1ce81d0e172bf14c5d9b5c08ac9f07f683b,
        0xb539616b38f3e0b0d4b4af16419de291b2d41dffa7a34bf2,
        0xe8295fc2272bbf489e4ad94aa64bdd21074ae746eaddf85a]),
    (-wendtDigits%[0x7b47a7bce59d6b2d982a7a1dcf44aadf67ed90bd8951b4a,
        0xefabb98626a1d1bbf46885a0f4538605143396f016848ff1,
        0xed9dfa0d5f9ddc6b2319720471a6201bcc50e89439684966,
        0xa65ef6127ab0e146735e88a96c3a20cbb8a87b96e2903120,
        0x792dd7f6c672440632c1448ac45a940d62315147d9a993e4,
        0x95906278d95de55ed4cea25e9d00c42a3e757bb42f07bc22]),
    wendtDigits%[0x304fc4649ff, 0x70e382d8e7aa5082cd92b9848a276e15c620c24ef6d15218,
      0x118a496e75b16c76c26806872024aa493f679c3f481dd9d2,
      0x8a7c9e8a2955661209699147bcc77b02dac11dfccba81949,
      0x51a138a491377b8e1624cd8ab43216a8254efe5a5aebca44,
      0xa5e8f5a2f2f75f0b43367f20dc24b822813b6f3756e24323,
      0xe0dfa9515f5a5619be990c3c3da98fa4b97c3d4173dc04f2],
    (-wendtDigits%[0x5650bfcb1f746f1, 0x71cd38c5f53c87aff1397fe7613e93d55da276ce1007835f,
        0x4d64ddd4c9de2dda76ee19f138019fe2d480c2677553c811,
        0xab980c8b6d861b6f872030f6ff828813d079394c831eb962,
        0x5c3e778f1fea9d782694df195efa05989757a93a0dfdc53a,
        0x7410c164913883dd031b2d2d209065092b38b6824af5b462,
        0xf29a26424e489eca42af3294f50ffe73eb1bd2d2f9a584c]),
    wendtDigits%[0x5cb94b3ce4b3af9, 0xc2fd08467b0ff79e4322cbc5ababa43c9d7a66c006631f19,
      0xe9917f6ad34f5ba439a5e270807b440dd377b123d57e0d5c,
      0x5dd37c562ec3beb047e98d5ced3cd2ac55d2ba9b1aa16e59,
      0x66a208c2150d1f54483d2aaacc98ada7c92c81f327c62efd,
      0x1d634cb0c1067ee5166e117dcace03a1a0b3e876cdb1a681,
      0xa42a2c7d6164c5dee27d996ec149bd036765bb6028775056],
    0x0, 0x1]

private def mV1r5 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x38b9d8a63, 0x41a11d2c275c39a7e93,
    (-0x554063187f8e707b51505b718e6e22),
    wendtDigits%[0x4eaebaef2, 0x56ff0f017abf9110519af7995a6b08780631e2ec84c23200,
      0xbbe838d71d6bba18101a8d340a56ed976b16b3449dc4337e],
    wendtDigits%[0x53c35ef5d64785a, 0xf8aeb226ef9d88a842303adcdfe6777a4d768e3b431809b9,
      0x158e8849d45bf6b8d5f315698c8fd24a78d4a5fbde0762a3,
      0xd31f3e65d6374345bfb82109b7436c9d6ede9930a5f2b357,
      0x37e6cbfe3bc57a6a3c871ae6e77d18722bb33be82ebf941a,
      0xb324b7a815d84562f2bfc63985970c49fd51ef8a4453bc0b],
    wendtDigits%[0x122719598edc08ad78d474ef662c,
      0x6bff96d37119977a7d87d7401b1b105951de8f5281a43251,
      0xefea398cadecf3bd66ef3d4b251b61c2deb69c4d9612112b,
      0x58395d00e7d002caa866a5bcb4601a4c0bd24f13c23af0fb,
      0x5bc4a3e52a0420797244e0607e9b988b022ed8af3b81313e,
      0xf5eb87214152b955460e8146ce21a16bfda0419128e9cd1a],
    wendtDigits%[0x291f253ebaba5c54cfe9babb053669c9542ebb523,
      0x6f0c80b0d5755c291670dc3a8d2582842c7cfe6a837ccd86,
      0xefb3bc0486b74fd4c57e45fc26a96b2aadca083c47216e57,
      0xb183341c05aa7a756d98a0d243bee43698633688b7e3eacc,
      0xed70ae6dc1ef2e150becf0ea33f92a718cfdab4fbeb84dcd,
      0x97b5578b3158cba92dcd598fdf52a374f47c5c29e5535e28],
    (-wendtDigits%[0x101d6, 0xf2e7d686d74cddc0608dcfb94df3525dd5ccc984fad5ba14,
        0xbff28a37dfdaa0249ce15b57ccafeb5fde0256a8800a1bc1,
        0x79495f11dd6547e6d82282bb216c138c88c382058ef7bf59,
        0x62b54f93970f18393294d14c91734278af048e3d374d7251,
        0x3409008729856170ae0416d328ebee450a8aadbf5a6c90e2,
        0xaf703887b92fb2a59272992b3732c5caaf29aec73ed7fc40]),
    wendtDigits%[0x1ccaaa9fd, 0x9a62633be90786871e897c55027d84d1c341c6ce5eee2900,
      0x6694df634de5d3b7ef6884a247f41a4ea9c22d0e98e643cd,
      0x8fca596e66326f515fc0ef10cb18d8e3ee2e9e149f5dce8f,
      0xaae411fc19fdcf8c6299176b216e7d1e2d046a4400c551d9,
      0xbc486f915446982c10b6fdc275ed91f6a227eba90923f7a1,
      0x6b8b070e612e8662325cffafbab1bf2ab3a029772eec923a],
    (-wendtDigits%[0x1eede463e, 0xdc388715612cf8f0a311646679decede433943f13a68877f,
        0x1a7ff2fff6240ed1d92a9ae5f9b0de661d7dc04cd4fdcc41,
        0xcc55ee569f362da111ef7ca635c41153ec2ecf9f7fd90b9a,
        0x67c637fadae6cc9a86f9efcc7e69be16e4352be95cc88614,
        0xc6e83fea53b1e21da7032bf86c0f42559b630e5dca15a879,
        0xde3a76cff37443a887bc13b98ad1df89fc301c804827c1f2]),
    0x1, 0x0]

private def mV1r6 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x1282e29de7d, (-0x180bbd14035f63dbd3672f),
    wendtDigits%[0x1, 0x6316a059dc76a49588376412b871413ca68821fe6ad67975,
      0x96119a049b88acd859d30805a68606641171e5cb867389c6],
    wendtDigits%[0x17a0451, 0xf4d9eabfe0355e1628444c3b7e47394ba93769fd41c5cf63,
      0x8c1a151a73c1d4d0ffbd12d1d127d757530ae91662394197,
      0x8a3daca0938bd58f99da003696675dd268d3d5ce4dad04b7,
      0x42ebcbacb5ce35b44d19cd418f329c78828c7011578d3071,
      0xeca470b07b4ae48e64574d4227aca7c83e3801304b0e85a8],
    wendtDigits%[0x51ec0223318031b64be,
      0xdfc666318f4418a7e3374a07c08e736a2b4f230342e24ef6,
      0xfb9ce379a792769ea2828f79c2d70eb7a461a684ef4fe631,
      0x90f5529ca674f9f0e8ba640300c4cb720510c2dddd187ce5,
      0xb5e913ef1e933905dfc31fcca08b6f053c30279736bf5b17,
      0xecf6a13680aff75d2ebe5c88af980fad719932a378800501],
    wendtDigits%[0xb994373cb454293a37b79331f7e8bb68,
      0x2031d87e74c46ed9a0f138750ac33cc32b11034547649c8,
      0x6d8f3efc8c80beb9e0bcc8cf9fe629b725a18a9d0f717a5e,
      0x6881644187a3a2843311f4d92d839a2c9e103114a5b4a7c0,
      0xedf3acc562d57ad98dba146d53e93c87d990285f21492bf2,
      0xa31ac8374aac3ef10d54b81cb31c169c0417d9be8d6a42e4],
    (-wendtDigits%[0x48b9c6533d8cef3a9e92d554242364c11c3a88960a74,
        0xfa72745ded432c788068b7c20f385679b34dacd2f37f39c6,
        0x2063c8b80505d8dfc38ca7644dfcb6283c11de81f92373a7,
        0x3a6a2758fa4e66a2f591161d8374d5a03f21df66253b7efc,
        0x1a5ada82fcfff5d29260b3f71b18430f2839c1644a91abbf,
        0xad55e246290a452fa66fb115ff6819fc44a4955348ed338]),
    wendtDigits%[0x81ef4376409911431edfb803686785ecdcdb291aa1fcab58,
      0x6cdb66e3f1e636fab540331e5d63b8dc01fa8a57cf8002f9,
      0xc149a39eb4c902e59b3254c4306995774c6db52d366e4cd7,
      0x9e02cbdc4b8b40be47207a69aa524ab812ffc7019d39377a,
      0x1a18bbbb6d9668654479c732172968cbf91daf44b9502867,
      0xcfb415c742d0b96a26d1f6e27b2c9975cbe70b34732bdf93],
    (-wendtDigits%[0x8b94da09d844c71ff2cdfdfac4dadbd3b5c7c288d0959bba,
        0xffb7e81eeaf60bac459263c4bd3c8e52edccc35d33078de2,
        0x4aa5ebc75f1b0c29bd7f674f0537a56094f37438bcd2d566,
        0x7e55528296ecc0d1ef671837b302aba704ca3c9798638b8f,
        0x15db535ce5b0c5fcf774a8287e0ab03c99da9a58d49c61bf,
        0x897ac2f89f70455a9a147cce7683a9a8d494e95de80077e5]),
    (-0x1), (-0x1)]

private def mV1r7 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0x14c8a4004cea),
    wendtDigits%[0x132ea9f21b059480ab10f1b51ffe90fff67415c,
      0xc6cc19aa9d5744abd6af038e3222dd8ffa99880e5b4b4419],
    wendtDigits%[0x146bc05d2cb1aaf19b2ee98f597679815aa4dc0e9343b,
      0xf7c18ad444bedcee23f960cff4cd022ac5537de7f71814df,
      0x66e8407fe09ac1da00d782fdd0670b40fee3e1c40465fad2,
      0x138d600d22dee781da39e1f49acc852cd76fff6b6c52b26b,
      0xccd402a69646f191365f1f819c1ecf5f6f91cd9bb396fad7],
    wendtDigits%[0x46cee8f9a, 0x587f9ce6a860f84bb117badfac722b32b1a66ea50cda8279,
      0x841d580e31f51615f63f18c67ed9f776c17e2dc0a4632302,
      0x17999b3e3c1c75372063700701b7aa8dacbb74c8ca260690,
      0xad48d2e73682510a4ce890f786a2ba907e4ec44bfb5df221,
      0xae08d1d66514cf9cc0322115c17766d536b5dd2fbb3b96bb],
    wendtDigits%[0xa0672ba521c268d2a3f083,
      0x845c79b27739d97035a0516fa5101fc698e1e226bfed07d0,
      0xd36103a08cdd1fdc12bb035165c51a154b1d88624e72d81b,
      0x8ddd0ecd6919d326b849c4841a729cc0f0a895bdd90d7a2,
      0x1723f48231b9854ce3fa64a709b5f2f774b96e7aacd7efc3,
      0x92195fe455644111ad16455af2c972bccfead59099c11087],
    (-wendtDigits%[0x3edc0e45e1f169d6c3572d3c0764c7fc3b,
        0xfd4764e209d52091dbcf60d5d93dba98efca5d467165d412,
        0xf56502b699ec5a44258a923d70bc03736b6b3de1b65cb71b,
        0x861fe125b53b6bbc2a83ff374b30db820e9180a58a51ce4c,
        0x3172e6e1a70d264d05bdb8c06553d2a7b4f4fae67cb1bdfa,
        0xa1b332e44807b071a29d2bff0987495a68b6871b0e871b49]),
    wendtDigits%[0x704eb671852f31c2cb50935542c5a5d99b4cd6,
      0x8d5799eb0e19fd345beb83cb3767cf23a7ccca84b8598309,
      0x62f58a6d569629247cc480db6577f16d56e38815264bffd7,
      0x4ba83fa7f6f20892d94ea7c4a8b3f645db307bb6d198e365,
      0xbb9a3d245830e6772d72b6a98f74809fe01ac003d262c306,
      0x5e4f035241e812afc7c1d35ab74b8ec438c4203147e4a3d0],
    (-wendtDigits%[0x78a545b7591eca64853da246e14940f34bdc3e,
        0x375e05fd0a9beef1bb89e54d48ab6bc4fbe3904c7565fc0c,
        0xac0e581bb1acd3630d2f6f3de4a450555c1bad9a03d15ef7,
        0xd65b56a0d2b92e4714ff5d6bff8c0b55f4759a04f6d4aa97,
        0xb3fc66aa09ef3b1e6bf5a5e605c5f24ea45e24b274ebf4e7,
        0x7318ae2636f4579f4680d0794c3229fe6a41f8af1f52bdff]),
    0x0, 0x1]

private def mV1r8 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1,
    (-wendtDigits%[0xec462ff82bc78278613b1b70f68,
        0xec453425b8c96a8c527aa5b5983d026eb73dfdca13473ad2]),
    (-wendtDigits%[0xfb87dabf5fb3e5fede8b5e9cdd0690a78,
        0x16c47c27da0c1b8c209b2b5742e7abc33b3bddd1ec8a522f,
        0xa29da8eb1976242a1081167eba14c30830668a96e9d5a659,
        0xda901cebebd37e5b422d4b24438be6c497c567137fee1b3e,
        0xa52b922a7b637f741d71e9b86d5622964f83b79a0cfc3173]),
    (-wendtDigits%[0x3682ad6ac5d8712e2fd113e1ffbcac98482355273e5e2a,
        0xacb82b02572b1354f6ba2ac688909fe62372f4461369a7f5,
        0x41d5a8cff1504027d9bbd07e614c8fdcab4a5519cc557f31,
        0x3f18547e804f5cd2970ac9e04c94c8d495cbe0ae2826faa8,
        0x6cd3d1306ae974bb38c883a09df38a54eb9930ba8e9ec21]),
    (-wendtDigits%[0x7b7bbf45fd6, 0x324c4048b0e80c4b34885d349d41db1b58ad79635a7c2a57,
        0x29a3f46c540d2457abef4afd7cd982265462c4602731c161,
        0x4cd3efcb3ba8f7a0e767d83901a1f708f5413222c9a9cb4b,
        0xb564ab1280bd78211ba789d60c7f37d694a2df98a2b62f9,
        0x2752b88c2d61455bfcbc387d3cb6da8425a6e5d73aea1c5c]),
    wendtDigits%[0x30642e64f32006609c17f29,
      0xe2457290e8998a8d68315a3854347321cf17cb079c2f24e0,
      0x2901b70ff76a07b878d04b037e025c0fa8c12bd97320ca84,
      0x9eb1ef8a08366c6161a953c4e93b49d3f68d28ccdc35385c,
      0x1a6b44c906511f7c7b2edb1d85d08ffb97d96150707475f1,
      0x6cf2d7e652e1ed86a4fcb2874e4b6745e81f5298de7dffe0],
    (-wendtDigits%[0x567538c6ed9a510d4d10c7d2570,
        0x298c63e3e5ac60bb5aa7a38a1e478ad61de3978e819c60e9,
        0x30ccb969c4bdbab9f5013557566984638ad55eba61ac69d9,
        0xd572dc836b3f3593774dc90c2ff77456734976120ab246f2,
        0xf9a48c198b2a2ffb482e07df5f04fbf888f92ced124a70ed,
        0x6cc5393b3348c4e308c1fa5a6fadf118d121d074ff1ec8fd]),
    wendtDigits%[0x5ce0796f0e350b2e127588d1447,
      0x69358dd98b962d8050ae7db66ea4c199f8231c35f4fd3b5d,
      0xb6e61db2bead695acf84b027e10afc4271de9c80618067c5,
      0xb7397b0265c144241ab6cdd08fb8f570f09ad172a7bece71,
      0xca0d88dd73d387d154a743b7e13ba07a0d26e2b69531a3df,
      0x150bfa5b6e41003505ff9bd059f3a883d72707c1f53eff3],
    0x1, 0x0]

private def mV1r9 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1,
    wendtDigits%[0x11087bd, 0x5ba38dcc26f0dd43ae27f504622f831daec445d9c482edef,
      0x8c3263e17efa8c8a95e9a981d8ce0bd1c68be249533dc449,
      0xa947c3ab7297741fdd540abc87c721dfb6997981cb347e46],
    wendtDigits%[0x3b0fb64bb35e9f92b47,
      0xf57b394a3f1c1af1a97bb0dc1897f93154d4da65ab0001e8,
      0x329db926cf36ac28b23eac08f276f4ab97388f6ac7253baa,
      0xbf62202e1b20958fb2de738a5b7b61f6ee424f766bb4940b],
    wendtDigits%[0x85caeb156d7670efc8d6a39352050a66,
      0x6f9cf7b91f6da3737d454a62a36c9c57b0b98a38b8945a0c,
      0xd5593f2eeb723d60771908ebe6dda70f4c390d7b15a963b6,
      0x2df08838ae3441254816e38b517ddd304842089fbe74c501],
    (-wendtDigits%[0x346e6f0c747b8cef13599b3c0a50c3cdb0135b0d45bb,
        0x6c4ecc3e9697bf77b51807feb921ee6b0130dab115a1e05e,
        0x4eecbfcd1e5bb2eb0fbe6400d6e0b3feb2806c88b179eff9,
        0xe220aa82eb3d6523d8b0d8bee26ddbaaef814ce0ed938073]),
    wendtDigits%[0x5dad0f14d9735bc152ff634db15f518b9f429f22c6c1f895,
      0x3e32f7963b2ba21290e7ab3226f18de7e954373c976af11e,
      0x1e2f26d4410e72cfa6b38b644a44c8f717021b514d1220ab,
      0x26296c3c90902fd4e7bf8c01ba4ab85242b575c574e26f7a],
    (-wendtDigits%[0x64a18073c5c0c953fc199c5637c29db954c6888e84df3c74,
        0xc7ad64b9db236418539af76b8fb219a7105abf587e2b93bb,
        0x39ff9f5a92017e1bc0c0314a328a6c52f17ca99685f058cc,
        0x388793ad33439dc883cb70a030f3e438888ec17cfb9cb405]),
    (-0x1), (-0x1)]

private def mV1r10 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x377aa17f30f7e,
    0x7dad709f0f84be9cb54f9b4f70, (-0x31404ce756f3d418d247404f24fb6a4cb6a424),
    0x57fe7edbd2ff75f09c104ad2cab4fe904b60bd4cd4,
    (-0x5e86f23ae34bcae538f64c69db1c4d03c4d8d1689c), 0x0, 0x1]

private def mV1r11 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x243ebb79a7ba21,
    (-0xe34330f150d437ae93b077cf2), 0x19609472b758fae1ddbc2469ebfe54,
    (-0x1b42e8fb7664bd6ee104e0101d9b0c), 0x1, 0x0]

private def mV1r12 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0x6452997f4266),
    0xb33d902f476d8571, (-0xc08c471e59e0f531), (-0x1), (-0x1)]

private def mV1r13 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0x1c964),
    0x1eb5b, 0x0, 0x1]

private def mV1r14 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0x3),
    0x1, 0x0]

private def mV1r15 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1,
    (-0x1), (-0x1)]

private def mV1r16 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x1]

private def mV1r17 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1,
    0x0]

private def mV1 : Array (Array ℤ) :=
  #[mV1r0, mV1r1, mV1r2, mV1r3, mV1r4, mV1r5, mV1r6, mV1r7, mV1r8, mV1r9, mV1r10, mV1r11,
    mV1r12, mV1r13, mV1r14, mV1r15, mV1r16, mV1r17]

private def iU1r0 : Array ℤ :=
  #[0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0]

private def iU1r1 : Array ℤ :=
  #[0x12, (-0x11), (-0x1a0), 0x54b8f634c, (-0x1ac3bb672530ba707fd10bb6),
    0x503d03f68dd4db4f7702304f5aace2, 0x11c798dd81be14308346caaf5d5daad43cb55b2,
    0x1491fd8601850be31191f5d22cc950fe23516b2c5c00a62b2,
    (-wendtDigits%[0x1ab870a15673, 0x59189216f1755720175c44544851dad94f10004dcc9d9b20]),
    wendtDigits%[0x83873c1c3e980eaf0691790eab831622c67e7b,
      0x3ec18f8091f371e81b50b1da1859f40d8ac21c8632a01c9,
      0xcacc8c357b2eaa7eac12e7a5ce894268437e293cb5f45a90],
    wendtDigits%[0x3c8cb9b79ff2eb1bb62fd9b4ed7891043a3b22453f7,
      0xc771aaad9f9496a375ea72c0e50b75f5384ee3e2c7d83222,
      0xb876e6a43ec8f4aaa183468cefa3f4a6d4b66adb1a891014,
      0x9be3cf12800ae33b7536776d6b9cc625b9bfdbf6def24fb,
      0xb241402f43ca5808222f590f1d4333d5eb06626d2ffcf426,
      0x9b0857ea8a2171eb7afe07742ceac247f1e48517d7beb4aa],
    wendtDigits%[0xd1f3d29, 0x8b111d4b2b48574b84d2536210ca4fe7887bbd4e9f8355ff,
      0x9f12a5695f9e2d91477f0f5e564b4fa29d078a0f5493c7c6,
      0xcff9cb0e630bdcd6c26604c3a3dbc430784945f6ec332363,
      0xd4b707c9bb85a06b95de048356f73f50ddfddd4a9205c97b,
      0x22e169b809cc0004402f54a8670a7f7d6757e7fb71cbc99b,
      0x4fca28116a81cce4d3a784b20dbab0d58af05b5f31c09a34],
    wendtDigits%[0x9e89423c8d6ba925aa64,
      0xa1eee70aa23fce60158c0eda6d4778c1b6c1b5b37ec0b0b7,
      0x980b7d74c1049fba4c188863b59c4222654174cffe470d78,
      0xb616ddbe39431b94a09bfad0919e3a710b959f0d35554244,
      0x7786123e63627fcf449d1e634c89f96d9763cda883027e5a,
      0xe3cbd6b540a54d760b06ba0573ca5e06bab216c75e8831fa,
      0xd16fda6b0daf3cb5f1b1b59e10830740eb84a945b6ba956c],
    (-wendtDigits%[0x1f1ff26c113f848d74e5c46809c678,
        0x571bf2e1f20f5ba0d4b284c3826e17bafe4debe8223d2d4f,
        0xaabf4e4c0c6af47f3f106b5b90b9e789cf47ec1ecd60a2b1,
        0x862b73ccd1aaff25600b784291f896232d019f5b7439baed,
        0x5399ecf298a0f79e646420c6b113d0b4e0947fc611aaa8c3,
        0xa87d871e1d7f7356c06466fe22f497b1c5556e74afc398f,
        0xb8e8fbfd2d2b44a64664d129f593dcd324857e4485f16210]),
    wendtDigits%[0x1bcded4a8c457072d5289cbcca31bcf44a,
      0x206438e68699622cd434a4825b837b95b98a9532a3e8ed4e,
      0x24adb4a39649cd4056fb0550f55fe0c68a9dbfa31cfe35f3,
      0xadf4c2486bf919dae3bc971a7ffdea3e294332285eb6446c,
      0xdea0a88f826fed1e30af1ca29e90fa2abad00571637eb6fe,
      0x27d76bfcabd811c32b21697756d8bd348882bf7483533394,
      0xfafe7a868bab05ee249d3c3c5f6622bf356ab99fbee22100],
    (-wendtDigits%[0x9f4cbcbf0a8f4aa2b39ee76234d3f37c5,
        0x3c4779863630a14a0594cb006493e3bdd5046992cb900f29,
        0xbf41ec2720a97167dc67fb921acf272ef752d42d0d23fcfa,
        0x18b39d8a078cbe9c81ebf2a37ef5104795648bfa2a9920b3,
        0x9d66f7ce9c7ad9ceda38a899f5277da463b3679d9d729c16,
        0xe1f5187505e0b95523f88ad24114acf4f379b1e52cdac60d,
        0x29a814aafe84b46a7733b331434d5a0e08bb4710fb88fb0]),
    0x0, 0x0]

private def iU1r2 : Array ℤ :=
  #[0x99, (-0x90), (-0xdd0), 0x2d0242cc06, (-0xe37fb8ecbc1e30bc3e70e38b),
    0x2aa06a1afb591482373929aa282bd81, 0x9720935acecfab9c5bd9bad2999c2c0c0405869,
    0xaed8eaf30ceae50a1558a97a7caf30702c340ef90e05846e9,
    (-wendtDigits%[0xe31fbd5b5ed4, 0x7550d9c304656490c69044cc66b7c437200802954b3ba690]),
    wendtDigits%[0x45dfd7ef0140c7ccfb7d484fcb1da3c27973315,
      0xa156d43c4d8954834e82de7bdcefc9a731b71f274ae50f33,
      0x3bcaa7c6970ca934b6a0b1015b8eb4763db05e840a9d01c8],
    wendtDigits%[0x202ac2a98cf90ce6b8c96ba81e280d0a3eef6a34c9ba,
      0x1f462ac3cc6f006d6a48cf679ae16aa45e9e9107a2adaa27,
      0x1ff2a87415ac1faa5cdbd7adf4f19f8a100e8c46618d08aa,
      0x52d10601d405c8b79644ef72212b49440aadecdb2670ba5b,
      0x6b2aa191c037ec452292750078bb389a4db644a017e61b48,
      0x25c6eb49961c4851956f3f5b7dcb736388166b4aa9d4ffa5],
    wendtDigits%[0x6f8987e1, 0x1e1178feefe6e601e8fbc4c18eb7a730081bc91c4bdc5afc,
      0xc81e7dffacc08352dfb802a1dd8024e636c015824ee82219,
      0xe7cb3dfa49e4d5217463287ef0cc039bfe6ed2b2d7b2acd0,
      0x9013c232b9efd39279df265c63359a2f5eedd8f9d9313096,
      0xa87c029c5346002421924f976bd93ba9ee6b33d9474431a8,
      0x26365494094f4d99070fe7e974b2df171cfb08a926e51eba],
    wendtDigits%[0x5438eb302b2131dc02857,
      0x606eabda631e5a30b7267e40a0df826e916e8875b565de18,
      0x8c61aa6068a74daf86d0874f87b032245cac60e7f15bf282,
      0xbc25cd0e6ba6a6f552dd3ecd5c0f0c0e277c7f04554b345,
      0xf7f39b124cc53e61c737824c0a94c82386d0541859953204,
      0x9044a104a57d126b5db92d2e58381f3932e9c19ea385a8d3,
      0xf436c08df451840a866687bf8c59bda7d1e79ed09131f616],
    (-wendtDigits%[0x1088f8c96929be6b261a105745316fe,
        0xe46d908089828ad70fed687dd4a7c9b57196553523080125,
        0x2b5a1986698d1e39980b908a4e2c301361e35705d1b566e4,
        0xf471584cf62d78bdb0617e35d8c0fc2afe8dca895beab4e1,
        0x469c5e0e115838c255531698e1286e0174ee3e13962a9a79,
        0xd982afc7ffabb546163556b70291f09670d562adfd5fe945,
        0xa3bc5de7ffefc7855658f1e4a768d502b66eb1467283c188]),
    wendtDigits%[0xec5660f9a84e3bd013d93444b6a6c61c76,
      0x1353e3a77817c27d0bbf765409dd9a78a919f42e713be118,
      0x37c47f6e7d7350a2e355ad3025aef6979a3cdcea7670ca97,
      0x46a0736795c55bc48fc304613fee47105ebb2a57250d459d,
      0x645598c3d4b75f809dd0736643d04e6b33e82e43cdb51370,
      0x52a715e3b4ac96faee9c00766232483e88575b5e5c433672,
      0x55731177a32db268373880012ae42759460b29cdd6821880],
    (-wendtDigits%[0x54a0c4457d9c1fa66f6c6aec2c10995a0c,
        0x805f88f4cc9d5af52f70bd8356e90fcd92a5815fc24880e2,
        0xd9b0574c95a043f2d173da59e3e0cd0f36400b7eefb1e64d,
        0xd1f6bb15402c543250558e6db7230a6075d6a5ce6a1595f6,
        0xb9eb3a5c32143b5e3ee1991ca3cfabf54f74f0bbba4e2ec2,
        0x80a34fe2b1f62753b1c09bfb292fbe22158a681bfd43936e,
        0x96214afad7367fd88f5377322bc117d774a37dc105a0c558]),
    0x0, 0x0]

private def iU1r3 : Array ℤ :=
  #[0x330, (-0x2fd), (-0x497a), 0xef6d79a164, (-0x4ba3249ad9aec252cabda5516),
    0xe2c15aa975ffa904764c0efaf469dc5, 0x323ee976533e0d6a726ae29c6cdcbf6209b26e4d,
    0x3a21cd7683441cfb258fe4f6392a206995c98714fe23b6b6cd,
    (-wendtDigits%[0x4b833b37fedf0, 0xaf94c74bab33bda23e84b2a0b8943e092539d2cc39fd84d0]),
    wendtDigits%[0x173b3a355eba9ddcc1729e6afb636ee6af69003b,
      0x252d54220ec37a7559d8ef9e9bc65c3f85dd8268017f56c0,
      0xe883ac69f9aa90725a9837b5a25bfb0ac52ca9acf1d74ae8],
    wendtDigits%[0xab1d62b00b82d15a18c650486421f1a57c5fc25978e2,
      0x31f0ce44b27149dbac5eec17d97d8984ca0c4f33d8047d8b,
      0x52a1c8ee2384bdc05f61671268db90d1d9f64b92c642b35a,
      0x6e4bd72ef76c3a5fbf605fe38a40c6117dd02e83274ee618,
      0x443bc980c3407378770a94a2ba38bd916d07653cdf4e8acb,
      0xcf14e6017a3c5dc38ba0f0b1fd64cf4e5708e07653e1d979],
    wendtDigits%[0x251548275, 0x9bea7a18073f14d59c5db9ea9742a5cb6ea644499df4ad81,
      0x3d74a3eac1fe4588e1f47ad914ed2e1e4c9d86edb2eec083,
      0x6dad8f23bbe5a19b6348e6bda01aaaed8832faa8e124b289,
      0x5d34dc9ed58da4d17795ddf70deb6738f59d56bb2f96f5f0,
      0x8d37dcd71f16ff6634b738d8d57e058a6850019039a23350,
      0xf3726fba356388305c2e913350fb88e994b5b8a476858c22],
    wendtDigits%[0x1c006d1b9bcbf45201ec0d,
      0x4bf9fb4ff49bb1a480678b736ca2c44a1f60e221ec3797e9,
      0x9a21bf32232391fd81b0e9dbec0ace2c20ec6d2407126a87,
      0x809d441110fc980693f09b95b90c7b2cf71d40278b46328c,
      0x10cedec2505a8de33741fbed32a7dbab5b4f4a3665afb88c,
      0xe4a205fba4fbcee11338789609f51feafaedc20339896d91,
      0xf8c7caf31a0e045709e51e85f9d8b73b1fe844adb88b2fee],
    (-wendtDigits%[0x57f5972ad87cecd2f013194b0ff02fc,
        0xa58810134303493823bf1b0040b81285ce8476160b08116f,
        0xa9dec9649d2006039a8f84ada05bfc598323ba747bd4207c,
        0xa133a0c6169dec8d1287f9551be9ee75178f3219883e2e67,
        0x3767edb63f457266ea529d3b3836cf78463cfcb4bc791123,
        0xc653a93e9b875b991fde4e8484888c859158348a9ae774ab,
        0x7ebb125981d6e4500a93d0cf1efe52cf45479a439de679a8]),
    wendtDigits%[0x4e936a5c091f6372f7276cec2e742cb96df,
      0xcaa155c03292a15e084cb863ee6fd21d1bd814bf11cd2f68,
      0x31dcae9a32672878937ba9c4104e52ca3e4cc328736c53b6,
      0xa9baf732616ab4496ea5af3c423c5844933b6af2ad3e514b,
      0x73f12ad3447996d72d8dec717bc34b38c063ec4d6d490ed7,
      0x809b627d51005604ad663ea9285384f0f0805a0a1b96e1a9,
      0x3347a07313f974a37c0af2d64620f8ef2eea44a493459a80],
    (-wendtDigits%[0x1c22f3ef0cf8a876c0be42b06b45308e8ef,
        0x5698b7ca88dc90fd7166df581e46735bf7b0583067dfd289,
        0x8cbb2b35d011bef899b007f8f5d9d88a3281727edee62152,
        0x7b3c0fc13dde72270f5af166956e2e190d46c8146e337278,
        0x73212eb711b9714523c7d1d240e064cbdafea2b4aa21c416,
        0xc1442149b9679cca7d52b1e323014335eee27501ed9ba560,
        0xb79b0025663bc3a1b91d47e33c687a57ceb366430666a0b8]),
    0x0, 0x0]

private def iU1r4 : Array ℤ :=
  #[0xbf4, (-0xb28), (-0x112b9), 0x37f331f53e0, (-0x11acd27a6180a99216726c63e0),
    0x34fd1a0d778995f0fd60bfeb4cfeff84, 0xbbdd572d16c0101e4ed62de1a6582a82d35b0724,
    0xd959cd4b89cf000497e9c220f05a8ee64d7fe8302809748124,
    (-wendtDigits%[0x11a55d701295b8, 0x8755c9392b1583eca71e354e81925734b7471b7accb8f240]),
    wendtDigits%[0x56dc2e31c61e8c17af8de722e3451cdd5e361de1,
      0xb09e8c9fef364bce9e96860e68ded413969cf198eae7465c,
      0x4f55f6e0d41ffa3218e12e0ceb490b1b12e8100374f2f320],
    wendtDigits%[0x27fc8a22fb13a289debd1154eb39cf6d8249dc4d228c1,
      0xede586740838c3f21df6002311fc1d1a4482734931f5e47b,
      0xe047f57a36d2a656ad9c416692a16ba8a5ef9e20653b39a8,
      0x2632a633bbe58a721e7ff2a00d49d350ea549e74c6a2a3c0,
      0x1e5f0030b505e268df9813a78f587ffcfa7bbe46c5f30d2a,
      0x6b09431fe7b0b0f0bb668d794b26d5d34413a64021e35e14],
    wendtDigits%[0x8aa694109, 0x6b83ce265bc9b0aa1146b161b451f67d07c62ffb326ad87a,
      0x7c3431542a7b4e7667c54492569e501f5824dd17c3a6a356,
      0xde45acf26e652432ada0aee8277a7c4d734af1ad04d6f919,
      0x5f6ec17f7722047a399c50cdd4aaffdb57b8a593e57e20f7,
      0x97b8bd9bf22f0b5ec984a6d945e0fcd2c6187b61a205461c,
      0xacec8d83a0d6dc28ff045ede992e82f743d3b4746fc1e1e8],
    wendtDigits%[0x68b223beba5ff9cdfbe0fc,
      0xef7a21c8de08ad498b0551aa3b476b6977d9a3f0e06560d9,
      0xd574cfb493c60fac7d4bb29c84fe1907b51a2484b4ae3817,
      0x53c81187cd1dcac34e1ce6f4baf0d781a848224c9063bb0e,
      0xb763a014f65db3bc65c94a76bfa43897c55cc08d6cd196be,
      0x396d1d466cd654d1e4605df814f187868699a66f84fc2d3a,
      0x5fd0f834b16a377348db4e7f05c21183f38fc999946c2958],
    (-wendtDigits%[0x148df5e12bfa0c6dc971a86ba140aa15,
        0x2ffb06842382a5d6c3b212a88294f9afee393c0905f510f6,
        0xb0cec437bb9b8d1b178011f801a4ccf182725191712c9a25,
        0xb33048650d5295064a33b4d6d5fc01a2a76b67514a67710e,
        0x8a5907e91d860398b86230edcfdb4a30960b8a0286b84d05,
        0x9a0069afb19607da4e6ba8392bddfe4759136c75fcdd3de2,
        0x49c1da259fd190c52c854cbf6c484b5b5a67acd9e1bb9220]),
    wendtDigits%[0x125c9d68cf194cc89c60b3f1f5264b496ce9,
      0x632ad62774b444cc5cdec1fbcfc6b8818600443df1087973,
      0xcbc8519e6600092bfbcbcb09e95b3378a037212013c40265,
      0xe49b9054d921e1fbe17cc4df394cc4ba3436d6318ab397be,
      0x7b4fdb9f540a3139e60ab72da16b5b23bff700d41a91332f,
      0xac3bdc8b8687f2e5b3f5faeb85ef0c3b87efda5a7bf66f3,
      0xfdfeaa27ee1039e91d8d49677088c71ab73407e6edd12200],
    (-wendtDigits%[0x69333b5e3bf23498fdfffd4e9d306d2216e,
        0xff29b53514e3c5086e375618c6ed1de7788b9f158ed4a7ca,
        0x4ffc51e78466f7b0ee28b28b6d30bf2c4f2de22c3b135a82,
        0xd53bca0b263173b999e0d39312c131b4d0d4c842c4bba2d9,
        0x57948169266b1ee7d1e86610e7e2d18d5d6f24f0e2006c2f,
        0x735262b7ea3d4442eebda26472a04bbe3d58f7669cd5e76b,
        0x4626375784573e4e077abc23a0c5bf1212977457829fd960]),
    0x0, 0x0]

private def iU1r5 : Array ℤ :=
  #[0x2178, (-0x1f14), (-0x2fe98), 0x9c1fd7b4147, (-0x3152309770fdfd937b0d42a2d7),
    0x93dc700df26d53c492b0d83fdf38032a, 0x20c38ff243e757297a0284100b87edd73cf714d3a,
    0x25e806efc884913be9462eb0f4075c8a81eaeba3913e83c6e3a,
    (-wendtDigits%[0x313d618d6d37c2, 0xac5299ca553492725933991c85ce466a343aacb6cb7613a0]),
    wendtDigits%[0xf2607505a0ccea7ae70acf4ba6bb97d30ce0c799,
      0x6804d92a06489c1b5bcb3c1c6e59d0a851dd991022caa370,
      0xadc5ea22fddc137a431b3207bf5869796051e2087b76aad0],
    wendtDigits%[0x6f94533c65575363a7808786d50777fa77ee932d63176,
      0xb2226b4de28b5cefc4109f139c2f47cb11d8e01b876b9086,
      0x2761fa4b402916211c8032a8228765bf1fc299142d46667a,
      0x997cefe07d1378877fe0fedb6d2e80aa4cef787ccabd3d7b,
      0xdc527dee3726a312189d7ac2b6b7dc818c33ab41c257e083,
      0xf9364e62695fb1a1440ea489c23dfdac4b393227e380d12],
    wendtDigits%[0x182e50f55c, 0xd44f480777cde35d9188c298b2a4929a166365a445e385c7,
      0x41244378f7149263c70fe7ad39d12322749b85856060d822,
      0xbad08da262045964757899f3ec48301bc4675654370371b2,
      0x9745d10d5921b20eab126dbeb53f6796fd5fb902d1cc43db,
      0xff44d09b4e50edd86a9eedaa134ca58e25901b88344428eb,
      0xe032b272c2e2444c66cead3e48ee29388e3736e49afe8284],
    wendtDigits%[0x124256fcfc88b1b346b4d91,
      0xcd5f3c7243559f334c9bafab835cc1c2fb028117ad0b80cd,
      0x4a254cf09f7bbaa06dc7e963c44d5915071761f15fd57ad3,
      0x21288c1bb0ec04326f9c5e6ea868a31590d70f82cabec24d,
      0xdbc89b92505c59620e0647134ff1aa8d7f27773b9909da4b,
      0xd20d3011bc8011799f4ed2d941e090bbed6561d56459786c,
      0x7277042edda89421c2420d106e2927dc5ae851f3169aa79c],
    (-wendtDigits%[0x395b1efac7ea195673d130fdca0950ad,
        0x20afbb4043ba5c8fb2df0b548659a3db8263b6a8d67f32e1,
        0x33dffff4ec57ccbf94cb4c6ea97635f6df02fe6d3a71f355,
        0x2125379eaaa16aec89402b52d5aa4909cdf902ed11a07281,
        0xbf871bdac90ce739e926bbe189b33a57c0600281d6dc29a9,
        0xfda0835dd2c59ea83495a842c0e73fa6ea8ec862781dcc88,
        0x11b5cf938947e6ea46928e929438b406e7da9798bb972050]),
    wendtDigits%[0x333cba063f5edb338fabd51416aa76147c85,
      0x2c83fb8ad4cabf1ac8b57972846de6783eaa471dc1de4b32,
      0x346117e26ce659bd4d8d412e22ada02be6bf1384c70d638a,
      0xae5adf5fd86221a304752ee4a19759ff92b18c10b37a62ab,
      0x712f1573fdac1fd330a03c6daed9cab8692acd48dfdb2560,
      0x3db881da99016baf861d1245f94cf1fb644e1e17ce133cc3,
      0x8cc9bdfb7a308947532909d134025e9a8d5f0df8d8ee0500],
    (-wendtDigits%[0x1258da8d1bf822642114fde05ee6ad25c130,
        0x2afdcb29f4b6bbea90fd2ea89b8d9ee99834ed61010051b3,
        0x411ba2f50e072841d0a004ac0c9c24d527c360703dea1d44,
        0x741a1af7def1e46e8fe485064c516ae6cdcfe089cad0089b,
        0x39be303cb1671476a8df617642373528e508a6b38c9683df,
        0x37694b686fa7a01787bb63ea80531eaa4d2c331ee3a0bd44,
        0x4f9b79d1581c97af4f20613814e7e391032fefcca27d8070]),
    0x0, 0x0]

private def iU1r6 : Array ℤ :=
  #[0x4884, (-0x42f0), (-0x67650), 0x150eac53fbe0, (-0x6a6f5ebfba0615edf93fef90bd),
    0x13f15b7cd8042360e9ef03e15682d1731, 0x46b464f0cc1692912ef4c9ba52189698e5a3c22f8,
    0x51cd54b0e82a1788db5cfd89f375c99f2bd544fdd8c53564ef8,
    (-wendtDigits%[0x6a4276f9f2c488, 0x156e287a3a81b2dfabecc2079a7982936fdab4901d192f80]),
    wendtDigits%[0x20b0cd4163843a3c2398c7dd810e3106bd59f2528,
      0x19cec9984d3048cc3f0609741fac8aabdd9bfa27ceaff5d6,
      0x2efd6d87ffa9a169dfc0584b6dd1eefa198202c4493cc3c0],
    wendtDigits%[0xf0c9eeb386d5b70ee0b269277eff344ce5b108ab34ce8,
      0xccc2e57d7408314258669e75446462ced8670fb1dc238141,
      0x417c1450b840a4980fefb1ea5ed759de2c97481f7a5489a1,
      0xc6ed4bcd074666e01125a2cb498c7d6fd53d5716faaff165,
      0x72323c85cc93eacff4fc10ccb3be80034a44ddacc44ae15c,
      0xd704450af6a9f3326368b732cc85f9ca62e0571c2d4c0818],
    wendtDigits%[0x342eba6af4, 0xe1c7e4c7712d44c7ef164d22e77a0aae0858f2c6139f34ab,
      0xfe14769842b6a398ab85c2e175da04ed50616402c154095c,
      0xbe807971cb1aac9bc2aec32c8fc54019fe2a38690723c04e,
      0x9c256add2d910700d57c7046ba334d378f6608399fb26b0b,
      0x8cc9f725f6ecd2f5929a635c688bae7da03bf5c6212dc972,
      0x21f7b9af3bc2591a5f8573852320530518d4725cd60230b0],
    wendtDigits%[0x27673ea5f98931db788d922,
      0x5628b273edaf813a3dd7219f2902cde6d5e4d428020212e5,
      0x178e57d436b287e30ae7263b615f350e5528dedab3fb5b9e,
      0xe882292626b880d9a42b07f76aab3157301a011bc148290d,
      0xc18895f7477ed1c192c6da95842f989f2f0009ab798ca0d6,
      0xab6969d4043ef80407d7c3674ea9d5c01cbc213966e8af3c,
      0xbb6be843f63e86b4e82758eb29a07fe309702a2e2aba1cd0],
    (-wendtDigits%[0x7bc63c77c8089da7e53b4b47c78a8de4,
        0xaffbce324709b2545f0b3eee83a0d6a71076057a0678610b,
        0x5d6620482c44074b9ca599cf71589112891d3ac945318197,
        0x5d135a6f54fef1558048689b119867b866a6e43ba6e30d1,
        0xb10c6318b4573f2892112771a562b2d31f8c9cc1c39b226a,
        0x39c1cdcd3ffa8f4222c5d62450c531391c5a7a3fd0357e7,
        0xefe53afaacb71a39a39e175440f07a98da39282da27bb5c0]),
    wendtDigits%[0x6e91f35f045d4d598dd8755091510bd395d6,
      0x85d6e33f6c8bce1cd979e54c176a75b078c61a9b2d9c61b6,
      0x9f77965603bed0ac84afd65a797a9fb613b5e73b2f10f340,
      0x5d3a49514dfcfd3a2e025039edeafe578ed1fe180aa601e7,
      0x8cfe7c6e1f2aa8f1d9d25b20b3338e20323585142cafa9dd,
      0x1083b2db901847e485be70d134af244884d5ad124863db54,
      0x2f3e7a5655f0ea2529ab064b121991857cec0668cf0b5c00],
    (-wendtDigits%[0x2797d470f370adbac35cb7071bf6eb59e80c,
        0x9877a3b461b1c8beb2fa4b9c08c368e2938e41711dbb7537,
        0xbb1fc93b17993072f38f5a87134f141bd3ca9bd32bdccfb7,
        0x6003a1e57f2a1c765c60e9d0fe6017f1e6608b239eb2e2b6,
        0xa500e9b9709ef96c1b452aa5f42bbbcded201ce7a987e20,
        0x23caea8989d90155b31798ba5901732049579cbc00f3bac0,
        0x5ae1dca985929af6ef7f3916b3809d0c14e89dab1cd84b40]),
    0x0, 0x0]

private def iU1r7 : Array ℤ :=
  #[0x7c50, (-0x71f4), (-0xb0688), 0x23ed61b45220, (-0xb5988744d57abeb9b58d6fb9b0),
    0x220695ed746471bc2c876a129409edc73, 0x78a2459fe4d79c49a46d50ac87bbc27c9fac83827,
    0x8b9161643b2a01245c9d1149c496d4315e389a6a841d83567aa,
    (-wendtDigits%[0xb54be99373dfbb, 0x546dc7ef71425f62687d376aa0b599498ac5e56148522aa0]),
    wendtDigits%[0x37c69004d485c68b2c85516020683cd8a91524494,
      0x9da64df21faa5cdfdeb8e6db8a10e471d0fe81c09370f89,
      0xf56a994737b40d49013fdf6648f12427d567911337b5ce50],
    wendtDigits%[0x19ad359daea857a30647e6aec8676e814fc671e557a009,
      0x4ee58283fe20f81a979153f0917cba5c38c5e305468c7ac3,
      0xdc3c6b926e67e2d9baa2fbb0eac3a45aef33875b1a566f3d,
      0xdaa6a13bf52feddce9d5c4efe1e279836810d62f01a2f4e3,
      0xf1c6a365a59ff55ba617e4ced669288b6718a22c5d0495dc,
      0x67f2e93aaddd3780aac0653dbdb069acbbb38a234dfedac2],
    wendtDigits%[0x59083431e3, 0xa8949c8b6b56f01a9cfa09d488f3897885ed84f86e20133d,
      0xe9dd5aa5549fa1b9517c58868670b45fc5f2823393e2c57,
      0x7669d63546bb40074f6591ba8591fcf7dbd74f9dfab56a7e,
      0x4ec2d53dee442a351449108b2588eab61f32effe39bb2cf5,
      0x9098c144651d3564947b0c231b301091387365ecbdbd077d,
      0x23dae5ae4f0751e52bb768eceeb4db40de81e1102b33a6e4],
    wendtDigits%[0x433a82cfc7a592c81724794,
      0x68a043126451a7dc3a2fe9c11b2ae8cd0f639e359f6d9e6d,
      0xd317120414fd6e377f36beb848a5e69be043bbe045f82451,
      0x8af8988561a31a36e916d984c92433f878373567b44bb4c6,
      0xf8fb24ed4cbf4481feb348bd8aef68579389ece6da4d972f,
      0xc2713637e6cee41d726370ae8486f8f053c86320fd6cb7c4,
      0x1ace243b004ca90d99f9c714b98cea53d7022f87cd04b63c],
    (-wendtDigits%[0xd32df82fb951e395437e277298ead2a1,
        0x6fc13d70574c28fb2473656fa580eda454d14cb02afb372e,
        0xa6504d13a612be4c6db5e4b62e62fd2bd4549b7994b056d8,
        0x9ac84c1f76364694c084a4b6be4636c3cbdc57622cf9ae1e,
        0xd43a2bb304b8495f7876398028265963d52fcc038865365b,
        0x3760d35de4aa110e15afc48a29e4ee38852d5a06818ed43a,
        0x7a0f025708f78585dcab9fbbf7326aeb04ab8f59e72047d0]),
    wendtDigits%[0xbca6a469556506b7a1ed71215781cf8dc590,
      0x9c52d4bff5f273e668c4b82ecb5e2bb2efc9230105e1acfa,
      0x1e5e728dfb1481aeae295f97fa51b2fb102360c974c469d3,
      0x9d9489573e7ec51fa8a40ecc678f299efdd65035beeee246,
      0xd0c4e77f226d66b514266b7237d18c9f3a0292212b5ef261,
      0xbbef096bed5a8237d32918227706d9da4257b4c13a709426,
      0xdf5ab74aa42bac51bd1fce9621303af5d8385a219d207d00],
    (-wendtDigits%[0x438d67bf4d1d2f3607a90269f02da9149274,
        0x2cb7998cd66de8a5266f3ec967ac925770cc21ccb08badf1,
        0x741369a51977a7734f45e19c7ad7ab40d713dff24f318cf6,
        0xae3f268908796deead42949e90e500f9879f453292df2857,
        0x1f23c6a006861a9053a62a44fa56f0c8c68a78e330abb409,
        0xfee150b379c76922c7deaa32fd7473cccca501099f301ce6,
        0x8ddaf5f93e8bdf77f3e1a4d782538ecd9db9286fc09eeaf0]),
    0x0, 0x0]

private def iU1r8 : Array ℤ :=
  #[0xaaee, (-0x9b64), (-0xf12de), 0x311e57a5ab08, (-0xf8458270b16b634dcd9f840906),
    0x2e84cfcb726ef2ebfc7e93ff9b2c6f64e, 0xa4ed2cd01db6e07b8756fad9c7138f16e03e667d7,
    0xbecff9680651c7c9f0c5bf84987177b10473643348b5c3293e5,
    (-wendtDigits%[0xf7dcc346edac12, 0x605536d38bc041ca022d36d5d90f977fcc3a1fcdd2282560]),
    wendtDigits%[0x4c412846dd88b006034523bc074c0476154ede900,
      0x765eb1387d0a000c4f2d6f094f9a955e8ca3d55d5d89165,
      0x1024c616e2d72eefd8f6a0a62c6cd337adbea9386c2bd9b0],
    wendtDigits%[0x231aaa2ff8ce731c696bf8e4902de1e1c2080ade65c142,
      0x5fe6960585fe0dadd93c4351a8428582ffcaec20a56f363e,
      0xc2887e5c9d1e132e97a2602a4c98f537fdcb7cb7bc0c1ccd,
      0xc3e758de1a1a12e4189a9b21d7883431879849eaf488f5b4,
      0xae7b2505ec1559af6532664577fb3a340dc7e25c70eb3890,
      0x377e05c03d8f60cdaf04892610fad8ee40cff3817221963e],
    wendtDigits%[0x79b8b6a9f4, 0xa8e08c5b0448152d870c5e2a49b61a19c35c04bf32b968f0,
      0x112176d58097e30fc92fc56be62eaddf0344fa7f1df46edf,
      0xd0988d114e00fba597bc7686bdd28e27a8f3238f8f49c689,
      0x568bf6489f9adba34726e55802fec82d1b241f4b7ad18eb3,
      0xe699a347af7d622898672f89e5a5c9b0d45551c2e6708086,
      0x1731d48419f64b81f97973ed1daacdcee8374621580eb1c],
    wendtDigits%[0x5be99daa3047f2dbde91cba,
      0x92568766e06790ffb283e96bedb61399e7c9ece4ca74c3ff,
      0x516fcf01c7700610a5ad40a4acd540321273ce674f144b39,
      0x61ab3dfad5d2c081a55dabad4d01e92ad0dacd0ecb26dfce,
      0xfc2f4c0b5b5184cc60b3f3f9c5f8aff666ce03a52488338b,
      0x32908ca9b9bcdc2f15c07bc1a86a7b1e8964beae3ce09633,
      0x6748743a880ad15abfa45a97631f89188197ab0965ae47c4],
    (-wendtDigits%[0x120b7a80e61d9acc08a543faf4536ed7b,
        0xaaf82250e2c992299825cad91dbbdd47b3d004e6fc404933,
        0xde6e2261926c3b02d6d3e81783ac979f6b44b893a7754408,
        0x947c71387378e22dc9eb29666b7b9be17ab90c8f7c53c6d3,
        0xa626d6a1db3319cdf777dc42b37cb700a42a13a0a3c43ceb,
        0xefc9950a676ea60ac997d75767e2ebe9238b02c44d5da435,
        0xb93b4079d9dcc602d8bc0bfe290cb10659e3485a8f8a2030]),
    wendtDigits%[0x101eac415d905f01023f92d5594c2e288f5c5,
      0x35b7faa83a25d23c23f6095cc2c8b7a5a999849356888ce8,
      0x4fb9fc6286d346f8d50aacb64b4f0bc400c2539735f06719,
      0x6d01484984c3fb93448d781f0f89c8e9524cc75aec0bee3a,
      0xd1a3d44586728f0e03858c902b64642e713c987711e4dbe3,
      0xc124cf245ecebcb79d72579cb6a555bfc9b6f1eb48f05590,
      0x9edf646a9bc424653311251165cb19be0a98376a3b860300],
    (-wendtDigits%[0x5c5af231d5c7b5701980ab8d600452068e1f,
        0xb312d4a87fc0f4d6b4f63127c32866b4884cee77659a0766,
        0x76e81445b8e07a2fcdbfcd9dd18d3ee8fa8430b16f73eb6a,
        0x4c9d736e24b53b54f39f5c983b622cec4536f4329b01b6b5,
        0x309a28bea412a7c7bee7e99a6e52c1ce6c8f385856ad64be,
        0x98eecfcaeea4f46e7f0acd1534d4e847cefadb4c5257d5fa,
        0x549bb7f7baaeb0a8cbff0ce9d8201d4a6d66058f95c60d10]),
    0x0, 0x0]

private def iU1r9 : Array ℤ :=
  #[0xbdec, (-0xaaee), (-0x10a1b4), 0x3631f8ee8492, (-0x111ee8a6cd62b4492c26243fc96),
    0x3353a7c352b65fb365db3ba0293de54ea, 0xb5f8f96f46e0aed1201001007f96a5315fbea9ace,
    0xd288b0e88745e7c5cb9f9f41fc64247ab75d1d375349c759ac7,
    (-wendtDigits%[0x1117af7c30cd692,
        0x6df88792a4c381758f15f2c3c154a1227ef25cb309035178]),
    wendtDigits%[0x5422c7c215844fda37adf9c3db9e283bf2b34a5cd,
      0x8b3f8852531490a3a710f00d2c3fce94026fc5d2f70d0600,
      0x8160d790309bbca168ee481bbdb69964d4b2cb17c54afed8],
    wendtDigits%[0x26bb7ce4e8906ba5ccae75a094909ed705d1ca44e056a3,
      0xca5a2bafbb4b44a43acee8e63adf4f50576ff5af66617b51,
      0x217baaee1b4be80a93697ca9aed6cf3cb4fb0307c8051099,
      0x12cafbb92c6d3b1ddcaaf3c87c9132208eeca625df4f4991,
      0xd6193c814310f27da4a007924d0184928b418e0a73988466,
      0x6e7c41b50076b1d1901ce3e0fe27618085e4f22feec8373d],
    wendtDigits%[0x864d59ddb0, 0x57b54d960e69b0a099cc1d920f6ac114e4af3185c128069c,
      0x7f56499e1bcece0a356feee0e48ed00674df1a97217bf39b,
      0x22c7bcd24fdb60f7c5cd9bdc86957569d49a127a3c092e8a,
      0x35e24754a1fc52454299a541286e51035647e3c18414dedf,
      0x8df5e9d403b5caec184462d06c5f2a74ee9704a2d3375fbd,
      0x7d4d1cb1c675deeb4ab781969798dc6b294ff9ab2784901f],
    wendtDigits%[0x6569893168fdb3586bda160,
      0x240d655d1082c908088161f4a0ac71ae4759cdf9120e2619,
      0x11096cc4def358e3883c89e48b86160f8dc1f3714e39d439,
      0x92e6db64ddd920f97e8c794c3c75cefb7ba451e50ca20555,
      0x64f5773e14273587a3ec94c934ad1a6f835a19b76ada07f,
      0x414f31a01687b57776c63700ac9505d65d9438421dc6b6d0,
      0xb941c15ec9e65c6dcebb81350bfec202a0d8b3825b1ecb59],
    (-wendtDigits%[0x13e8ed90a6114f0c760eb98a4d483b1ce,
        0x418406daf418cfff08320d25111423649c87060e4abfbe84,
        0x407c19aee5e9aa77bc39237420def7995af6ef142eaf0fc9,
        0xa8d6737f4b417dc927c20e4a9320afc4daf5775b3bbc807a,
        0x2d3c19d125d0c6b1c241379c4529569bdde645b2cb8d2da6,
        0xd4a1ab02443f157e1071c922bb899e4b2059e594d0e7a8,
        0x828e4289146347d83c24bdf94cfc2fc52b9dce73f71ea6ec]),
    wendtDigits%[0x11c930246774debb5f3590f798993ce5c89fa,
      0x1b7a5a78a4bc645bb1ae893ac10005b00de12fd7ab98a44,
      0xd09ad892e2f09a1c6f6c74602878cf226d59e68927a7ba80,
      0x660d6ce67bfde1c6bb2c8c28a9e2b6e9ad07d661dd6a428,
      0x12a6d08f2847aef35de55582be815e0bbcf9ba442c1dbf32,
      0x46bcb62bc7e76b2107624222b5da3638508a040fc6e44738,
      0xb774d1cc4f4d8e2cdc949b4342e670a5a8993b2a594b6ec0],
    (-wendtDigits%[0x65e69455565eac18e69bf34cfd4b48d93f4d,
        0xebcfeb0061a7b104581602260acc023d0408949bb234dc99,
        0x1ab7551386719a8f9334d257b19e3f499495e18cdf0e1930,
        0x8cb1e18bad4b65d92e7e4eed4e6965ad76431207d7ab9257,
        0x54341eb3e96e6ab9f4cd786648130cfdc9ce23ad5b31ddba,
        0x5f03e46588fcf6c39bfb48605768b2f4f2bb2ff94b9644b1,
        0xf7896c7368560b90928a2111aa24f0c7efc77d58e9cd4e4]),
    0x0, 0x0]

private def iU1r10 : Array ℤ :=
  #[0xaaee, (-0x97f0), (-0xed670), 0x30596dc188e0, (-0xf46233a82b60de1e00357d762c),
    0x2dca51fb556f37cd280488cfb5779c8cc, 0xa257fe4bc93ab5f93432edf99ae1e1579f7659500,
    0xbbd3046485b5e2c963be1ef1a705423d218448a47d655fa5828,
    (-wendtDigits%[0xf3fb186b03614a, 0x18118aad3d5c3bcf4ccfbe6ab8eb86c0416bbdbc14e53dd]),
    wendtDigits%[0x4b0f74f650f1be95514269dd8ee165995f3aee8c8,
      0xabfc463dd491caf8143de21193eee1e301184068a15e99fc,
      0x54200d91b9d74ecc573f3d9ddb57c3bfed2d5a35c9382180],
    wendtDigits%[0x228def1c65ec461d2457bf8ea33f258b68d592bb12aeb8,
      0xa263d2dfac9a8aba272e6bc157ef816707e484eb0ff03b37,
      0x1f9ea697ca5dbb21d9008aef4ed99e78e7d21a1761548075,
      0xddfdb25253b487a3d5d7310c155534ae4b4935cf38538ce4,
      0x75518d63299aa92e099d1185af82701c88db875c29079436,
      0x354e493b79026cb94450ce4e76e6dd7f3861d093862b069e],
    wendtDigits%[0x77d0bcf7bd, 0x4ecfdd0f57eca6c708318c5fb22c39f7af153d03b6ef15b0,
      0x7ac30f3ee74ba74c672bbb1e3abc3f550671365d4b069f0d,
      0xd8c31a2aec39d596a46fcdbd1fe70c6ca6c4588b394c65ca,
      0x69a03265720b466442e4d32b2a1742d1c19a83ed62b0a3c9,
      0xb3dcf207fea031e42793e9f61f23175cecaf27ce7294b619,
      0xfc5c788e5bc5f927c6ce67e5bfc59acba411109a9f74b349],
    wendtDigits%[0x5a7924a56f0805562ed568d,
      0x4ceeae5346836d0b01124e2f6d203fb42a63c9d37831f34d,
      0x9555b3890092e8d0988c776bfad1bf38bd9380206e8c4d28,
      0x44b9effdbc2339e0e516d7d7e203429154bea698cde1fa5d,
      0x2ed09216b621cb29f04e04c7ff7bbe6f32cbbdca009b6612,
      0x70288e3524bdc84474b4e4993fde790dc8e4e0e0245c21db,
      0xe04dd9f77b11b14602930193a306a4037611e0008821487f],
    (-wendtDigits%[0x11c323407ea8b9d072491887a91ab732c,
        0xb312519d00c3c9532436a54d4dde056a9306b65d94c96ba2,
        0x166a77a54a1bc6bd1a77f86bf9c768a7bae036e8325c95e,
        0x5d94a9cb9f385696d50b0cad84df8d64f61fea2f1e5dff86,
        0x2dc2c262c9257b1aeef0872785aa9763b67427f6ddc71352,
        0xc39f5e774a2b9eb9da66ac1bd17cc119627f1645cc6ea3bb,
        0xe5db923f96b80fa7aba683b83f8c1d62baba62d5a8d1c934]),
    wendtDigits%[0xfde0ca2e1fa3968d575690a2eb05b753ba63,
      0x590b546157a3c48093628b4675f99a949375f0000bcf01b1,
      0x2deef5da8976ffd95ab667cda324aa694407e794d63e705a,
      0xb3849d55d6f645c2d52883b876ac82dd9fa8608d60f2d82,
      0xd896ea29a33303891bf088d9d7ccd341c2130b847216b315,
      0xd59d39b838e84c499ee79dd06819d55270e82029dd54472d,
      0x4b3a06877ec5f070a75d4c520220fac632e80a95d6539340],
    (-wendtDigits%[0x5ae8b2d7577bf2f7061ea8e842f0eeec792f,
        0xd4c60e907f08c6a12a673b26e01b2c18728ae9ff7b53faa0,
        0xb5a854bfb5ad62783f89bac5c25d419b913f4da808c479d5,
        0xfc634dd529e210e180fdd85e870d0c83635542aa049a44ca,
        0xc7332b9d901810aa0cf88d8ff536ce63b4cb2d43f9197622,
        0xf78cfbd594a4edaf4871c837650f10146ed7633b05594dd5,
        0x6db37a2c93fa4ddbc7004f56de876096169ed9f1071f6e7c]),
    0x0, 0x0]

private def iU1r11 : Array ℤ :=
  #[0x7c50, (-0x6cc6), (-0xaab6c), 0x22c47f196708, (-0xafbbe91a6584702e6326556b68),
    0x20ed69f6a0f4e0e3679860fa099587b94, 0x74bd69d469213015cc34c2f08b5ca21dab157a7d0,
    0x87100f7e6be49f5274825a67431d022527023c3d7b288866eac,
    (-wendtDigits%[0xaf71c486db0fae, 0xc5c485897c3072758d2450ef5830eb7a51facbf98e0d365c]),
    wendtDigits%[0x35f9a90d575f72604c4dddce80e05de71d082fca8,
      0xa6cf730a130b6d5286e1785a9c8c573bb6bcc80ef7fcf305,
      0xce71b0cc2a3a76f09159b30c6abf5b20461de4e7eac28601],
    wendtDigits%[0x18d907deaff5bf436cdeb9c3d228345636c9d2b75e6209,
      0x35bade8e01b6386294e69265d2ec7aefc226af8925ba760b,
      0x3dc832c13d639cee65c51fcb428e44fd55cdf8188b8cf54d,
      0xd6d38f390a5000665d55ac24f44f53a6b1f068613d063a55,
      0x64bacd6c7acd5a70624487dc1d99f29e1d6df85cbd01c835,
      0xf92f666d2c05783490261686ae5df8ae8f8c275687c07640],
    wendtDigits%[0x56287cb6e4, 0xc633e290d88c199787fb9ec9c01967c5e5155e33d932c181,
      0x1daef99c731c7dd6988b51335c78f2d904452eaf4929558b,
      0x354e6a8c6e3e5dac7b572b3ce9f1d6574581488157f95860,
      0xe2fd0b786c1d99ce88fa4f8d0e2108ccd5e230a00b555e1,
      0xcad5165d75637c95e7590588e06f163c5635ba91424f84df,
      0x14fcd30a19a0022ac4a3ce1dc9446c1b21807ce82f508140],
    wendtDigits%[0x410ef7ad0624b5fa1e6ad4c,
      0x603c07b06a4c7795fa84088430fdf98835435b875cba637a,
      0xa1c968e6288da8ca195871fc263d44b8540290d09569a213,
      0x936412392628c421f2bc6e8b3c4ff36bd6f0a88f3a00fe4f,
      0xbd4d35bc28325cacd107f9d1998dddea8d0fbbe112dee30b,
      0xd94b7f2869271b90c3e9fa0e8be1902e09b568f95b9f02f1,
      0xcbf885302c5ba49cf0bf67c8ea024d16b3b3b83106be68c0],
    (-wendtDigits%[0xcc5ce2db16af29eab133903c09c84af7,
        0xce3688a028254594fbb30160ff94659081ce6149536901e6,
        0xc5a4fc52c610159cfd5ce855077ae9dbd019ae715dff285f,
        0xb5437fed8f0b95e1665b33e1d6540c959079411321e7d988,
        0xf3c82c878b0a2d942803bc25f3898a93de443fb29eedf8c6,
        0xb9723b0f8bebcd071d5b50fdfdd45ee229a06d77ef66aede,
        0x42a2c46882d582cd91ff313fa7fa4bdb3d3031b1e3987900]),
    wendtDigits%[0xb68fb96a702960e2be26475984950b1804eb,
      0xe63a36931f042075c7b3edd41234e27046bd324f16016a52,
      0xc2cb70cb43d4ac6f5e2b7c23093b1b21d1f9b548c721c800,
      0xc6473ff7b3ccba71ee2b52d2369b932b90182064bad52e41,
      0x4eebe55636820c133229408206102f6e0fe20514c677c0d7,
      0x2bfd0d8202c7b88b528a8e842aae5be0bef3068ec44a9857,
      0x4c26e144401c784d3daf514676549d704eff1e8c58479000],
    (-wendtDigits%[0x415f2f9d3f4dbe748b022e3cbcb47956a3a9,
        0xd22d364e241e3f4d68e7b84b6004615703e4b2805270d3ee,
        0x9d386ce2d9c7a4d2c6b141cde246b18a906db28b70c7c3aa,
        0x6d7ee4948488da8c10628a2d49a3838a44c6a832fde50b8a,
        0x59c8e80d17956df957eace9deb743b2346ac998451976b3c,
        0x9054a28f8b8744fc0e936e99c2c26f6965fd7c357d4a8a21,
        0x2dc46cc542348b7159dc897b7afded5d20f204ce4f7c4300]),
    0x0, 0x0]

private def iU1r12 : Array ℤ :=
  #[0x4884, (-0x3e28), (-0x62172), 0x13fa20e5ff30, (-0x64f990750acaa2349bc1a551ac),
    0x12eb7318683d6850830d21b41a2dca280, 0x4313d567d2a7341927900bd03d01dee0ace00ca9e,
    0x4d9b0748df0e23a59d40505a099fb80aea97ecad7b1efd98806,
    (-wendtDigits%[0x64cef66ca55a3c, 0x9bfed7feee83ee36c4d5c5dcf3759d22f24e79ae17b58d3e]),
    wendtDigits%[0x1f037a37c10a21ef7aef13b1ae73b3efdf7a91537,
      0xc9927626a07a0b6b76e3b4cff6cd701c0b401071be7effba,
      0xa657e1b1884853bca222eaaa66eef0baec04bb69b41d1d9c],
    wendtDigits%[0xe46faa6a43b7ca0c169fffbb42675c4c2674c08c3f192,
      0x5e86e6e4283d691bb7dfcb9d1b61e5ed565eb3e9c1f870eb,
      0x7f9a4fc3d0a2f97ac8aed06d6c1140ecd3f462679bf7772b,
      0x955f397a571f55d4581ed929ab938cb17e9b6358bb2b76a7,
      0x6ca89760ca4c60a40b72435c5291818e16dea1c4b07b4aa,
      0xee04f1e5fb8e05d86b70799dcc09bd65182a3fd2d469f929],
    wendtDigits%[0x31816aefc4, 0x7583d4a3bf7261f09510f6f26a1fe2e1dbeadfe111cb2699,
      0x24f9e81022edf5e3f5b59e4baab9b5a8d67460b841d2c520,
      0x640e43c90c0b53dff85a37fa3cf5e0624b4ad5609d00c791,
      0xa8fc87d979c7c51c42fa1040542abbd8fcba761359eedb3,
      0x4921cfb1a36d3c1851687be89cba7c77da180a1063cd4267,
      0x4ff5f1c147328df6d7a49782051f49afe7ecd682c36ed68e],
    wendtDigits%[0x2561c3639ce124452207b20,
      0xedf1744ca6f671521ce6e90b14f7ed6e5a1fc445c1adb38b,
      0x6a8f2b5af2ea4848d801c2aa96365107d80f7458103ec10c,
      0x85f5bd969dd52d6caa1133dad854c29810a9e9e24a8d86ea,
      0x24bac02fe8c437c3bac05ee3b2937a02a10ae5943142118,
      0xbd8efbbeab1b87d4d4ae29b3c81a0bacd2fdee6c0a664d07,
      0x3036cfa5a76f9076609cf8be79f30fc23e15d38b59221229],
    (-wendtDigits%[0x756cb6c774fc7d0e7025596b0ecd321c,
        0xc9aa68c42c361243f886ec4a77f225b169c5bbd7e314fe06,
        0xb1637ea24e9fcf77e0daa712052d3abf0468ecda8ab44e65,
        0xbeaae7e171ec9d4da608fc17f1df545897f7705fa16f641d,
        0xcca5ebd3c754489343136fbe9b0cf4c54cc83c14b42a491b,
        0xefbfda7195b6be20ffbc83692cc40fad6637e08af6eeccd2,
        0x6092fd52b7829bff2aed37058ee13bec745a4080c73fd4ac]),
    wendtDigits%[0x68e5d6cbd0bffb9c42206c66327ee84ea306,
      0x37ff6f898d242f5771e67a7e1300004da8d2a2ded7346383,
      0x863e39cc63e1aa1f755978b39a255414945f02df10b2cc10,
      0x4e553104febd85314d62058530040f763a4051702ce3d5a5,
      0x27252c2baf08d74d4fbe05ee6035476c16a012eff6fd3911,
      0xa467098a73e68aefaf179f304ab63665f92ff1281dd27df1,
      0x90c19fa88d7d647e27a40751b9964c167510cda0fcae4ac0],
    (-wendtDigits%[0x258fdb1db40e110142ce94c54b426da9e08d,
        0x4ccda65983305abf74a1dd74e2d07d648c35ff8d7ad4d065,
        0xf2632b106326d8c377be7274185465ca118e3e0ac7f12ac3,
        0xe5332e52fe0927a376c44328051430674e6e17cb58ccd761,
        0x6f6fe8abd6d00659dc96a13e8c8f86d589139679a2277302,
        0x5356ce060dde6ec12c8a91cb61368905648a70f2e7597445,
        0x5daf98d2f45edd0bcc459bd256955a6ba22645f4e90cc824]),
    0x0, 0x0]

private def iU1r13 : Array ℤ :=
  #[0x2178, (-0x1be4), (-0x2c538), 0x90707c851ce, (-0x2da131bf04770df820caf70b26),
    0x88cb6834452f277cb6033c692fc337a0, 0x1e4fcd8e670d010af942b6183175205feda97efb4,
    0x2311bcf8b76f6b08b4722ff637a9c332a443026aa9403728b2a,
    (-wendtDigits%[0x2d8df16783c0cb, 0x58488a5984a494ae74d7cb270c0360cd9a4d13f6281c5b10]),
    wendtDigits%[0xe03c7f6e2cb5295300bcce7a4098e6f7a70612f5,
      0xd296062698de037dd0589bc861b4307ff5ffd93099a99468,
      0xbad75d8d85f5d3bceeebb592db879d6441b2f0dd073e21c6],
    wendtDigits%[0x673a7464d71cb908c4ce58ab1f343bdba01e2bf6c53c8,
      0x380c95725237a609addac70dc34f0a6d6bf8b9525d1541b8,
      0x7b301001abf2157003ff86907b027dd0bb2615056207bd03,
      0x7964c107a58703d5eb365b455da25628f4a6a8f99d5d07d1,
      0xa0da1291d4c7fc7f3da57821830e60d74f5706de92825faa,
      0x81f2fd9c903a267b64b43909a0807a973d99e11046cbfb76],
    wendtDigits%[0x165f01fc2f, 0x37e08eda5ba6e4891870aa18cbb7dd7e288eb000f28f7bc3,
      0x6513362985fc84061ce3bc279c973de70299d27d423dfe63,
      0xeaaac8792a3c4d44809f1bbfbb64b2beec9931a06ee5e027,
      0x29633d834288b8c5956b4a953a9986c945164ed4d3f9586c,
      0xf0868dba9a488c97b16dbb6028257f2099f309d8ce4e62b1,
      0x14e42504b166cb6937c2cfb7ef38bb4eb86a30d86f123903],
    wendtDigits%[0x10e47e3fde8e5749c7968cc,
      0x7b117d09e52b6bd9780786db6f6914905bdbf829317bb3ed,
      0x36db794d9bd7c497443e501f16dd444440196b6a1305de3e,
      0x18dfcf97f4c008cbfebfe55d5cd8af82d3eca7e56d610464,
      0x783ddb0886c3f6b22b6fd32addc493767ff5f7bc157dd81b,
      0x670b7aefd17add2f3bad7485b291bc23fbfcc0e503fd6917,
      0x47c1877abcd27a6dd643fed6694da87a3b8fb15f7b0bcc73],
    (-wendtDigits%[0x35102d295955793344eb86d9d4a8a858,
        0x30e34f67758d5d2f07e6ab9491ec3b58e659db4ad03df47e,
        0x89e4231db3976307cf2236358a7c346e643b693480b810ef,
        0xd68a783f970b66c47cdb48d9700a3ea4613c0fca56092ccd,
        0x6d8510ac562dcc6aefa2fd22adddb40aab565ef26837645e,
        0x287ecf84d124dec118c64a6fc47c0508a16fd65e146077ee,
        0x18ffcf1734d6104a29ef992cf8b7b06d0e5276759d74b58f]),
    wendtDigits%[0x2f670473c7ef5cb6cfd58bf51ee4fac34d57,
      0xa6aefdf71c5acf3def5dcf86fad385884199ccc0c18b70dd,
      0x1e828a0bd774a511a5ba592ea0559b13e4b37dbc862e0065,
      0x1bf2a887489a0d890c4d3ab342bf661409ba35bfa13a4295,
      0xde27b6aca98ed913cc861271ce48cd6d86c6b955e99ea738,
      0x6d30a3380425392b37a1125acd60495f69ea2c91a2c48faf,
      0x51f658dd9e118bd2f1b91027bdf94532b4676921a2d298f0],
    (-wendtDigits%[0x10f95271a593df366dacd9466f78d7a226fb,
        0xf99af3817ebd61fb7d1972f49d520153a9ea870a172629ce,
        0xe4e9c0006852a7c7d80225c16a02b82010b4d83ba7b813ea,
        0xacb13cf015ae1d73017b44db454db448dd45ca1de573fbed,
        0xbcaaddabe37713e0ad35dc40f4dc277a06ed012e1a99568e,
        0xe82863202b86472c814ccbf6e17fb247b18585102721c01d,
        0xe9eb61e2ac590908d40ffb5f4a972e29c79c48166207da95]),
    0x0, 0x0]

private def iU1r14 : Array ℤ :=
  #[0xbf4, (-0x990), (-0xf570), 0x31fc5b6a720, (-0xfca7b1132b56b06e025316f66),
    0x2f571360e0f027066ca7ebff596de26e, 0xa7d6a3a7ae724dd6a3106f5f457c3e680be92310,
    0xc22e713e8c62fce72f010a9295d70ce3bedbad5101c611e42c,
    (-wendtDigits%[0xfc3d18756b555, 0x535f6216ae0b3fa5546e47c28de55b8bce5679a59881904e]),
    wendtDigits%[0x4d99d3818ef4b3d505609a9196f6887e22be778e,
      0x56f2569ccdb1675fd0e2d0ca7c66a4459f2b4b893bce7eb9,
      0x815f5a7cd124c813f42ed2b3d8412917f5e1c72fe5ca2f20],
    wendtDigits%[0x23b955ba2dac9a5f92d76908d6023364a7eefeb60d969,
      0x3d18c809dc3f4ba79a5b7ccca7a70fbcd496c381954baeaa,
      0xac3a2a113b8e4d037f83d6ddc1f314419f046700476eca5e,
      0xca499d8dbc2a2ddc5d638743850cc6433cc95842e31e7073,
      0xd6e46993f5c48a08d9a99ce4c91e9f24fcdff6c984794c8a,
      0xc6be67e6bb38aeec4e01d4013704937f6d888e787ef178fe],
    wendtDigits%[0x7bdee4729, 0x3ad9219e876afbb75cb27f4e29720c0a82727e7d8e664de8,
      0xbb79714a4736837afc8574407078dc87968421b3faeaa41a,
      0xe62d3ea2f33c68b4bc150e6679324c4d450dc8a46109be55,
      0x3511dedb7f159ce26d15ab9b1c35f962646a0648930af09f,
      0xa5c9c71a9dc06d6ac4549bfb7cbc8e684dda1b4b83390cf8,
      0x2a6db1edc7f9f3ef60781e286ed90f2a84c07ce49b58fac6],
    wendtDigits%[0x5d890f0b4f770838a78ad4,
      0xabb9d7f8dce74d64e3e069e1144c9f836b7d45198ec85bae,
      0x77a6b8e7e72ac943901fea23da018087738f4dfe9aea99f3,
      0x7ee5948436624b33bb3c9fca12f96f17063bf8e884dab358,
      0xb7693d531cc1a9332bb031f149e092ba9cfea59afdd8fc0f,
      0x159a667226080c879847210c7083b5986eca4aa781ae6632,
      0xfaf7bf467b2d169f04f3fcd1d5e89a1822d88fd351b7254b],
    (-wendtDigits%[0x125d0a738cba1cb5deab837a0a914eb0,
        0x9284035f43da8dce38574af06eecfada47c347545087414a,
        0xec75af34dceab1214f2f75606659383e8b9921e75a7e0ec8,
        0xbd6b200687e5cef874330d981bff6c505962e76cb3340e39,
        0xada2bb3c2b1b254f1b4fc54ad658fc016249b0c5099ba765,
        0xe99df79bbf841944c271309a346bc7c66ca98fa78539163d,
        0x90562de0da57bda3514acaeef3c01a6ba16cda42d3566130]),
    wendtDigits%[0x106788bb54e8b64fef084b400189b9e4c8da,
      0xd7f63b316fcc088ae17b68a2bb58617a2fc051610a13f7df,
      0x5c24add0085a5f9a347a51357e828cd6e188a180f4382445,
      0x299002b25ef8eaea2fbe5ad811873ea9616a2d0a24e5834f,
      0x7a92ddc86b8abba4f1d561f316a372fa70f82840f23e621a,
      0x5530e6a2265238d20d7dd55b79fd032c8d088f37e65550b7,
      0xac5dc76f90d4ba4e7f8294b4f0af60022c392c8a02548190],
    (-wendtDigits%[0x5dfc63d2fea0abc08f656e6ac207f655332,
        0xf5af862daf46dd5f1c63f855ad7f5f4d1b85f5cd2a4aaf17,
        0x8a0b272d177b95cb38970abd0ea55a39609f1174df3726f3,
        0xaf33fbf177bf52147b606ba124453a0c4ae51e5a098c1c77,
        0x497dddbaa5011bee86bd71d4a40f3b0c29fe224bcd7ddf5c,
        0xa064725a84b2958c57f8485e18cd47cb0fb0f9bd8436671f,
        0xfe3e9c230738655daaa31f6b88135a6e16fcc975457f4e23]),
    0x0, 0x0]

private def iU1r15 : Array ℤ :=
  #[0x330, (-0x264), (-0x3e28), 0xca8a2c9780, (-0x3ffbec0305b0053660d115030),
    0xbfd1dd7abd2bb1d5d1024039798552a, 0x2a812971d515ba819a31de49775e3da4ba03af8a,
    0x312d0214b24faa0bad377418d42e19f3b2f90252281329ac84,
    (-wendtDigits%[0x3fe0ed422343b, 0x37d2c098dbb042726203619824e3b8e058a467c914f67f3c]),
    wendtDigits%[0x13a6f4bb5afdde4249a016f63a7592b04e4e9ff1,
      0xdf50d682f540c5c7ec24948839ab28120bd85cfee5300899,
      0x45fe9cfea417bc8ae52f30833bc37d8b24892d4e04e839e6],
    wendtDigits%[0x90c06bfbf98501c5606d080a65542ffbd452ce7448c2,
      0xee90151ee45941929833ab1567d0df4a2b874d98f84c7d96,
      0x1d1416d01bf3922491801ff5307865f2d85f2a916422b96d,
      0x3f66bc4fd881ae38c041959f7967a5af4bef2288841c17a3,
      0xafa32b6969abbcb7939a247fff7dcb6d641d8425dca91fb,
      0x6a4fbe03cceba15a61f98f1dc85dc3370fcf3cf931a456fc],
    wendtDigits%[0x1f5eae378, 0x7bfedaecdb730db29a446f8776461e4c1ef88e456d7a8c22,
      0xd00214185085f8266bd9e07a82ce71580fa71254e0d112df,
      0x382cc3dc934eda9dd5fc4c792f6f2b019735353181ac19db,
      0xa4d59edc73521276bd0019bbc50e647cb3578fb71fc9225f,
      0x7bbb52f62f5f5be4924fb9088a396417db609003ed95ec17,
      0x30299469210ba94391de2ed5454008da33bf44cb8688eac2],
    wendtDigits%[0x17b00225b5e1dc484e1b14,
      0xada5675869e5de8b9217b0129778d3cb1b30f10cd9923d5b,
      0x54fbe38a5cb803b737e89651e2a216bfa018f5d079b2bb42,
      0x68b2ae665a7cbad4eaaf7b9a11b25960f3bea1aa4bc7b71,
      0x65956ff2e237495ba10e29ae22137bd94433c4ce657cccb8,
      0x8c253195eea756a7e17b0892c423c1e18f9176515d37ca05,
      0x5e1ee0e513a77ee4b2f217243f5bf346e55c75280a00ed46],
    (-wendtDigits%[0x4a685f8adc62d58eae6c788b664fffe,
        0x31b877a25d1b505b23631fd37fbbd4d3f1d33a27e3645c55,
        0x46d172f32e11558300d6a008ccccec974fcc2e86c5ecca9b,
        0xbff74b7816f06f8fea89a08a28433c543aff13329abdb473,
        0x7c3c220da905b81daa681e813a77f20b41330cb9b17cb484,
        0x79202a30019468ea005fb28805401254cd3671622776ccf3,
        0x8e3d03c2759838ccaeb1bd75813b4cd18c08ffa782981e39]),
    wendtDigits%[0x42784b46ac7f367f23393153d8aa7532bed,
      0xd582b6a181909cd04e01213cb290fcc1c0aa0197c3c59295,
      0x9a014eeedfe363f1911623ad03bd196ec5e213065693fd06,
      0x1219defb232ee511ce231481d14e87c789c12cc79e6dd8fb,
      0xef81fffce20c67d397b185cab1e12959162cfa7521563e82,
      0x4512a472a0fc08170439c29ba6c18c8eab47fb5f526d38e4,
      0xd8010767bc6e2d9631c8c75094584ba9962e0fe53c2f3d07],
    (-wendtDigits%[0x17cd3733b547ea585131a497bedbf62f5a4,
        0xf43e56f1367cd38b8f45662d93b1dbad71aec76d82d62966,
        0x6bcc036a38236dbf584f6f564055ef013f224059704e79da,
        0x115fa26c26550172305e5b8c6e7d7e5f84da1fba485bf81c,
        0xc814a41c60af2fc3847024bfe29efab5594fd752dc99deac,
        0x4382f54474d0477116f3346bb553386e4e9e32168a45638e,
        0x1c103d84a6613150907d88329c2c75d165bb964843bd4000]),
    0x0, 0x0]

private def iU1r16 : Array ℤ :=
  #[0x99, (-0x66), (-0xa8f), 0x2267e1d48c, (-0xade7c9aaf964118c9ca2d9ad),
    0x2095b392230411c8650cba381917845, 0x738670a4169f96500b04324f1f25f4303f18c8a,
    0x85a8474ae99b62100bd46d65d6ddea1b5b42113ff1b64a644,
    (-wendtDigits%[0xad9e6a982986, 0x782749ac6e658fc60fc416c60a8fd3312f78f48ac1b2ab55]),
    wendtDigits%[0x3569e15f4589cfb32a30fa0c0b626b44930a3ab,
      0x36279bdabd032de7a02a95045f82b9aef9909abcd89ad4d6,
      0x66b3e8b58f802a421e3a0b00b6f41ee069414ada865105bc],
    wendtDigits%[0x1896d7440ca8e295090fac0bd431b7dcdeb092583780,
      0x3777bf7d499ae6fc8f2cf0823831279b5254dda9276e5a4d,
      0x427df076895487957626f0e4dc2e3fd85b0a643fab3f87ba,
      0xbad01cc4886f2e6e44dab9e83c7c03f4be93607534b05d03,
      0xc5b97af9d951fd21db759852ca8409a4d5704237b185ac27,
      0x47a4518e10eabc68c26692fe0f50515700203f6f616c795f],
    wendtDigits%[0x5542fa54, 0xa110681f7bbef68100e04608a2998b6968be77750874c85a,
      0xa6206e79474c03c05c0e1aa2b03a01cefd62e06fd9a56094,
      0x3199c33479379c0d5a09b56f6a66f33e2ae3eb0af0cb5e1,
      0xc8b5e7bada89be9b54c82aa205022230c2d4342fc0dd3c4f,
      0x7d3e781df28536014c1d86fbc1f89badc0159b1c6cf95afe,
      0xe104936f384d37ec72f9c88b1177a5bbe8c50da3e2c6fef5],
    wendtDigits%[0x4061a9efd820c32bc6a75,
      0x9fbd7782f3614f5a21e388d4427fa3dbedb17fbef3466a94,
      0x757c06ac8238f3bdff5931b4bcd93bce83b368d918b98166,
      0x9615e9b80023efb7f3bdcfee850e2bae6e0121e59332b26e,
      0x7194a3c3767a25eb5c2a45e133010d284dbd38021e3ffd3d,
      0x64309b6bcf022f0035d2c37991beb5607dd7be1f1c8c48bf,
      0x87acccd39dffadea26f93ced0ca0ac9385eb374a862e8d94],
    (-wendtDigits%[0xca3c806429c1e1cc52717e09b61616,
        0xb79cedac2447dd35bdf1257442ccc7441c6171546a84b5c5,
        0xb2cccac1b5ac7d67700f7145f9b34fbbb574b9e6693a5ce0,
        0xc63a52e95494ce2d663703745f221acf544043425a93f1d6,
        0x111d84e3af94ecd5b8507b0a1baa00002410cb424a81baff,
        0x6b9d28ec75addd14fce8a9e250698f1ca3277df9a0e9e6ab,
        0x64695721ce89a04a9ec9c00d2bb52501fedc3d49ec450e76]),
    wendtDigits%[0xb4a96a212792160ca890cc3a78adf25725,
      0x4015ceabd2e0534a4030a8841005c550fa952d9becef8b32,
      0x66e8ad880491a44c8ca69ff0339d226eb5e9fff42f78b7a1,
      0x167559010f70c7077c62b48ad114126f41da5050816a7771,
      0x48c99774d757cc33395e4e3fe1ab258cdebcdbc9d945b89d,
      0x8ffd69602f3a0372bdc5c1f5489bfbe20c2c391cb582b580,
      0xd355847c865169d4356b25337d62e11b387d45e318000d7],
    (-wendtDigits%[0x40b10c3024a66028667f31e498f0945aa7,
        0xe562796fe69ac1773ea262be97bd7624b25a59b9981094d1,
        0xa2ddbb8b2cdeb5b1bf1fa660e439f5632c09b213da2b3ca4,
        0x19414b0e18ea4ef2f5d450ca66d356bd0ebef68e19788a67,
        0x712c9fad8cb5c9e1815ac02095f07939229d02193adbe89d,
        0xa70e88ad24dbaf7f6b8fed9cf23cfbe2c04952201668a453,
        0x6d7abf4309f50dbcd0a8602b9ce0846cfb62e4c122872bef]),
    0x0, 0x1]

private def iU1r17 : Array ℤ :=
  #[0x12, (-0x9), (-0xf6), 0x3219af209, (-0xfd3bed1928ee6a1e6061a0f),
    0x2f72d9b96122f16daf51d8be7eec8f, 0xa8391c7ae55b66343800e480b4b5d09704cde1,
    0xc2a05eb494c58e5d5b0c776df336b48dbfc80bb4a3263936,
    (-wendtDigits%[0xfcd115f0fd5, 0x6bb07def451737b89cdce170810fce9b1e2bb0cd7d5d6c08]),
    wendtDigits%[0x4dc75aec8b6b4ab91cb3872aafb45f798d2874,
      0x649b90958863bfc6dbf2f7ca1ef50e86babaa6adf397a523,
      0x3bb20ce8e330d421d25de9dae6427c503c2eca63f6982999],
    wendtDigits%[0x23ce4b5bce141aaf3d46a0e4ba50742d6334af55ede,
      0x720208c5db6d7b5b58d02926820d3e3c74c985c94a3fd2fd,
      0x5e6870d277c2a31666a224dfaa800d0c456d2287eadb328e,
      0xcb7798f829135e04dc17a868961b8ff8de9541ba3aba1704,
      0x6cb4832e221f051bee46f8b5f1f2d5e3f83dd1ee335fee19,
      0x4023f8675856dea015b3f72f4c2cf2dadd18fed0d523d6c0],
    wendtDigits%[0x7c27917, 0x2a9c0a7555c786056e56877cf9efab080d2ec68ac5ef4267,
      0xbc4ebd14b537ab1e1f713632d26c64caae8f92aaa71132b8,
      0x5c80cb301ad0ed200117579d24cf8751471ef261ebfb870d,
      0x1d7abd0ef785b51c4f1de437b25241cb75349f33ef370646,
      0x6ddb8c81884dfb1ef30825a70f656f7f203b1f0c57e91e0d,
      0xcb9022feb06f0ab8bd5c33f98e7ada71b28f923e1bf605e1],
    wendtDigits%[0x5dbfefc6afa440143200,
      0x95ac9f69359afc65e1141e678b85d4419cf4a282831edfc0,
      0x40ddaa8fa9203e55e100e58058b6f0663e363988c29f2218,
      0xe7a763744f06f47a97435c0fbf288429a16b212bae645c3e,
      0xfbe5f2641c783d64ee57e64fa371661e59f5382fd69bc8bd,
      0x97468b69ae9c32acd9060e6052895835b599ea7903c9ca13,
      0x66e4a7b293bc5211d656b486cb39a65e68af87403b96a405],
    (-wendtDigits%[0x1267d095a85f058fce110c7a5285fa,
        0x819acb75eb70e13717e9e834e5dc5bd365bebe3b8901caef,
        0x50330d8ca0b2f00784e866461b6a8c97b38f2153d43bf573,
        0xb1bbdc2db4d33b9744c616626e0c5b661ac998c4fb9b224b,
        0x10dd40331e09ec44b2db5a5b100cd9c8b7a4e349f7f3bd97,
        0xc9a7718c83c68a68cc07fbb7c0b8486a8c735d0d13a62ee2,
        0x9e5830b3afca664a6b0411f3bc9ee59474b833df0cc4ed01]),
    wendtDigits%[0x107128a0a5ed98b4108cdcd792e83d291d,
      0x2bf1b93322468513bb2ed26458d9c8b6f71da33eab64f617,
      0xe75ef3ef9f7fa3eff574287234bae4a5e45d0c0202a3490c,
      0x1bf149973362db8c2d30893082e5dd7a4ba39976fcbe5de7,
      0xb9965e5d221e57c356c049f4c4cc886f4d3677b1663eb7d4,
      0xeea31e7ae84beb517ba485304d84b35f67fff68b7d380937,
      0x91cb714790fec596112ce27bd59f5b60673a976aee7baf7],
    (-wendtDigits%[0x5e338838c36dd68e8a291d33aabc74642,
        0xf59f5e86f16910a885aea2c7e535617dba99efb28fdcc124,
        0x7c9d567bb9baf7b81661d73607b4429a1fe0da23501d53d,
        0xaf2339f04e967cf5e1c062fea909fab524a95badae6239bb,
        0x419f8faf858c802eb5ff3e41738795f5544aaa6542060fa6,
        0x593833832e6fb4b3f0d0d542300dae7636bdf846770764b7,
        0x3559c44189a514ae5f95b8d4e172d62f4d5216a00bc5e505]),
    0x1, 0x0]

private def iU1 : Array (Array ℤ) :=
  #[iU1r0, iU1r1, iU1r2, iU1r3, iU1r4, iU1r5, iU1r6, iU1r7, iU1r8, iU1r9, iU1r10, iU1r11,
    iU1r12, iU1r13, iU1r14, iU1r15, iU1r16, iU1r17]

private def iV1r0 : Array ℤ :=
  #[0x1, 0x12, 0x99, 0x330, 0xbf4, 0x2178, 0x4884, 0x7c50, 0xaaee, 0xbdec, 0xaaee, 0x7c50,
    0x4884, 0x2178, 0xbf4, 0x330, 0x99, 0x12]

private def iV1r1 : Array ℤ :=
  #[0x0, 0x1, (-0x10), (-0x87), (-0x2ca), (-0xa5c), (-0x1cb0), (-0x3d5c), (-0x6798),
    (-0x8bda), (-0x97f0), (-0x84f2), (-0x5d3c), (-0x33cc), (-0x1650), (-0x72c), (-0x198),
    (-0x33)]

private def iV1r2 : Array ℤ :=
  #[0x0, 0x0, 0x1, 0x34230e2, 0x1ad2e60d, 0x76a6782e, 0x1652aee4d, 0x319219890,
    0x545a5739c, 0x701987550, 0x752ac375c, 0x60084ec00, 0x3cd429dc6, 0x1cce8d9c4,
    0x9781b696, 0x1baf51b0, (-0x920bc8), (-0x15b0a6c)]

private def iV1r3 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x1, 0x50df64c1353f58b, 0x31df03ceac03b19e, 0xf42b68bc14e153e0,
    0x3143598d2ddfad39b, 0x737712cd2ae1130fa, 0xcdb2e4c6daa2c952a, 0x11d37ecf78f82a4420,
    0x137377503455a6e568, 0x10b9e2a2ea7a2dbfa2, 0xb3edff63013d9b7e8, 0x5cb83e76d3e743480,
    0x232ebdb9412ca6692, 0x9085dee04eb34a11, 0x13dccb655dd612bf]

private def iV1r4 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x1, 0x2ff7867, 0x15469752, 0x50d1cd76, 0xcf0c0222, 0x184bc74e2,
    0x22bde71e8, 0x2683220dc, 0x213fb1342, 0x1634bec0e, 0xb3eb0dec, 0x42477d2c,
    0x10497135, 0x21cf351]

private def iV1r5 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0x38b9d8a63), (-0x1705d1123c), (-0x50262949e3),
    (-0xbc901d8246), (-0x1450cd12484), (-0x1a929bade2c), (-0x1ab7024ea3a),
    (-0x14972c77a9a), (-0xbf10a0146a), (-0x4fdd33c760), (-0x15e3aa0ce9), (-0x3088f81cb)]

private def iV1r6 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0x1282e29de7d), (-0x53ad87f1313),
    (-0xe645d798f27), (-0x1e8db832768c), (-0x34948bebfb90), (-0x486612725cd6),
    (-0x4d8a4ffa1166), (-0x3e8530cca566), (-0x24354139994e), (-0xdbf7acf1edb),
    (-0x2ab1bedd141)]

private def iV1r7 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x14c8a4004cea, 0x6e1ef146d7db,
    0x11f745c838c65, 0x1d8a10a062450, 0x20d1862a56736, 0x1895aaa06c142, 0xb5defe918522,
    0x210e7c4ae8ba, (-0xc89365325dd), (-0x702dc60ce91)]

private def iV1r8 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1,
    wendtDigits%[0xec462ff82bc78278613b1b70f68,
      0xec453425b8c96a8c527aa5b5983d026eb73dfdca13473ad2],
    wendtDigits%[0x54e624c02cdb2df840371b990436,
      0xe2105397f263b4b2d5edb4d1101ebb07121d90ed3fe6c007],
    wendtDigits%[0xef6850fdb18db2e769a77be07f8d,
      0x6829a48600faee7b3dea5e38da823c3f182354da4b910a9],
    wendtDigits%[0x1ac1eb8172ec66d301d4fdd4e1001,
      0xce7aab820fa3fad8e15a0b66d71a390eb1a0d7adcb8f2bb1],
    wendtDigits%[0x20f6209db446942241d92989930cc,
      0x3a1237e7e0130afe58e0d46bb7ba4351c3a781a43db28fba],
    wendtDigits%[0x1c963f03810b9e03ebb08c6fa068b,
      0xd5c47364409eaee1278482fd39d2782156c5a4a7adb06430],
    wendtDigits%[0x111a4bd69f9036f02fe2dd544d95d,
      0x8ec48e8430ea679b99b644addd7f2c23712829e709a8eeaa],
    wendtDigits%[0x683fa9e53941e43e43c7b017c3c5,
      0x2d61e2ac26e10d4f9ebc6c8d84fd69480441eccd6ae6056c],
    wendtDigits%[0x13bb974ae83ec1347ce1216f72af,
      0x6d3d607f58a96f37f227cce9855bcbbb91bf25699615e053]]

private def iV1r9 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1,
    (-wendtDigits%[0x11087bd, 0x5ba38dcc26f0dd43ae27f504622f831daec445d9c482edef,
        0x8c3263e17efa8c8a95e9a981d8ce0bd1c68be249533dc449,
        0xa947c3ab7297741fdd540abc87c721dfb6997981cb347e46]),
    (-wendtDigits%[0x4fe113a, 0xeacb6ea5c3397060cfa174d1c04a4244cc6a6b35351a9f47,
        0xbd2ccdd19f299fb7c3cba38a93757c90ffe8c0bd2f7e32e6,
        0x3aa1dfdb92a39086951db87d95cf154b3ec3e8042e065397]),
    (-wendtDigits%[0xb95e698, 0x8cb661ac2063d0b2445423ac3ffb87bd57d7b9f4bfd12248,
        0xe5b3b5b0584846ae824de33812f51010e5f2676c71e2cd14,
        0xfd80beb4a47e6d6c78569f0fa8667ec45e60ff928166fea]),
    (-wendtDigits%[0x10ccbf49, 0x4c078ea8364e89f3a19d7bf066c3e1ef7c71ccc5903afa68,
        0x808d510e350889fae5a2098a6b87ef0891920cd9cd6fa55c,
        0x29ffb21723301edbf1c501023d678b7987912a099df12d5f]),
    (-wendtDigits%[0x104608a4, 0x90a1878943c5ae449d9efc1a101bf4fa39a335a81b103c43,
        0xb856e919d4327335af658df94dc0a89344f5bda1430a84fb,
        0x6e14ac972888d5ab717910f3e93e79666cb0175468252dc8]),
    (-wendtDigits%[0xa864b8b, 0xde80bccab03304e47c545b45057300d26dba33b2bed0510d,
        0xbf24f875c12e5fbd74e1e57bca87caf44f076bf561b985b,
        0x8c997396503e37f7835ea7b4235ad762e4c880f025ab9814]),
    (-wendtDigits%[0x43eeb1d, 0xc38c020273576e5f70e30dfc7c7b23829a5bdb0829e38afd,
        0xe4e6504800581624de104e838b4791e5d2c4ef08a750fbc9,
        0xc92a09bf04be8bd27bcb05e658b291f5ec83ed5de49c5c58]),
    (-wendtDigits%[0xd81844, 0xefca2847c997b6f153680e0575085150bf844cca2e7697ca,
        0x7c224e4c40ff19bce66ad00bee67679be6045fcd5575ad8d,
        0xf3baf30edf59b89c444d48339ed3b09d7f3a9190b796869e])]

private def iV1r10 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0x377aa17f30f7e),
    (-0xe4375f6d2c432), (-0x1c6d576e5e18e4), (-0x222e10b1e35c7a), (-0x19e72d748ff340),
    (-0xbbd4bfd049e8f), (-0x284e8a18c4b7a)]

private def iV1r11 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, (-0x243ebb79a7ba21),
    (-0x7ef42b8b282e34), (-0xd4b484424f9113), (-0xceeff253072502), (-0x743a824186b0ef),
    (-0x1e7a298a5f4e11)]

private def iV1r12 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x6452997f4266,
    0x11418dbd08067, 0x16da548bc3a24, 0x10952af3cf7bf, 0x598c6cebb9be]

private def iV1r13 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x1c964,
    0x370d1, 0x370d0, 0x1a76d]

private def iV1r14 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x3, 0x3,
    0x2]

private def iV1r15 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x1,
    0x1]

private def iV1r16 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x1]

private def iV1r17 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1,
    0x0]

private def iV1 : Array (Array ℤ) :=
  #[iV1r0, iV1r1, iV1r2, iV1r3, iV1r4, iV1r5, iV1r6, iV1r7, iV1r8, iV1r9, iV1r10, iV1r11,
    iV1r12, iV1r13, iV1r14, iV1r15, iV1r16, iV1r17]

private def left1r0 : Array ℤ :=
  #[0x1, 0x12, 0x99, 0x330, 0xbf4, 0x2178, 0x4884, 0x7c50, 0xaaee, 0xbdec, 0xaaee, 0x7c50,
    0x4884, 0x2178, 0xbf4, 0x330, 0x99, 0x12]

private def left1r1 : Array ℤ :=
  #[0x0, 0x13, (-0x130), (-0xa05), (-0x34fe), (-0xc4d4), (-0x22110), (-0x48dd4),
    (-0x7b048), (-0xa612e), (-0xb46d0), (-0x9ddf6), (-0x6eb74), (-0x3d824), (-0x1a7f0),
    (-0x8844), (-0x1e48), (-0x3c9)]

private def left1r2 : Array ℤ :=
  #[0x0, 0x0, 0x13, 0x3de9a0c6, 0x1fda712f7, 0x8ce5aeb6a, 0x1a822fafb7, 0x3add7e52b0,
    0x642b479494, 0x851e50b4f0, 0x8b22c81bd4, 0x7209dd8400, 0x483bf1b5b2, 0x223548298c,
    0xb3ea08d22, 0x20e031010, (-0xad6dfd8), (-0x19c1c604)]

private def left1r3 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x13, 0x600947a56f3b3951, 0x3b38d4856c4462eba, 0x121f38c5f58cb939a0,
    0x3a7ffa57a6799db481, 0x891d6653a2eb46a28e, 0xf4446fac23a14f121e,
    0x152b26965fa6b230e60, 0x17191daf3e25b6306b8, 0x13dcbd2176711653906,
    0xd5aa9f45917928a638, 0x6e1aca2d1ba29fe580, 0x29c7814bfd65059cd6, 0xab9ef8aa5d74e7f43,
    0x179631885f6e3642d]

private def left1r4 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x13, 0x38f5efa5, 0x1943d3b16, 0x5ff923fc2, 0xf5de42886,
    0x1cd9fcacc6, 0x2941827438, 0x2dbbb87054, 0x277ba26de6, 0x1a5ea2850a, 0xd5a720884,
    0x4eb4e4a44, 0x1357366ef, 0x28260f03]

private def left1r5 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x13, (-0x435cb14559), (-0x1b56e845a74), (-0x5f2d5107bd9),
    (-0xdfeb230ab32), (-0x181ff385b5cc), (-0x1f8e18de7d44), (-0x1fb952bd624e),
    (-0x187384ce196e), (-0xe2e3be183de), (-0x5ed6ad7cc20), (-0x19fe59ef54b),
    (-0x39a2a6a211)]

private def left1r6 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x13, (-0x15fb6d1b8347), (-0x635e116e6a69),
    (-0x11172f0059fe5), (-0x24484abbecc64), (-0x3e7066283abb0), (-0x55f935e7ce3e2),
    (-0x5c143ef8f4a92), (-0x4a3e29f304692), (-0x2aff3d74660ca), (-0x105361d5f4a41),
    (-0x32b312a687d3)]

private def left1r7 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x13, 0x18ae42c05b55e, 0x82c4be8420541,
    0x1555a2ddc36b7f, 0x2313f3be74b1f0, 0x26f8cf5246a902, 0x1d31ba9e8057e6,
    0xd7f8ce4cce186, 0x27413398f45ce, (-0xee2f082bcf67), (-0x85365b2f54c3)]

private def left1r8 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x13,
    wendtDigits%[0x1189358f6b3fceaeef376309624c9,
      0x8922deccb6f2e86a1f1a4c7a4c872e379999d5ff6e495d96],
    wendtDigits%[0x64d14ba435444696cc4170c5b5012,
      0xc7363446fd666945e0a46b843247e1865831c19bbe204085],
    wendtDigits%[0x11c4be02d42d84472cd76e31a97777,
      0x7bb1735f2129fb3259864fe3837aa78aeca9f4c339bc3c8b],
    wendtDigits%[0x1fc647a9b878ba1a922ced6ccb3022,
      0x531abaa7292b9e18b9aed8a1f6f23c172ef001e61ba03e23],
    wendtDigits%[0x272446bb4613cfe8ae31e1535e9f28,
      0x4f5a2635a169d0e098afc3fea2d2ff11856e9f309440aace],
    wendtDigits%[0x21f26ad4293dcba4a7e1a6c48e7c60,
      0xdd949070cbc6fab5eed5b8cb4a9eea7970ab3871e4176f90],
    wendtDigits%[0x144f3a0edd7b413d38dd66d41c21f1,
      0x989693cfa165b08c688718e7707046a165fb1c25b789b69e],
    wendtDigits%[0x7bcb99c033fe3f09f07d211c387a2,
      0x5e43d2c6e2b3fce8c7fc0e80deced05850e4933eef126704],
    wendtDigits%[0x176ec3a8f3ca856e544b57b458305,
      0x1b8e297394934126f8f43554e5d01eebd12fc6d6239fa629]]

private def left1r9 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x39,
    (-wendtDigits%[0x3cae3929, 0x676a9274aba14411c6e58df9dc94319be9b38d7cc126fa56,
        0x37383d3545c94adb6106bde945e0a1b53525625388c0b466,
        0xb0fa912c83b8db1847b663fa3b568acfa82c0de63eb01d96]),
    (-wendtDigits%[0x11c91d61e, 0x474ba2e877ca058e3af302b3d088c15183b1ded8d2ed76f9,
        0x1ef9d3ac70448fea985769dad528bc48fad2ea1f93195543,
        0xe0ad7e3a66b2df7339e13f65b1bbdc0f99ea8ee3f689c9f]),
    (-wendtDigits%[0x2946057f7, 0x549bbf53363977b136bbf15a3f0139288f08677eb590a23b,
        0x25037443a817bcdb0357977c389093c332f907255b7fa977,
        0x871aa7638a0265d26cb496a7c7ed239b90398e79ecfeeb1a]),
    (-wendtDigits%[0x3bd969751, 0xedaec374177cb73efc109886e19d4e52b55697fd1d21c144,
        0x9f770c29cee6b8dd21141fd1f14438e86984dc7ebddbd185,
        0x59eea726d5b6def8d4dd397fac0e0e0f2f525c242ab31a27]),
    (-wendtDigits%[0x39f97eca4, 0x33f72d901703cd47186621cd96398bb6d556f26e069d6b14,
        0xb59e6c03f3ba6f40d9c9c824fe588ca5ab738e7ed579bfb,
        0x829a6da80677932c43f4c64eeee907ce333531cb30473188]),
    (-wendtDigits%[0x257e6d224, 0x8aaa09213b5c16dfaec8525e369b2eda6e7582cc7c620be7,
        0xa8f3b52380353512f064c1890183c306598a709a2c24ec62,
        0x4e2abc77ddda761c4013571bdf39f504f0a4b5786334dc74]),
    (-wendtDigits%[0xf20259a0, 0x8a2c728bae779340228e1d37b76ae8145e73c4d153a9f287,
        0xf747e008139cee3571a17b4a02ef7c2bedd938ed41080fed,
        0xca5c2b880e6d21dd90345049bfc27fc1a95fd9e7e6d08f98]),
    (-wendtDigits%[0x301d6759, 0x6402f7fbe2c7bbbb922b1f370eda1afaa47519045867cc15,
        0xa3a36efa78ccbb0f4dc852a8150611b636f954b80733a49b,
        0x44a01e4fbafa1acb3535137e5d225311540a6938e083f92e])]

private def left1r10 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x83d, (-0x1c90d4474d66a106),
    (-0x7581c2d2665a4fea), (-0xea30c9483d330e54), (-0x119957f897e10d912),
    (-0xd565817945e6f640), (-0x60b67b036f0e4013), (-0x14c0f07ae0c9cc12)]

private def left1r11 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x83d, (-0x12a98ce793ac861dd),
    (-0x415e18ab96a04a264), (-0x6d8532596497e2987), (-0x6a8cebf5601dbe17a),
    (-0x3bd860315d29fa0f3), (-0xfb146838f326220d)]

private def left1r12 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x18b7, 0x9af756fa83206ea,
    0x1aa7b260ae1571a1, 0x234cdff8a400efbc, 0x199d6a88fbcf0189, 0x8a52d97f5eb96d2]

private def left1r13 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x315549,
    0x582484a184, 0xa9bd719099, 0xa9bd403b50, 0x5198ecef15]

private def left1r14 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x62aa92,
    0x127ffb6, 0x127ffb6, 0xc55524]

private def left1r15 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x127ffb6,
    0x127ffb6, 0x127ffb6]

private def left1r16 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0]

private def left1r17 : Array ℤ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0]

private def left1 : Array (Array ℤ) :=
  #[left1r0, left1r1, left1r2, left1r3, left1r4, left1r5, left1r6, left1r7, left1r8,
    left1r9, left1r10, left1r11, left1r12, left1r13, left1r14, left1r15, left1r16,
    left1r17]

private def ds1 : Array ℕ :=
  #[1, 19, 19, 19, 19, 19, 19, 19, 19, 57, 2109, 2109, 6327, 3233097, 6466194, 19398582,
    0, 0]

private def mU (b : Bool) : Matrix (J b) (J b) ℤ := fun i j =>
  (((if b then mU1 else mU0).getD i.val #[]).getD j.val 0)

private def mV (b : Bool) : Matrix (J b) (J b) ℤ := fun i j =>
  (((if b then mV1 else mV0).getD i.val #[]).getD j.val 0)

private def iU (b : Bool) : Matrix (J b) (J b) ℤ := fun i j =>
  (((if b then iU1 else iU0).getD i.val #[]).getD j.val 0)

private def iV (b : Bool) : Matrix (J b) (J b) ℤ := fun i j =>
  (((if b then iV1 else iV0).getD i.val #[]).getD j.val 0)

private def left (b : Bool) : Matrix (J b) (J b) ℤ := fun i j =>
  (((if b then left1 else left0).getD i.val #[]).getD j.val 0)

private def d (b : Bool) (j : J b) : ℕ :=
  (if b then ds1 else ds0).getD j.val 0

private def job (b : Bool) (i j : J b) : Prop :=
  ((mU b) * (iU b)) i j = (1 : Matrix (J b) (J b) ℤ) i j ∧
    ((iU b) * (mU b)) i j = (1 : Matrix (J b) (J b) ℤ) i j ∧
      ((mV b) * (iV b)) i j = (1 : Matrix (J b) (J b) ℤ) i j ∧
        ((iV b) * (mV b)) i j = (1 : Matrix (J b) (J b) ℤ) i j ∧
          ((mU b) * h b) i j = left b i j ∧
            ((left b) * (mV b)) i j = Matrix.diagonal (fun j => (d b j : ℤ)) i j

private instance instWendtChecks (b : Bool) (i j : J b) : Decidable (job b i j) := by
  unfold job; infer_instance

private lemma jfalse0 : ∀ j : J false, job false 0 j := by decide +kernel

private lemma jfalse1 : ∀ j : J false, job false 1 j := by decide +kernel

private lemma jfalse2 : ∀ j : J false, job false 2 j := by decide +kernel

private lemma jfalse3 : ∀ j : J false, job false 3 j := by decide +kernel

private lemma jfalse4 : ∀ j : J false, job false 4 j := by decide +kernel

private lemma jfalse5 : ∀ j : J false, job false 5 j := by decide +kernel

private lemma jfalse6 : ∀ j : J false, job false 6 j := by decide +kernel

private lemma jfalse7 : ∀ j : J false, job false 7 j := by decide +kernel

private lemma jfalse8 : ∀ j : J false, job false 8 j := by decide +kernel

private lemma jfalse9 : ∀ j : J false, job false 9 j := by decide +kernel

private lemma jfalse10 : ∀ j : J false, job false 10 j := by decide +kernel

private lemma jfalse11 : ∀ j : J false, job false 11 j := by decide +kernel

private lemma allfalse (i : J false) : ∀ j : J false, job false i j := by
  fin_cases i
  · exact jfalse0
  · exact jfalse1
  · exact jfalse2
  · exact jfalse3
  · exact jfalse4
  · exact jfalse5
  · exact jfalse6
  · exact jfalse7
  · exact jfalse8
  · exact jfalse9
  · exact jfalse10
  · exact jfalse11

private lemma jtrue0 : ∀ j : J true, job true 0 j := by decide +kernel

private lemma jtrue1 : ∀ j : J true, job true 1 j := by decide +kernel

private lemma jtrue2 : ∀ j : J true, job true 2 j := by decide +kernel

private lemma jtrue3 : ∀ j : J true, job true 3 j := by decide +kernel

private lemma jtrue4 : ∀ j : J true, job true 4 j := by decide +kernel

private lemma jtrue5 : ∀ j : J true, job true 5 j := by decide +kernel

private lemma jtrue6 : ∀ j : J true, job true 6 j := by decide +kernel

private lemma jtrue7 : ∀ j : J true, job true 7 j := by decide +kernel

private lemma jtrue8 : ∀ j : J true, job true 8 j := by decide +kernel

private lemma jtrue9 : ∀ j : J true, job true 9 j := by decide +kernel

private lemma jtrue10 : ∀ j : J true, job true 10 j := by decide +kernel

private lemma jtrue11 : ∀ j : J true, job true 11 j := by decide +kernel

private lemma jtrue12 : ∀ j : J true, job true 12 j := by decide +kernel

private lemma jtrue13 : ∀ j : J true, job true 13 j := by decide +kernel

private lemma jtrue14 : ∀ j : J true, job true 14 j := by decide +kernel

private lemma jtrue15 : ∀ j : J true, job true 15 j := by decide +kernel

private lemma jtrue16 : ∀ j : J true, job true 16 j := by decide +kernel

private lemma jtrue17 : ∀ j : J true, job true 17 j := by decide +kernel

private lemma alltrue (i : J true) : ∀ j : J true, job true i j := by
  fin_cases i
  · exact jtrue0
  · exact jtrue1
  · exact jtrue2
  · exact jtrue3
  · exact jtrue4
  · exact jtrue5
  · exact jtrue6
  · exact jtrue7
  · exact jtrue8
  · exact jtrue9
  · exact jtrue10
  · exact jtrue11
  · exact jtrue12
  · exact jtrue13
  · exact jtrue14
  · exact jtrue15
  · exact jtrue16
  · exact jtrue17

private lemma matrixJob (b : Bool) :
    (mU b) * (iU b) = 1 ∧
      (iU b) * (mU b) = 1 ∧
        (mV b) * (iV b) = 1 ∧
          (iV b) * (mV b) = 1 ∧ (mU b) * h b * (mV b) = diagonal (fun j => (d b j : ℤ)) := by
  have z : ∀ i j : J b, job b i j := by
    cases b
    · exact allfalse
    · exact alltrue
  have e : mU b * h b = left b := Matrix.ext fun i j => (z i j).2.2.2.2.1
  exact
    ⟨Matrix.ext fun i j => (z i j).1, Matrix.ext fun i j => (z i j).2.1,
      Matrix.ext fun i j => (z i j).2.2.1, Matrix.ext fun i j => (z i j).2.2.2.1,
      e ▸ Matrix.ext fun i j => (z i j).2.2.2.2.2⟩

private noncomputable def cyclo (k : ℕ) : ℤ[X] :=
  X ^ k - 1

private lemma mon (b : Bool) : (cyclo (k b)).Monic := by
  unfold cyclo
  apply monic_X_pow_sub; cases b <;> norm_num [k]

private lemma degree (b : Bool) : (cyclo (k b)).natDegree = k b := by
  unfold cyclo
  change (X ^ (k b) - C (1 : ℤ)).natDegree = _; exact natDegree_X_pow_sub_C (1 : ℤ)

private abbrev R (b : Bool) :=
  AdjoinRoot (cyclo (k b))

private noncomputable def t (b : Bool) : R b :=
  AdjoinRoot.root _

private lemma tpow (b : Bool) : t b ^ (k b) = 1 := by
  change (AdjoinRoot.mk (cyclo (k b)) X) ^ k b = 1
  rw [← map_pow, ← map_one (AdjoinRoot.mk (cyclo (k b))), ← sub_eq_zero, ← map_sub]
  exact AdjoinRoot.mk_self

private noncomputable def bas (b : Bool) : Module.Basis (J b) ℤ (R b) :=
  (AdjoinRoot.powerBasis' (mon b)).basis.reindex (finCongr (degree b))

private lemma basisP (b : Bool) (i : J b) : bas b i = t b ^ i.val := by
  simp only [bas, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen, t]
  rfl

private lemma ac0x0 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 0 = ∑ i : Fin 12, (h false i 0 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 0 =
        (![1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination (1 * x ^ 0) * hx

private lemma ac0x1 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 1 = ∑ i : Fin 12, (h false i 1 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 1 =
        (![12, 1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination (12 * x ^ 0 + 1 * x ^ 1) * hx

private lemma ac0x2 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 2 = ∑ i : Fin 12, (h false i 2 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 2 =
        (![66, 12, 1, 12, 66, 220, 495, 792, 924, 792, 495, 220] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination (66 * x ^ 0 + 12 * x ^ 1 + 1 * x ^ 2) * hx

private lemma ac0x3 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 3 = ∑ i : Fin 12, (h false i 3 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 3 =
        (![220, 66, 12, 1, 12, 66, 220, 495, 792, 924, 792, 495] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination (220 * x ^ 0 + 66 * x ^ 1 + 12 * x ^ 2 + 1 * x ^ 3) * hx

private lemma ac0x4 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 4 = ∑ i : Fin 12, (h false i 4 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 4 =
        (![495, 220, 66, 12, 1, 12, 66, 220, 495, 792, 924, 792] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (495 * x ^ 0 + 220 * x ^ 1 + 66 * x ^ 2 + 12 * x ^ 3 + 1 * x ^ 4) * hx

private lemma ac0x5 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 5 = ∑ i : Fin 12, (h false i 5 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 5 =
        (![792, 495, 220, 66, 12, 1, 12, 66, 220, 495, 792, 924] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (792 * x ^ 0 + 495 * x ^ 1 + 220 * x ^ 2 + 66 * x ^ 3 + 12 * x ^ 4 + 1 * x ^ 5) * hx

private lemma ac0x6 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 6 = ∑ i : Fin 12, (h false i 6 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 6 =
        (![924, 792, 495, 220, 66, 12, 1, 12, 66, 220, 495, 792] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (924 * x ^ 0 + 792 * x ^ 1 + 495 * x ^ 2 + 220 * x ^ 3 + 66 * x ^ 4 + 12 * x ^ 5 +
        1 * x ^ 6) *
      hx

private lemma ac0x7 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 7 = ∑ i : Fin 12, (h false i 7 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 7 =
        (![792, 924, 792, 495, 220, 66, 12, 1, 12, 66, 220, 495] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (792 * x ^ 0 + 924 * x ^ 1 + 792 * x ^ 2 + 495 * x ^ 3 + 220 * x ^ 4 + 66 * x ^ 5 +
          12 * x ^ 6 +
        1 * x ^ 7) *
      hx

private lemma ac0x8 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 8 = ∑ i : Fin 12, (h false i 8 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 8 =
        (![495, 792, 924, 792, 495, 220, 66, 12, 1, 12, 66, 220] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (495 * x ^ 0 + 792 * x ^ 1 + 924 * x ^ 2 + 792 * x ^ 3 + 495 * x ^ 4 + 220 * x ^ 5 +
            66 * x ^ 6 +
          12 * x ^ 7 +
        1 * x ^ 8) *
      hx

private lemma ac0x9 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 9 = ∑ i : Fin 12, (h false i 9 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 9 =
        (![220, 495, 792, 924, 792, 495, 220, 66, 12, 1, 12, 66] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (220 * x ^ 0 + 495 * x ^ 1 + 792 * x ^ 2 + 924 * x ^ 3 + 792 * x ^ 4 + 495 * x ^ 5 +
              220 * x ^ 6 +
            66 * x ^ 7 +
          12 * x ^ 8 +
        1 * x ^ 9) *
      hx

private lemma ac0x10 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 10 = ∑ i : Fin 12, (h false i 10 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 10 =
        (![66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1, 12] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (66 * x ^ 0 + 220 * x ^ 1 + 495 * x ^ 2 + 792 * x ^ 3 + 924 * x ^ 4 + 792 * x ^ 5 +
                495 * x ^ 6 +
              220 * x ^ 7 +
            66 * x ^ 8 +
          12 * x ^ 9 +
        1 * x ^ 10) *
      hx

private lemma ac0x11 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1) :
    ((x + 1) ^ 12 - 1) * x ^ 11 = ∑ i : Fin 12, (h false i 11 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 12,
      h false i 11 =
        (![12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1] : Fin 12 → ℤ) i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (12 * x ^ 0 + 66 * x ^ 1 + 220 * x ^ 2 + 495 * x ^ 3 + 792 * x ^ 4 + 924 * x ^ 5 +
                  792 * x ^ 6 +
                495 * x ^ 7 +
              220 * x ^ 8 +
            66 * x ^ 9 +
          12 * x ^ 10 +
        1 * x ^ 11) *
      hx

private lemma rootAction0 {T : Type*} [CommRing T] (x : T) (hx : x ^ 12 = 1)
    (j : Fin 12) :
    ((x + 1) ^ 12 - 1) * x ^ j.val = ∑ i : Fin 12, (h false i j : ℤ) • x ^ i.val := by
  fin_cases j
  · exact ac0x0 x hx
  · exact ac0x1 x hx
  · exact ac0x2 x hx
  · exact ac0x3 x hx
  · exact ac0x4 x hx
  · exact ac0x5 x hx
  · exact ac0x6 x hx
  · exact ac0x7 x hx
  · exact ac0x8 x hx
  · exact ac0x9 x hx
  · exact ac0x10 x hx
  · exact ac0x11 x hx

private lemma ac1x0 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 0 = ∑ i : Fin 18, (h true i 0 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 0 =
        (![1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564,
              8568, 3060, 816, 153, 18] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination (1 * x ^ 0) * hx

private lemma ac1x1 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 1 = ∑ i : Fin 18, (h true i 1 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 1 =
        (![18, 1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824,
              18564, 8568, 3060, 816, 153] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination (18 * x ^ 0 + 1 * x ^ 1) * hx

private lemma ac1x2 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 2 = ∑ i : Fin 18, (h true i 2 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 2 =
        (![153, 18, 1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824,
              18564, 8568, 3060, 816] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination (153 * x ^ 0 + 18 * x ^ 1 + 1 * x ^ 2) * hx

private lemma ac1x3 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 3 = ∑ i : Fin 18, (h true i 3 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 3 =
        (![816, 153, 18, 1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758,
              31824, 18564, 8568, 3060] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination (816 * x ^ 0 + 153 * x ^ 1 + 18 * x ^ 2 + 1 * x ^ 3) * hx

private lemma ac1x4 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 4 = ∑ i : Fin 18, (h true i 4 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 4 =
        (![3060, 816, 153, 18, 1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620,
              43758, 31824, 18564, 8568] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (3060 * x ^ 0 + 816 * x ^ 1 + 153 * x ^ 2 + 18 * x ^ 3 + 1 * x ^ 4) * hx

private lemma ac1x5 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 5 = ∑ i : Fin 18, (h true i 5 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 5 =
        (![8568, 3060, 816, 153, 18, 1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758,
              48620, 43758, 31824, 18564] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (8568 * x ^ 0 + 3060 * x ^ 1 + 816 * x ^ 2 + 153 * x ^ 3 + 18 * x ^ 4 + 1 * x ^ 5) *
      hx

private lemma ac1x6 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 6 = ∑ i : Fin 18, (h true i 6 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 6 =
        (![18564, 8568, 3060, 816, 153, 18, 1, 18, 153, 816, 3060, 8568, 18564, 31824,
              43758, 48620, 43758, 31824] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (18564 * x ^ 0 + 8568 * x ^ 1 + 3060 * x ^ 2 + 816 * x ^ 3 + 153 * x ^ 4 +
          18 * x ^ 5 +
        1 * x ^ 6) *
      hx

private lemma ac1x7 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 7 = ∑ i : Fin 18, (h true i 7 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 7 =
        (![31824, 18564, 8568, 3060, 816, 153, 18, 1, 18, 153, 816, 3060, 8568, 18564,
              31824, 43758, 48620, 43758] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (31824 * x ^ 0 + 18564 * x ^ 1 + 8568 * x ^ 2 + 3060 * x ^ 3 + 816 * x ^ 4 +
            153 * x ^ 5 +
          18 * x ^ 6 +
        1 * x ^ 7) *
      hx

private lemma ac1x8 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 8 = ∑ i : Fin 18, (h true i 8 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 8 =
        (![43758, 31824, 18564, 8568, 3060, 816, 153, 18, 1, 18, 153, 816, 3060, 8568,
              18564, 31824, 43758, 48620] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (43758 * x ^ 0 + 31824 * x ^ 1 + 18564 * x ^ 2 + 8568 * x ^ 3 + 3060 * x ^ 4 +
              816 * x ^ 5 +
            153 * x ^ 6 +
          18 * x ^ 7 +
        1 * x ^ 8) *
      hx

private lemma ac1x9 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 9 = ∑ i : Fin 18, (h true i 9 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 9 =
        (![48620, 43758, 31824, 18564, 8568, 3060, 816, 153, 18, 1, 18, 153, 816, 3060,
              8568, 18564, 31824, 43758] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (48620 * x ^ 0 + 43758 * x ^ 1 + 31824 * x ^ 2 + 18564 * x ^ 3 + 8568 * x ^ 4 +
                3060 * x ^ 5 +
              816 * x ^ 6 +
            153 * x ^ 7 +
          18 * x ^ 8 +
        1 * x ^ 9) *
      hx

private lemma ac1x10 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 10 = ∑ i : Fin 18, (h true i 10 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 10 =
        (![43758, 48620, 43758, 31824, 18564, 8568, 3060, 816, 153, 18, 1, 18, 153, 816,
              3060, 8568, 18564, 31824] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (43758 * x ^ 0 + 48620 * x ^ 1 + 43758 * x ^ 2 + 31824 * x ^ 3 + 18564 * x ^ 4 +
                  8568 * x ^ 5 +
                3060 * x ^ 6 +
              816 * x ^ 7 +
            153 * x ^ 8 +
          18 * x ^ 9 +
        1 * x ^ 10) *
      hx

private lemma ac1x11 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 11 = ∑ i : Fin 18, (h true i 11 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 11 =
        (![31824, 43758, 48620, 43758, 31824, 18564, 8568, 3060, 816, 153, 18, 1, 18, 153,
              816, 3060, 8568, 18564] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (31824 * x ^ 0 + 43758 * x ^ 1 + 48620 * x ^ 2 + 43758 * x ^ 3 + 31824 * x ^ 4 +
                    18564 * x ^ 5 +
                  8568 * x ^ 6 +
                3060 * x ^ 7 +
              816 * x ^ 8 +
            153 * x ^ 9 +
          18 * x ^ 10 +
        1 * x ^ 11) *
      hx

private lemma ac1x12 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 12 = ∑ i : Fin 18, (h true i 12 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 12 =
        (![18564, 31824, 43758, 48620, 43758, 31824, 18564, 8568, 3060, 816, 153, 18, 1,
              18, 153, 816, 3060, 8568] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (18564 * x ^ 0 + 31824 * x ^ 1 + 43758 * x ^ 2 + 48620 * x ^ 3 + 43758 * x ^ 4 +
                      31824 * x ^ 5 +
                    18564 * x ^ 6 +
                  8568 * x ^ 7 +
                3060 * x ^ 8 +
              816 * x ^ 9 +
            153 * x ^ 10 +
          18 * x ^ 11 +
        1 * x ^ 12) *
      hx

private lemma ac1x13 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 13 = ∑ i : Fin 18, (h true i 13 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 13 =
        (![8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564, 8568, 3060, 816, 153,
              18, 1, 18, 153, 816, 3060] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (8568 * x ^ 0 + 18564 * x ^ 1 + 31824 * x ^ 2 + 43758 * x ^ 3 + 48620 * x ^ 4 +
                        43758 * x ^ 5 +
                      31824 * x ^ 6 +
                    18564 * x ^ 7 +
                  8568 * x ^ 8 +
                3060 * x ^ 9 +
              816 * x ^ 10 +
            153 * x ^ 11 +
          18 * x ^ 12 +
        1 * x ^ 13) *
      hx

private lemma ac1x14 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 14 = ∑ i : Fin 18, (h true i 14 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 14 =
        (![3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564, 8568, 3060, 816,
              153, 18, 1, 18, 153, 816] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (3060 * x ^ 0 + 8568 * x ^ 1 + 18564 * x ^ 2 + 31824 * x ^ 3 + 43758 * x ^ 4 +
                          48620 * x ^ 5 +
                        43758 * x ^ 6 +
                      31824 * x ^ 7 +
                    18564 * x ^ 8 +
                  8568 * x ^ 9 +
                3060 * x ^ 10 +
              816 * x ^ 11 +
            153 * x ^ 12 +
          18 * x ^ 13 +
        1 * x ^ 14) *
      hx

private lemma ac1x15 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 15 = ∑ i : Fin 18, (h true i 15 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 15 =
        (![816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564, 8568, 3060,
              816, 153, 18, 1, 18, 153] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (816 * x ^ 0 + 3060 * x ^ 1 + 8568 * x ^ 2 + 18564 * x ^ 3 + 31824 * x ^ 4 +
                            43758 * x ^ 5 +
                          48620 * x ^ 6 +
                        43758 * x ^ 7 +
                      31824 * x ^ 8 +
                    18564 * x ^ 9 +
                  8568 * x ^ 10 +
                3060 * x ^ 11 +
              816 * x ^ 12 +
            153 * x ^ 13 +
          18 * x ^ 14 +
        1 * x ^ 15) *
      hx

private lemma ac1x16 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 16 = ∑ i : Fin 18, (h true i 16 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 16 =
        (![153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564, 8568,
              3060, 816, 153, 18, 1, 18] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (153 * x ^ 0 + 816 * x ^ 1 + 3060 * x ^ 2 + 8568 * x ^ 3 + 18564 * x ^ 4 +
                              31824 * x ^ 5 +
                            43758 * x ^ 6 +
                          48620 * x ^ 7 +
                        43758 * x ^ 8 +
                      31824 * x ^ 9 +
                    18564 * x ^ 10 +
                  8568 * x ^ 11 +
                3060 * x ^ 12 +
              816 * x ^ 13 +
            153 * x ^ 14 +
          18 * x ^ 15 +
        1 * x ^ 16) *
      hx

private lemma ac1x17 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1) :
    ((x + 1) ^ 18 - 1) * x ^ 17 = ∑ i : Fin 18, (h true i 17 : ℤ) • x ^ i.val := by
  have e :
    ∀ i : Fin 18,
      h true i 17 =
        (![18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564,
              8568, 3060, 816, 153, 18, 1] :
            Fin 18 → ℤ)
          i :=
    by decide +kernel
  simp only [e, Fin.sum_univ_succ]; norm_num [smul_eq_mul]
  linear_combination
    (18 * x ^ 0 + 153 * x ^ 1 + 816 * x ^ 2 + 3060 * x ^ 3 + 8568 * x ^ 4 +
                                18564 * x ^ 5 +
                              31824 * x ^ 6 +
                            43758 * x ^ 7 +
                          48620 * x ^ 8 +
                        43758 * x ^ 9 +
                      31824 * x ^ 10 +
                    18564 * x ^ 11 +
                  8568 * x ^ 12 +
                3060 * x ^ 13 +
              816 * x ^ 14 +
            153 * x ^ 15 +
          18 * x ^ 16 +
        1 * x ^ 17) *
      hx

private lemma rootAction1 {T : Type*} [CommRing T] (x : T) (hx : x ^ 18 = 1)
    (j : Fin 18) :
    ((x + 1) ^ 18 - 1) * x ^ j.val = ∑ i : Fin 18, (h true i j : ℤ) • x ^ i.val := by
  fin_cases j
  · exact ac1x0 x hx
  · exact ac1x1 x hx
  · exact ac1x2 x hx
  · exact ac1x3 x hx
  · exact ac1x4 x hx
  · exact ac1x5 x hx
  · exact ac1x6 x hx
  · exact ac1x7 x hx
  · exact ac1x8 x hx
  · exact ac1x9 x hx
  · exact ac1x10 x hx
  · exact ac1x11 x hx
  · exact ac1x12 x hx
  · exact ac1x13 x hx
  · exact ac1x14 x hx
  · exact ac1x15 x hx
  · exact ac1x16 x hx
  · exact ac1x17 x hx

private lemma action (b : Bool) (j : J b) :
    ((t b + 1) ^ (k b) - 1) * bas b j = ∑ i : J b, (h b i j) • bas b i := by
  simp only [basisP]; cases b
  · exact rootAction0 _ (tpow false) j
  · exact rootAction1 _ (tpow true) j

private lemma ranks {K : Type*} [Field K] [DecidableEq K] (b : Bool) :
    ((h b).map (Int.castRingHom K)).rank =
      (univ.filter (fun i : J b => (d b i : K) ≠ 0)).card := by
  let f := Int.castRingHom K; obtain ⟨hu, _, hv, _, hd⟩ := matrixJob b
  have hu' : IsUnit ((mU b).map f).det := by
    have e := congrArg (fun M : Matrix (J b) (J b) ℤ => M.map f) hu
    rw [Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f)] at e
    have hdet : ((mU b).map f).det * ((iU b).map f).det = 1 := by
      rw [← Matrix.det_mul, e, Matrix.det_one]
    exact ⟨⟨_, _, hdet, (mul_comm _ _).trans hdet⟩, rfl⟩
  have hv' : IsUnit ((mV b).map f).det := by
    have e := congrArg (fun M : Matrix (J b) (J b) ℤ => M.map f) hv
    rw [Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f)] at e
    have hdet : ((mV b).map f).det * ((iV b).map f).det = 1 := by
      rw [← Matrix.det_mul, e, Matrix.det_one]
    exact ⟨⟨_, _, hdet, (mul_comm _ _).trans hdet⟩, rfl⟩
  have eq := congrArg (fun M : Matrix (J b) (J b) ℤ => M.map f) hd
  change _ = (diagonal (fun j => (d b j : ℤ))).map f at eq
  rw [Matrix.diagonal_map (map_zero f)] at eq
  calc
    _ = (((mU b).map f) * ((h b).map f) * ((mV b).map f)).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hv',
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu']
    _ = _ := by
      rw [show
          ((mU b).map f) * ((h b).map f) * ((mV b).map f) =
            diagonal (fun j => (d b j : K))
          by simpa only [Matrix.map_mul, map_natCast] using eq,
        Matrix.rank_diagonal]
      simp only [Fintype.card_subtype]

private def exceptional (b : Bool) (n : ℕ) : ℕ :=
  if b then
    if n = 2 then 4
    else
      if n = 3 then 9
      else if n = 7 ∨ n = 73 then 5 else if n = 19 then 17 else if n = 37 then 8 else 2
  else
    if n = 2 then 8
    else if n = 3 then 3 else if n = 5 ∨ n = 7 then 5 else if n = 13 then 11 else 2

private def primes (b : Bool) : Finset ℕ :=
  if b then { 2, 3, 7, 19, 37, 73 } else { 2, 3, 5, 7, 13 }

private lemma support (b : Bool) (i : J b) (n : ℕ) (hp : n.Prime) (hn : n ∉ primes b) :
    n ∣ d b i ↔ d b i = 0 := by
  constructor
  · intro h; by_contra ne; have a := Nat.mem_primeFactors.mpr ⟨hp, h, ne⟩
    have c : ∀ b : Bool, ∀ i : J b, (d b i).primeFactors ⊆ primes b := by decide +kernel
    exact hn (c _ _ a)
  · rintro h; rw [h]; exact dvd_zero _

private lemma nullity (b : Bool) (n : ℕ) [Fact n.Prime] :
    k b - ((h b).map (Int.castRingHom (ZMod n))).rank = exceptional b n := by
  rw [ranks]; simp only [ne_eq, ZMod.natCast_eq_zero_iff]; by_cases hn : n ∈ primes b
  · cases b <;>
      simp only [primes, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton] at hn
    · rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [support b _ n Fact.out hn]
    have e : ∀ b : Bool, k b - (univ.filter (fun j : J b => d b j ≠ 0)).card = 2 := by
      decide +kernel
    rw [e]; cases b <;> simp_all [exceptional, primes]

private lemma commonQ0 (z : ℚ[X]) :
    z ∣ (X ^ 12 - 1) ∧ z ∣ ((X + 1) ^ 12 - 1) ↔ z ∣ X ^ 2 + X + 1 := by
  let f : ℚ[X] := X ^ 12 - 1; let g : ℚ[X] := (X + 1) ^ 12 - 1
  let h : ℚ[X] := X ^ 2 + X + 1
  have e :
    h =
      f *
          (C ((10920 : ℚ)⁻¹) *
            (-902 * X ^ 9 - 9471 * X ^ 8 - 43824 * X ^ 7 - 116413 * X ^ 6 -
                        193512 * X ^ 5 -
                      205887 * X ^ 4 -
                    139744 * X ^ 3 -
                  64086 * X ^ 2 -
                27420 * X -
              10920)) +
        g *
          (C ((10920 : ℚ)⁻¹) *
            (902 * X ^ 9 - 1353 * X ^ 8 + 528 * X ^ 7 + 935 * X ^ 6 - 1386 * X ^ 5 +
                    2288 * X ^ 3 -
                  3663 * X ^ 2 +
                3132 * X -
              1375)) := by
    have n : C ((10920 : ℚ)⁻¹) * (10920 : ℚ[X]) = 1 := by
      rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
    dsimp [h, f, g]; linear_combination -(1 + X + X ^ 2) * n
  constructor
  · rintro ⟨a, b⟩; change z ∣ h; rw [e]
    exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
  · intro hz
    exact
      ⟨hz.trans ⟨X ^ 10 - X ^ 9 + X ^ 7 - X ^ 6 + X ^ 4 - X ^ 3 + X - 1, by ring⟩,
        hz.trans
          ⟨X ^ 10 + 11 * X ^ 9 + 54 * X ^ 8 + 155 * X ^ 7 + 286 * X ^ 6 + 351 * X ^ 5 +
                    287 * X ^ 4 +
                  154 * X ^ 3 +
                54 * X ^ 2 +
              12 * X,
            by ring⟩⟩

private lemma commonQ1 (z : ℚ[X]) :
    z ∣ (X ^ 18 - 1) ∧ z ∣ ((X + 1) ^ 18 - 1) ↔ z ∣ X ^ 2 + X + 1 := by
  let f : ℚ[X] := X ^ 18 - 1; let g : ℚ[X] := (X + 1) ^ 18 - 1
  let h : ℚ[X] := X ^ 2 + X + 1
  have e :
    h =
      f *
          (C ((19398582 : ℚ)⁻¹) *
            (-1600822 * X ^ 15 - 26413563 * X ^ 14 - 202728060 * X ^ 13 -
                                      958763722 * X ^ 12 -
                                    3119221200 * X ^ 11 -
                                  7379395071 * X ^ 10 -
                                13083532690 * X ^ 9 -
                              17657426601 * X ^ 8 -
                            18247248486 * X ^ 7 -
                          14421004800 * X ^ 6 -
                        8652062178 * X ^ 5 -
                      3881889837 * X ^ 4 -
                    1266370086 * X ^ 3 -
                  294469461 * X ^ 2 -
                63545508 * X -
              19398582)) +
        g *
          (C ((19398582 : ℚ)⁻¹) *
            (1600822 * X ^ 15 - 2401233 * X ^ 14 + 1024488 * X ^ 13 + 1440835 * X ^ 12 -
                                  2569686 * X ^ 11 +
                                1149540 * X ^ 10 +
                              1453024 * X ^ 9 -
                            2581875 * X ^ 8 +
                          1024488 * X ^ 7 +
                        1621477 * X ^ 6 -
                      2421888 * X ^ 5 +
                    4022710 * X ^ 3 -
                  6475317 * X ^ 2 +
                5565444 * X -
              2452607)) := by
    have n : C ((19398582 : ℚ)⁻¹) * (19398582 : ℚ[X]) = 1 := by
      rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
    dsimp [h, f, g]; linear_combination -(1 + X + X ^ 2) * n
  constructor
  · rintro ⟨a, b⟩; change z ∣ h; rw [e]
    exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
  · intro hz
    exact
      ⟨hz.trans
          ⟨X ^ 16 - X ^ 15 + X ^ 13 - X ^ 12 + X ^ 10 - X ^ 9 + X ^ 7 - X ^ 6 + X ^ 4 -
                  X ^ 3 +
                X -
              1,
            by ring⟩,
        hz.trans
          ⟨X ^ 16 + 17 * X ^ 15 + 135 * X ^ 14 + 664 * X ^ 13 + 2261 * X ^ 12 +
                                  5643 * X ^ 11 +
                                10660 * X ^ 10 +
                              15521 * X ^ 9 +
                            17577 * X ^ 8 +
                          15522 * X ^ 7 +
                        10659 * X ^ 6 +
                      5643 * X ^ 5 +
                    2262 * X ^ 4 +
                  663 * X ^ 3 +
                135 * X ^ 2 +
              18 * X,
            by ring⟩⟩

private lemma commonTwo0 (z : (ZMod 2)[X]) :
    z ∣ (X ^ 12 - 1) ∧ z ∣ ((X + 1) ^ 12 - 1) ↔ z ∣ (X ^ 2 + X + 1) ^ 4 := by
  have hz : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have e :
    ((X ^ 2 + X + 1) ^ 4 : (ZMod 2)[X]) = (X ^ 12 - 1) * (1) + ((X + 1) ^ 12 - 1) * (1) := by
    linear_combination
      (-X ^ 12 - 6 * X ^ 11 - 33 * X ^ 10 - 110 * X ^ 9 - 247 * X ^ 8 - 394 * X ^ 7 -
                      457 * X ^ 6 -
                    388 * X ^ 5 -
                  238 * X ^ 4 -
                102 * X ^ 3 -
              28 * X ^ 2 -
            4 * X +
          1) *
        hz
  constructor
  · rintro ⟨a, b⟩; rw [e]
    exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
  · intro h
    exact
      ⟨h.trans
          ⟨1 + X ^ 4, by
            linear_combination
              (-2 * X ^ 11 - 5 * X ^ 10 - 8 * X ^ 9 - 10 * X ^ 8 - 10 * X ^ 7 -
                              10 * X ^ 6 -
                            10 * X ^ 5 -
                          10 * X ^ 4 -
                        8 * X ^ 3 -
                      5 * X ^ 2 -
                    2 * X -
                  1) *
                hz⟩,
        h.trans
          ⟨X ^ 4, by
            linear_combination
              (4 * X ^ 11 + 28 * X ^ 10 + 102 * X ^ 9 + 238 * X ^ 8 + 388 * X ^ 7 +
                            457 * X ^ 6 +
                          394 * X ^ 5 +
                        247 * X ^ 4 +
                      110 * X ^ 3 +
                    33 * X ^ 2 +
                  6 * X) *
                hz⟩⟩

private lemma commonTwo1 (z : (ZMod 2)[X]) :
    z ∣ (X ^ 18 - 1) ∧ z ∣ ((X + 1) ^ 18 - 1) ↔ z ∣ (X ^ 2 + X + 1) ^ 2 := by
  have hz : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have e :
    ((X ^ 2 + X + 1) ^ 2 : (ZMod 2)[X]) =
      (X ^ 18 - 1) * (1 + X ^ 2) + ((X + 1) ^ 18 - 1) * (X ^ 2) := by
    linear_combination
      (-X ^ 20 - 9 * X ^ 19 - 77 * X ^ 18 - 408 * X ^ 17 - 1530 * X ^ 16 - 4284 * X ^ 15 -
                                      9282 * X ^ 14 -
                                    15912 * X ^ 13 -
                                  21879 * X ^ 12 -
                                24310 * X ^ 11 -
                              21879 * X ^ 10 -
                            15912 * X ^ 9 -
                          9282 * X ^ 8 -
                        4284 * X ^ 7 -
                      1530 * X ^ 6 -
                    408 * X ^ 5 -
                  76 * X ^ 4 -
                8 * X ^ 3 +
              2 * X ^ 2 +
            X +
          1) *
        hz
  constructor
  · rintro ⟨a, b⟩; rw [e]
    exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
  · intro h
    exact
      ⟨h.trans
          ⟨1 + X ^ 2 + X ^ 6 + X ^ 8 + X ^ 12 + X ^ 14, by
            linear_combination
              (-X ^ 17 - 2 * X ^ 16 - 2 * X ^ 15 - 2 * X ^ 14 - X ^ 13 - X ^ 12 - X ^ 11 -
                                      2 * X ^ 10 -
                                    2 * X ^ 9 -
                                  2 * X ^ 8 -
                                X ^ 7 -
                              X ^ 6 -
                            X ^ 5 -
                          2 * X ^ 4 -
                        2 * X ^ 3 -
                      2 * X ^ 2 -
                    X -
                  1) *
                hz⟩,
        h.trans
          ⟨X ^ 2 + X ^ 4 + X ^ 8 + X ^ 10 + X ^ 14, by
            linear_combination
              (8 * X ^ 17 + 75 * X ^ 16 + 407 * X ^ 15 + 1529 * X ^ 14 + 4283 * X ^ 13 +
                                        9280 * X ^ 12 +
                                      15910 * X ^ 11 +
                                    21877 * X ^ 10 +
                                  24309 * X ^ 9 +
                                21878 * X ^ 8 +
                              15911 * X ^ 7 +
                            9280 * X ^ 6 +
                          4282 * X ^ 5 +
                        1528 * X ^ 4 +
                      407 * X ^ 3 +
                    76 * X ^ 2 +
                  9 * X) *
                hz⟩⟩

/-- **Integral Wendt intersections at orders twelve and eighteen.**
Let $Q_k=\mathbf Z[T]/(T^k-1,(T+1)^k-1)$ for $k=12,18$. In both cases the two
polynomials have gcd $T^2+T+1$ over $\mathbf Q$, and the quotient has free rank two.
For twelve the nontrivial torsion factors are 13 three times, 26 three times,
then 910, 3640 and 10920. For eighteen they are 19 eight times, 57 once,
2109 twice, then 6327, 3233097, 6466194 and 19398582. Each form also has one unit factor.

The dimension after reduction is two except at the primes dividing the torsion.
At order twelve it is 8 at two, 3 at three, 5 at five and seven, and 11 at thirteen.
At order eighteen it is 4 at two, 9 at three, 5 at seven and 73, 17 at nineteen,
and 8 at 37. In characteristic two the gcd is $(T^2+T+1)^4$ at twelve and
$(T^2+T+1)^2$ at eighteen; dimension is not the number of distinct roots.
Multiplication by $(T+1)^k-1$ on the power basis of $\mathbf Z[T]/(T^k-1)$
gives an integral matrix, whose Smith form supplies the invariant factors.

Source: Henri Cohen,
[Explicit Methods for Solving Diophantine Equations](https://swc-math.github.io/aws/2006/06CohenNotes.pdf#page=13),
§3.1, Proposition 3.1, pp. 12–14. The resultant and its vanishing when six divides the
order come from the lecture; the cokernels and exceptional dimensions are derived here. -/
public theorem integral_wendt_intersections_at_orders_twelve_and_eighteen (b : Bool) :
    let n := if b then 18 else 12
    let f : ℤ[X] := X ^ n - 1
    let t := AdjoinRoot.root f
    let M : Matrix (Fin n) (Fin n) ℤ := fun i j =>
      (n.choose ((i.val + n - j.val) % n) : ℕ)
    let s (i : Fin n) : ℕ :=
      (if b then
            (#[1, 19, 19, 19, 19, 19, 19, 19, 19, 57, 2109, 2109, 6327, 3233097, 6466194,
                19398582, 0, 0] :
              Array ℕ)
          else (#[1, 13, 13, 13, 26, 26, 26, 910, 3640, 10920, 0, 0] : Array ℕ)).getD
        i.val 0
    (∃ B : Module.Basis (Fin n) ℤ (AdjoinRoot f),
        (∀ i, B i = t ^ i.val) ∧ ∀ j, ((t + 1) ^ n - 1) * B j = ∑ i, M i j • B i) ∧
      (∃ U U' V V' : Matrix (Fin n) (Fin n) ℤ,
          U * U' = 1 ∧
            U' * U = 1 ∧
              V * V' = 1 ∧ V' * V = 1 ∧ U * M * V = diagonal (fun j => (s j : ℤ))) ∧
        (∀ p : ℕ,
            ∀ [Fact p.Prime],
              n - (M.map (Int.castRingHom (ZMod p))).rank =
                if b then
                  if p = 2 then 4
                  else
                    if p = 3 then 9
                    else
                      if p = 7 ∨ p = 73 then 5
                      else if p = 19 then 17 else if p = 37 then 8 else 2
                else
                  if p = 2 then 8
                  else
                    if p = 3 then 3
                    else if p = 5 ∨ p = 7 then 5 else if p = 13 then 11 else 2) ∧
          (∀ z : ℚ[X], z ∣ X ^ n - 1 ∧ z ∣ (X + 1) ^ n - 1 ↔ z ∣ X ^ 2 + X + 1) ∧
            ∀ z : (ZMod 2)[X],
              z ∣ X ^ n - 1 ∧ z ∣ (X + 1) ^ n - 1 ↔
                z ∣ (X ^ 2 + X + 1) ^ (if b then 2 else 4) := by
  intro n f t M s
  refine
    ⟨⟨bas b, basisP b, action b⟩, ⟨mU b, iU b, mV b, iV b, matrixJob b⟩, nullity b, ?_,
      ?_⟩
  · cases b
    · exact commonQ0
    · exact commonQ1
  · cases b
    · exact commonTwo0
    · exact commonTwo1


end WendtIntegralIntersections
