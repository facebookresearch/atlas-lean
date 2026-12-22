/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Exact finite moments of symplectic traces in ranks one to eight
-/
namespace SymplecticBoundaryMoments
open Finset
private abbrev V :=
  Fin 188

private def rd (v n : ℕ) : ℕ :=
  (v >>> (4 * n)) % 16

private def shapePack : Fin 38 → ℕ :=
  ![0x11100000002000000110000000100000000, 0x2200000112000011110000000300000012,
    0x12200001112000111110000000400000013, 0x11111100000005000000140000002300000113,
    0x12300001113000002220000112200011112, 0x600000015000000240000011400000033,
    0x1111300001222000111220011111201111111, 0x12400001114000001330000022300001123,
    0x700000016000000250000011500000034, 0x222200011222001111220111111211111111,
    0x23300001133000012230001112300111113, 0x4400000134000002240000112400011114,
    0x2600000116000000350000012500001115, 0x11122201111122111111120000000800000017,
    0x222300011223001111230111111300012222, 0x1112400111114000003330000123300011133,
    0x1111500000144000002340000113400001224, 0x111600000045000001350000022500001125,
    0x1800000027000001170000003600000126, 0x2222200112222011112221111112200000009,
    0x11113300012223001112230111112311111113, 0x11112401111114000013330000223300011233,
    0x33400001234000111340000222400011224, 0x122500011125001111150000024400001144,
    0x1111600000055000001450000023500001135, 0x111700000046000001360000022600001126,
    0x1900000028000001180000003700000127, 0x111111230012222201112222111112220000000a,
    0x11123301111133000222230011222301111223, 0x111112411111114000023330001133300012233,
    0x223400011234001111340001222400111224, 0x111111500000344000012440001114400001334,
    0x123500011135000022250001122500111125, 0x11111600000155000002450000114500000335,
    0x14600000236000011360000122600011126, 0x13700000227000011270001111700000056,
    0x11900000038000001280000111800000047, 0xb0000001a00000029]

private def shape (i : V) : ℕ :=
  (shapePack ⟨(i.val / 5) % 38, by omega⟩ >>> (32 * (i.val % 5))) % 2 ^ 32

private def edgesPack : Fin 188 → ℕ :=
  ![0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc01, 0xbcbcbcbcbcbcbcbcbcbcbcbcbc020003,
    0xbcbcbcbcbcbcbcbcbcbcbc0401bcbc05, 0xbcbcbcbcbcbcbcbcbcbcbcbcbc050106,
    0xbcbcbcbcbcbcbcbcbc0702bcbcbcbc08, 0xbcbcbcbcbcbcbcbcbcbcbc080309020a,
    0xbcbcbcbcbcbcbcbcbcbcbcbcbc0a030b, 0xbcbcbcbcbcbcbc0c04bcbcbcbcbcbc0d,
    0xbcbcbcbcbcbcbcbcbc0d05bcbc0e040f, 0xbcbcbcbcbcbcbcbcbcbcbc0e05bcbc10,
    0xbcbcbcbcbcbcbcbcbcbcbc0f06100511, 0xbcbcbcbcbcbcbcbcbcbcbcbcbc110612,
    0xbcbcbcbcbc1307bcbcbcbcbcbcbcbc14, 0xbcbcbcbcbcbcbc1408bcbcbcbc150717,
    0xbcbcbcbcbcbcbcbcbc15091608bcbc18, 0xbcbcbcbcbcbcbcbcbc170abcbc18081a,
    0xbcbcbcbcbcbcbcbcbcbcbc180a19091b, 0xbcbcbcbcbcbcbcbcbcbcbc1a0b1b0a1c,
    0xbcbcbcbcbcbcbcbcbcbcbcbcbc1c0b1d, 0xbcbcbc1e0cbcbcbcbcbcbcbcbcbcbc1f,
    0xbcbcbcbcbc1f0dbcbcbcbcbcbc200c22, 0xbcbcbcbcbcbcbc200ebcbc210dbcbc23,
    0xbcbcbcbcbcbcbcbcbc210ebcbcbcbc24, 0xbcbcbcbcbcbcbc220fbcbcbcbc230d26,
    0xbcbcbcbcbcbcbcbcbc2310240f250e27, 0xbcbcbcbcbcbcbcbcbcbcbc2510bcbc28,
    0xbcbcbcbcbcbcbcbcbc2611bcbc270f29, 0xbcbcbcbcbcbcbcbcbcbcbc271128102a,
    0xbcbcbcbcbcbcbcbcbcbcbc29122a112b, 0xbcbcbcbcbcbcbcbcbcbcbcbcbc2b122c,
    0xbc2d13bcbcbcbcbcbcbcbcbcbcbcbc2e, 0xbcbcbc2e14bcbcbcbcbcbcbcbc2f1332,
    0xbcbcbcbcbc2f15bcbcbcbc3014bcbc33, 0xbcbcbcbcbcbcbc30163115bcbcbcbc34,
    0xbcbcbcbcbc3217bcbcbcbcbcbc331437, 0xbcbcbcbcbcbcbc3318bcbc3417351538,
    0xbcbcbcbcbcbcbcbcbc3418bcbc361639, 0xbcbcbcbcbcbcbcbcbc35193618bcbc3a,
    0xbcbcbcbcbcbcbc371abcbcbcbc38173c, 0xbcbcbcbcbcbcbcbcbc381b391a3a183d,
    0xbcbcbcbcbcbcbcbcbcbcbc3a1b3b193e, 0xbcbcbcbcbcbcbcbcbc3c1cbcbc3d1a3f,
    0xbcbcbcbcbcbcbcbcbcbcbc3d1c3e1b40, 0xbcbcbcbcbcbcbcbcbcbcbc3f1d401c41,
    0xbcbcbcbcbcbcbcbcbcbcbcbcbc411d42, 0x1ebcbcbcbcbcbcbcbcbcbcbcbcbcbc43,
    0xbc431fbcbcbcbcbcbcbcbcbcbc441e47, 0xbcbcbc4420bcbcbcbcbcbc451fbcbc48,
    0xbcbcbcbcbc4521bcbc4620bcbcbcbc49, 0xbcbcbcbcbcbcbc4621bcbcbcbcbcbc4a,
    0xbcbcbc4722bcbcbcbcbcbcbcbc481f4e, 0xbcbcbcbcbc4823bcbcbcbc49224b204f,
    0xbcbcbcbcbcbcbc49244a23bcbc4c2150, 0xbcbcbcbcbcbcbc4b25bcbc4c23bcbc51,
    0xbcbcbcbcbcbcbcbcbc4c254d24bcbc52, 0xbcbcbcbcbc4e26bcbcbcbcbcbc4f2254,
    0xbcbcbcbcbcbcbc4f27bcbc5026512355, 0xbcbcbcbcbcbcbcbcbc5027bcbc522456,
    0xbcbcbcbcbcbcbcbcbc51285227532557, 0xbcbcbcbcbcbcbcbcbcbcbc5328bcbc58,
    0xbcbcbcbcbcbcbc5429bcbcbcbc552659, 0xbcbcbcbcbcbcbcbcbc552a562957275a,
    0xbcbcbcbcbcbcbcbcbcbcbc572a58285b, 0xbcbcbcbcbcbcbcbcbc592bbcbc5a295c,
    0xbcbcbcbcbcbcbcbcbcbcbc5a2b5b2a5d, 0xbcbcbcbcbcbcbcbcbcbcbc5c2c5d2b5e,
    0xbcbcbcbcbcbcbcbcbcbcbcbcbc5e2c5f, 0x2ebcbcbcbcbcbcbcbcbcbcbcbc602d64,
    0xbc602fbcbcbcbcbcbcbcbc612ebcbc65, 0xbcbcbc6130bcbcbcbc622fbcbcbcbc66,
    0xbcbcbcbcbc62316330bcbcbcbcbcbc67, 0xbc6432bcbcbcbcbcbcbcbcbcbc652e6c,
    0xbcbcbc6533bcbcbcbcbcbc6632682f6d, 0xbcbcbcbcbc6634bcbc6733bcbc69306e,
    0xbcbcbcbcbcbcbc6734bcbcbcbc6a316f, 0xbcbcbcbcbc6835bcbcbcbc6933bcbc70,
    0xbcbcbcbcbcbcbc69366a356b34bcbc71, 0xbcbcbcbcbcbcbcbcbc6b36bcbcbcbc72,
    0xbcbcbc6c37bcbcbcbcbcbcbcbc6d3275, 0xbcbcbcbcbc6d38bcbcbcbc6e37703376,
    0xbcbcbcbcbcbcbc6e396f38bcbc713477, 0xbcbcbcbcbcbcbc703abcbc7138733578,
    0xbcbcbcbcbcbcbcbcbc713a7239743679, 0xbcbcbcbcbcbcbcbcbc733b743abcbc7a,
    0xbcbcbcbcbc753cbcbcbcbcbcbc76377c, 0xbcbcbcbcbcbcbc763dbcbc773c78387d,
    0xbcbcbcbcbcbcbcbcbc773dbcbc79397e, 0xbcbcbcbcbcbcbcbcbc783e793d7a3a7f,
    0xbcbcbcbcbcbcbcbcbcbcbc7a3e7b3b80, 0xbcbcbcbcbcbcbc7c3fbcbcbcbc7d3c81,
    0xbcbcbcbcbcbcbcbcbc7d407e3f7f3d82, 0xbcbcbcbcbcbcbcbcbcbcbc7f40803e83,
    0xbcbcbcbcbcbcbcbcbc8141bcbc823f84, 0xbcbcbcbcbcbcbcbcbcbcbc8241834085,
    0xbcbcbcbcbcbcbcbcbcbcbc8442854186, 0xbcbcbcbcbcbcbcbcbcbcbcbcbc864287,
    0x44bcbcbcbcbcbcbcbcbcbc8843bcbc8b, 0xbc8845bcbcbcbcbcbc8944bcbcbcbc8c,
    0xbcbcbc8946bcbc8a45bcbcbcbcbcbc8d, 0xbcbcbcbcbc8a46bcbcbcbcbcbcbcbc8e,
    0x47bcbcbcbcbcbcbcbcbcbcbcbc8b4394, 0xbc8b48bcbcbcbcbcbcbcbc8c478f4495,
    0xbcbcbc8c49bcbcbcbc8d48bcbc904596, 0xbcbcbcbcbc8d4a8e49bcbcbcbc914697,
    0xbcbcbc8f4bbcbcbcbcbcbc9048bcbc98, 0xbcbcbcbcbc904cbcbc914b9249bcbc99,
    0xbcbcbcbcbcbcbc914cbcbc934abcbc9a, 0xbcbcbcbcbcbcbc924d934cbcbcbcbc9b,
    0xbc944ebcbcbcbcbcbcbcbcbcbc95479f, 0xbcbcbc954fbcbcbcbcbcbc964e9848a0,
    0xbcbcbcbcbc9650bcbc974fbcbc9949a1, 0xbcbcbcbcbcbcbc9750bcbcbcbc9a4aa2,
    0xbcbcbcbcbc9851bcbcbcbc994f9c4ba3, 0xbcbcbcbcbcbcbc99529a519b509d4ca4,
    0xbcbcbcbcbcbcbcbcbc9b52bcbc9e4da5, 0xbcbcbcbcbcbcbc9c53bcbc9d51bcbca6,
    0xbcbcbcbcbcbcbcbcbc9d539e52bcbca7, 0xbcbcbc9f54bcbcbcbcbcbcbcbca04ea9,
    0xbcbcbcbcbca055bcbcbcbca154a34faa, 0xbcbcbcbcbcbcbca156a255bcbca450ab,
    0xbcbcbcbcbcbcbca357bcbca455a651ac, 0xbcbcbcbcbcbcbcbcbca457a556a752ad,
    0xbcbcbcbcbcbcbcbcbca658a757a853ae, 0xbcbcbcbcbcbcbcbcbcbcbca858bcbcaf,
    0xbcbcbcbcbca959bcbcbcbcbcbcaa54b0, 0xbcbcbcbcbcbcbcaa5abcbcab59ac55b1,
    0xbcbcbcbcbcbcbcbcbcab5abcbcad56b2, 0xbcbcbcbcbcbcbcbcbcac5bad5aae57b3,
    0xbcbcbcbcbcbcbcbcbcbcbcae5baf58b4, 0xbcbcbcbcbcbcbcb05cbcbcbcbcb159b5,
    0xbcbcbcbcbcbcbcbcbcb15db25cb35ab6, 0xbcbcbcbcbcbcbcbcbcbcbcb35db45bb7,
    0xbcbcbcbcbcbcbcbcbcb55ebcbcb65cb8, 0xbcbcbcbcbcbcbcbcbcbcbcb65eb75db9,
    0xbcbcbcbcbcbcbcbcbcbcbcb85fb95eba, 0xbcbcbcbcbcbcbcbcbcbcbcbcbcba5fbb,
    0x61bcbcbcbcbcbcbcbcbc60bcbcbcbcbc, 0xbcbc62bcbcbcbcbc61bcbcbcbcbcbcbc,
    0xbcbcbcbc63bc62bcbcbcbcbcbcbcbcbc, 0x65bcbcbcbcbcbcbcbcbcbcbc64bc60bc,
    0xbcbc66bcbcbcbcbcbcbc65bcbcbc61bc, 0xbcbcbcbc67bcbcbc66bcbcbcbcbc62bc,
    0xbcbcbcbcbcbc67bcbcbcbcbcbcbc63bc, 0xbcbc68bcbcbcbcbcbcbcbcbc65bcbcbc,
    0xbcbcbcbc69bcbcbcbcbc68bc66bcbcbc, 0xbcbcbcbcbcbc6abc69bcbcbc67bcbcbc,
    0xbcbcbcbcbcbc6bbcbcbc69bcbcbcbcbc, 0xbcbcbcbcbcbcbcbc6bbc6abcbcbcbcbc,
    0x6cbcbcbcbcbcbcbcbcbcbcbcbcbc64bc, 0xbcbc6dbcbcbcbcbcbcbcbcbc6cbc65bc,
    0xbcbcbcbc6ebcbcbcbcbc6dbcbcbc66bc, 0xbcbcbcbcbcbc6fbc6ebcbcbcbcbc67bc,
    0xbcbcbcbc70bcbcbcbcbcbcbc6dbc68bc, 0xbcbcbcbcbcbc71bcbcbc70bc6ebc69bc,
    0xbcbcbcbcbcbcbcbc71bcbcbc6fbc6abc, 0xbcbcbcbcbcbcbcbc72bc71bcbcbc6bbc,
    0xbcbcbcbcbcbc73bcbcbcbcbc70bcbcbc, 0xbcbcbcbcbcbcbcbc74bc73bc71bcbcbc,
    0xbcbcbcbcbcbcbcbcbcbc74bc72bcbcbc, 0xbcbc75bcbcbcbcbcbcbcbcbcbcbc6cbc,
    0xbcbcbcbc76bcbcbcbcbcbcbc75bc6dbc, 0xbcbcbcbcbcbc77bcbcbc76bcbcbc6ebc,
    0xbcbcbcbcbcbcbcbc77bcbcbcbcbc6fbc, 0xbcbcbcbcbcbc78bcbcbcbcbc76bc70bc,
    0xbcbcbcbcbcbcbcbc79bc78bc77bc71bc, 0xbcbcbcbcbcbcbcbcbcbc79bcbcbc72bc,
    0xbcbcbcbcbcbcbcbc7abcbcbc78bc73bc, 0xbcbcbcbcbcbcbcbcbcbc7abc79bc74bc,
    0xbcbcbcbcbcbcbcbcbcbc7bbc7abcbcbc, 0xbcbcbcbc7cbcbcbcbcbcbcbcbcbc75bc,
    0xbcbcbcbcbcbc7dbcbcbcbcbc7cbc76bc, 0xbcbcbcbcbcbcbcbc7ebc7dbcbcbc77bc,
    0xbcbcbcbcbcbcbcbc7fbcbcbc7dbc78bc, 0xbcbcbcbcbcbcbcbcbcbc7fbc7ebc79bc,
    0xbcbcbcbcbcbcbcbcbcbc80bc7fbc7abc, 0xbcbcbcbcbcbcbcbcbcbcbcbc80bc7bbc,
    0xbcbcbcbcbcbc81bcbcbcbcbcbcbc7cbc, 0xbcbcbcbcbcbcbcbc82bcbcbc81bc7dbc,
    0xbcbcbcbcbcbcbcbcbcbc82bcbcbc7ebc, 0xbcbcbcbcbcbcbcbcbcbc83bc82bc7fbc,
    0xbcbcbcbcbcbcbcbcbcbcbcbc83bc80bc, 0xbcbcbcbcbcbcbcbc84bcbcbcbcbc81bc,
    0xbcbcbcbcbcbcbcbcbcbc85bc84bc82bc, 0xbcbcbcbcbcbcbcbcbcbcbcbc85bc83bc,
    0xbcbcbcbcbcbcbcbcbcbc86bcbcbc84bc, 0xbcbcbcbcbcbcbcbcbcbcbcbc86bc85bc,
    0xbcbcbcbcbcbcbcbcbcbcbcbc87bc86bc, 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbc87bc]

private def edges (i : V) : ℕ :=
  (edgesPack ⟨(i.val / 1) % 188, by omega⟩ >>> (128 * (i.val % 1))) % 2 ^ 128

private def wt (v : V) : ℕ :=
  ∑ j : Fin 8, rd (shape v) j

private def ht (v : V) : ℕ :=
  (univ.filter fun i : Fin 8 => rd (shape v) i ≠ 0).card

private def step (v : V) (d : Fin 16) : ℕ :=
  (edges v >>> (8 * d.val)) % 256

private def valid (v : V) (d : Fin 16) : Bool :=
  let i := d.val / 2
  let u := rd (shape v) i
  if d.val % 2 = 0 then decide (wt v < 11 ∧ (i = 0 ∨ u < rd (shape v) (i - 1)))
  else decide (u > 0 ∧ (i = 7 ∨ rd (shape v) (i + 1) < u))

private def move (v : V) (d : Fin 16) : ℕ :=
  let k := 16 ^ (d.val / 2)
  if d.val % 2 = 0 then shape v + k else shape v - k

private lemma graph :
    (shape 0 = 0) ∧
      (∀ v w : V, shape v = shape w → v = w) ∧
        (∀ v : V, wt v ≤ 11 ∧ ∀ i j : Fin 8, i ≤ j → rd (shape v) j ≤ rd (shape v) i) ∧
          ∀ v : V,
            ∀ d : Fin 16,
              (step v d < 188 ↔ valid v d = true) ∧
                (∀ h : step v d < 188, shape ⟨step v d, h⟩ = move v d) ∧
                  (∀ h : step v d < 188, wt ⟨step v d, h⟩ % 2 ≠ wt v % 2) :=
  by refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩; decide +kernel

private def limb : Fin 116 → ℕ :=
  ![0x1, 0x0, 0x400000, 0x40000000000000001, 0x1000000000000000000000000000800000,
    0xc0000000000000002, 0x10000000000000000000000, 0x40000100000000001,
    0x1000008000000000000000000000c00000, 0x180000500000000003, 0x100000c0000200000000000,
    0xa000040000000000000000000003800000, 0x10000100000500000000000,
    0x1000008000010000000000000000c00000, 0x180000600000000003, 0x100000c0000200000c00000,
    0xa000050000090000000000000003c00000, 0x10000100000500001800005, 0xb40002c0000000000f,
    0xf0000b40001e0000a000000, 0x9000028000050000400000000001400000, 0x400005,
    0x100000c0000200000c00001, 0xa0000500000a0000000000000003c00000,
    0x4000000000000000000000000000000000, 0xb40002d0000000000f, 0xf0000b40001e0000b40000e,
    0x9000028000050000400000a00001400009, 0x6900034800068000000000000001a400000,
    0x4e000000000000000000000000000000000, 0x15000150000690001f800069,
    0x38000000000000000000000000000, 0xf000038000230000500001500005400023, 0x10000180000e,
    0x4000004000000000000000000000000000, 0xf0000b40001e0000b40000f,
    0x5000000000000000000000000000000000, 0x6900034800069000000000000001a400000,
    0x54000050000000000000000000000000000, 0xf0000380000e0000000000000000000000,
    0x690001a400000000069, 0xd20009d8001a40009d8000d1,
    0x85000000000000000000000000000000000, 0xfc0004600008c00070000118000230000fc,
    0x700008c, 0x1c000000000000000000000000000000000,
    0x230000a800038000118000400000000000e, 0x1c00010000023000038000460000e00005a,
    0x40000700005000015, 0x5000004000000000000000000000000000,
    0x54000054000000000000000000000000000, 0xf0000380000e0000180000000000000000,
    0xd20009d8001a40009d8000d2, 0x8c00006c000000000000000000000000000,
    0x1c000050000000000000000000000000000, 0x230000a800038000118000400000540000e,
    0x4ec002760004ec00000000000000ec400000, 0x5e80005e4000000000000000000000000000,
    0x17a0017a00076200237000762, 0x21c0007e0001f80003400000000000000000,
    0x21c0007e0004ec000b40002f4000bd0004ec, 0x24000360001f8,
    0x30000000000000000000000000000000000, 0xa80001e000054000288000690000000002a,
    0x540002a0000d8000360000bd0000e00002a, 0x690000e00002a000288000780002f400046,
    0x10000200001b00007000030, 0xf0000380000e0000180000100000000000,
    0x8c000070000000000000000000000000000, 0x1c000050000070000000000000000000000,
    0x5e80005e8000000000000000000000000000, 0x21c0007e0001f80003600002300000000000,
    0x3000006c000000000000000000000000000, 0xa80001e000054000288000690000700002a,
    0x49d401275000000003b1, 0xc4e0093a80189c0093a800c4e,
    0xc4e0009d4000000000000000000000000000, 0x162600627000c4e009d800189c00313801626,
    0x9d800c4e, 0x4ec000e10001320000000000000000000000,
    0x627001d88009d800313800b40000ec400276, 0x4ec002d00006270009d800c4e00276000fd2,
    0xb40013b000e10003b1, 0x4b000000000000000000000000000000000,
    0xe10004800013b000280000000000a80005a, 0x12c0008dc0015e000150000d20003f0001c2,
    0x1c00001f8000fc0004b0000d2000c000020d, 0x15e0001f80002a000480001c20008dc0020d,
    0x2400012c000a00001500005a0004ec000e1, 0x100002400023,
    0x1c000050000070000040000000000000000, 0x21c0007e0001f80003600002400000000000,
    0x3000006c000080000000000000000000000, 0xc4e0009d8000000000000000000000000000,
    0x4ec000e100013b0000b00000000000000000, 0x4b00008c000000000000000000000000000,
    0xe10004800013b000280000240000a80005a, 0x43ad021d68043ad0000000000000a26c00000,
    0x6c48006c48000000000000000000000000000, 0x1b1201b1200875a0289b00875a,
    0x3a0200d89003624005cd0003dd00000000000, 0x3a0200d8900875a013560051360144d80875a,
    0x3de005cd003624, 0xa50001734001ae0000000000000000000000,
    0x24180067200120c008b380168f00181000906, 0x120c00906002e6800b9a00289b00302000906,
    0x168f00302000906008b38019c800a26c00f0a, 0x370006e0005cd00181000a50,
    0xe7000210000a50001b80000000000000000, 0x294000f78003de0006040014a000ad400226,
    0x90600113000483001340002520001e0001ce, 0x39c000348001ce0014a00033900129000528,
    0x3de00120c0029400241800604000ce400604, 0x2b5000f78004d00011300039c0003f00014a,
    0x78000294002260006040025200034800084, 0x40000a0000b00002d0001b8000e7]

private def code1 : Fin 5 → Fin 3 → ℕ :=
  ![![0x1001001001001001001001000, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001002, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001003, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001004, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001006005, 0x1001001001001001001001001,
      0x1001001001001001001001001]]

private def code2 : Fin 6 → Fin 3 → ℕ :=
  ![![0x1001001001001001001001000, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001002, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001007, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001008, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100100a009, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100c00100b, 0x1001001001001001001001001,
      0x1001001001001001001001001]]

private def code3 : Fin 7 → Fin 3 → ℕ :=
  ![![0x1001001001001001001001000, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001002, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001007, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100100100d, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100100f00e, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001011001010, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001015014001013012, 0x1001001001001001001001001,
      0x1001001001001001001001001]]

private def code4 : Fin 8 → Fin 3 → ℕ :=
  ![![0x1001001001001001001001000, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001002, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001007, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100100100d, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100101600e, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001011018017, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100101501b00101a019, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100102102001f00101e01d01c, 0x1001001001001001001001001,
      0x1001001001001001001001001]]

private def code5 : Fin 9 → Fin 3 → ℕ :=
  ![![0x1001001001001001001001000, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001002, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001007, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100100100d, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100101600e, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001011022017, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100101501b024023019, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100102102002700101e026025, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x2f02e02d00102c02b02a029028, 0x1001001001001001001001030,
      0x1001001001001001001001001]]

private def code6 : Fin 10 → Fin 3 → ℕ :=
  ![![0x1001001001001001001001000, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001002, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001007, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100100100d, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100101600e, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001011022017, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100101501b031023019, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100102102003300101e032025, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x2f03703600102c02b035034028, 0x1001001001001001001001030,
      0x1001001001001001001001001],
    ![0x100103d03c03b00103a039038, 0x100100100104204104003f03e,
      0x1001001001001001001001001]]

private def code7 : Fin 11 → Fin 3 → ℕ :=
  ![![0x1001001001001001001001000, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001002, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001007, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100100100d, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100101600e, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001011022017, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100101501b031023019, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100102102004300101e032025, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x2f03704500102c02b044034028, 0x1001001001001001001001030,
      0x1001001001001001001001001],
    ![0x100103d03c04700103a046038, 0x1001001001042041040049048,
      0x1001001001001001001001001],
    ![0x5105004f00104e04d04c04b04a, 0x57056055054053001001001052,
      0x1001001001001001001059058]]

private def code8 : Fin 12 → Fin 3 → ℕ :=
  ![![0x1001001001001001001001000, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001002, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001001001007, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100100100d, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100100100100101600e, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x1001001001001001011022017, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100100100101501b031023019, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x100102102004300101e032025, 0x1001001001001001001001001,
      0x1001001001001001001001001],
    ![0x2f03705a00102c02b044034028, 0x1001001001001001001001030,
      0x1001001001001001001001001],
    ![0x100103d03c05b00103a046038, 0x100100100104204104004905c,
      0x1001001001001001001001001],
    ![0x5105005e00104e04d05d04b04a, 0x5705605506005f001001001052,
      0x1001001001001001001059058],
    ![0x1001066065064001063062061, 0x100100100106b06a069068067,
      0x7307207107006f06e06d06c001]]

private def vals (g : Fin 8) (m : ℕ) (v : V) : ℕ :=
  let b := v.val / 7
  let k : Fin 3 := ⟨(b / 9) % 3, by omega⟩
  let sel : Fin 8 → ℕ :=
    ![code1 ⟨m % 5, by omega⟩ k, code2 ⟨m % 6, by omega⟩ k, code3 ⟨m % 7, by omega⟩ k,
      code4 ⟨m % 8, by omega⟩ k, code5 ⟨m % 9, by omega⟩ k, code6 ⟨m % 10, by omega⟩ k,
      code7 ⟨m % 11, by omega⟩ k, code8 ⟨m % 12, by omega⟩ k]
  let j : Fin 116 := ⟨((sel g >>> (12 * (b % 9))) % 4096) % 116, by omega⟩
  (limb j >>> (22 * (v.val % 7))) % 2 ^ 22

private def df (n : ℕ) : ℕ :=
  ∏ k ∈ range (n / 2), (2 * k + 1)

private def loss (g n : ℕ) : ℕ :=
  if n ≤ 2 * g then 0
  else
    if n = 2 * g + 2 then 1
    else
      if n = 2 * g + 4 then 1 + n.choose 2 - n
      else
        1 + n.choose 2 - n + n.choose 4 - n.choose 3 +
          n * (n - 1) * (n - 4) * (n - 5) / 12

private def boundary : Fin 8 → Fin 3 → ℕ :=
  ![![2, 5, 14], ![14, 84, 594], ![104, 909, 9449], ![944, 10340, 133055],
    ![10394, 135057, 2023020], ![135134, 2026920, 34452404],
    ![2027024, 34459289, 654717599], ![34459424, 654728904, 13749292809]]

private def transition (g : Fin 8) (n : ℕ) (v : V) : ℕ :=
  if ht v ≤ g.val + 1 then
    ∑ d : Fin 16, if h : step v d < 188 then vals g n ⟨step v d, h⟩ else 0
  else 0

private lemma start (g : Fin 8) : ∀ v : V, vals g 0 v = (if v = 0 then 1 else 0) := by
  fin_cases g <;> decide +kernel

private lemma rec1step0 : ∀ v : V, vals 0 (0 + 1) v = transition 0 0 v := by
  decide +kernel

private lemma rec1step1 : ∀ v : V, vals 0 (1 + 1) v = transition 0 1 v := by
  decide +kernel

private lemma rec1step2 : ∀ v : V, vals 0 (2 + 1) v = transition 0 2 v := by
  decide +kernel

private lemma rec1step3 : ∀ v : V, vals 0 (3 + 1) v = transition 0 3 v := by
  decide +kernel

private lemma rec1 (n : Fin 4) : ∀ v : V, vals 0 (n.val + 1) v = transition 0 n v := by
  fin_cases n
  · exact rec1step0
  · exact rec1step1
  · exact rec1step2
  · exact rec1step3

private lemma rec2step0 : ∀ v : V, vals 1 (0 + 1) v = transition 1 0 v := by
  decide +kernel

private lemma rec2step1 : ∀ v : V, vals 1 (1 + 1) v = transition 1 1 v := by
  decide +kernel

private lemma rec2step2 : ∀ v : V, vals 1 (2 + 1) v = transition 1 2 v := by
  decide +kernel

private lemma rec2step3 : ∀ v : V, vals 1 (3 + 1) v = transition 1 3 v := by
  decide +kernel

private lemma rec2step4 : ∀ v : V, vals 1 (4 + 1) v = transition 1 4 v := by
  decide +kernel

private lemma rec2 (n : Fin 5) : ∀ v : V, vals 1 (n.val + 1) v = transition 1 n v := by
  fin_cases n
  · exact rec2step0
  · exact rec2step1
  · exact rec2step2
  · exact rec2step3
  · exact rec2step4

private lemma rec3step0 : ∀ v : V, vals 2 (0 + 1) v = transition 2 0 v := by
  decide +kernel

private lemma rec3step1 : ∀ v : V, vals 2 (1 + 1) v = transition 2 1 v := by
  decide +kernel

private lemma rec3step2 : ∀ v : V, vals 2 (2 + 1) v = transition 2 2 v := by
  decide +kernel

private lemma rec3step3 : ∀ v : V, vals 2 (3 + 1) v = transition 2 3 v := by
  decide +kernel

private lemma rec3step4 : ∀ v : V, vals 2 (4 + 1) v = transition 2 4 v := by
  decide +kernel

private lemma rec3step5 : ∀ v : V, vals 2 (5 + 1) v = transition 2 5 v := by
  decide +kernel

private lemma rec3 (n : Fin 6) : ∀ v : V, vals 2 (n.val + 1) v = transition 2 n v := by
  fin_cases n
  · exact rec3step0
  · exact rec3step1
  · exact rec3step2
  · exact rec3step3
  · exact rec3step4
  · exact rec3step5

private lemma rec4step0 : ∀ v : V, vals 3 (0 + 1) v = transition 3 0 v := by
  decide +kernel

private lemma rec4step1 : ∀ v : V, vals 3 (1 + 1) v = transition 3 1 v := by
  decide +kernel

private lemma rec4step2 : ∀ v : V, vals 3 (2 + 1) v = transition 3 2 v := by
  decide +kernel

private lemma rec4step3 : ∀ v : V, vals 3 (3 + 1) v = transition 3 3 v := by
  decide +kernel

private lemma rec4step4 : ∀ v : V, vals 3 (4 + 1) v = transition 3 4 v := by
  decide +kernel

private lemma rec4step5 : ∀ v : V, vals 3 (5 + 1) v = transition 3 5 v := by
  decide +kernel

private lemma rec4step6 : ∀ v : V, vals 3 (6 + 1) v = transition 3 6 v := by
  decide +kernel

private lemma rec4 (n : Fin 7) : ∀ v : V, vals 3 (n.val + 1) v = transition 3 n v := by
  fin_cases n
  · exact rec4step0
  · exact rec4step1
  · exact rec4step2
  · exact rec4step3
  · exact rec4step4
  · exact rec4step5
  · exact rec4step6

private lemma rec5step0 : ∀ v : V, vals 4 (0 + 1) v = transition 4 0 v := by
  decide +kernel

private lemma rec5step1 : ∀ v : V, vals 4 (1 + 1) v = transition 4 1 v := by
  decide +kernel

private lemma rec5step2 : ∀ v : V, vals 4 (2 + 1) v = transition 4 2 v := by
  decide +kernel

private lemma rec5step3 : ∀ v : V, vals 4 (3 + 1) v = transition 4 3 v := by
  decide +kernel

private lemma rec5step4 : ∀ v : V, vals 4 (4 + 1) v = transition 4 4 v := by
  decide +kernel

private lemma rec5step5 : ∀ v : V, vals 4 (5 + 1) v = transition 4 5 v := by
  decide +kernel

private lemma rec5step6 : ∀ v : V, vals 4 (6 + 1) v = transition 4 6 v := by
  decide +kernel

private lemma rec5step7 : ∀ v : V, vals 4 (7 + 1) v = transition 4 7 v := by
  decide +kernel

private lemma rec5 (n : Fin 8) : ∀ v : V, vals 4 (n.val + 1) v = transition 4 n v := by
  fin_cases n
  · exact rec5step0
  · exact rec5step1
  · exact rec5step2
  · exact rec5step3
  · exact rec5step4
  · exact rec5step5
  · exact rec5step6
  · exact rec5step7

private lemma rec6step0 : ∀ v : V, vals 5 (0 + 1) v = transition 5 0 v := by
  decide +kernel

private lemma rec6step1 : ∀ v : V, vals 5 (1 + 1) v = transition 5 1 v := by
  decide +kernel

private lemma rec6step2 : ∀ v : V, vals 5 (2 + 1) v = transition 5 2 v := by
  decide +kernel

private lemma rec6step3 : ∀ v : V, vals 5 (3 + 1) v = transition 5 3 v := by
  decide +kernel

private lemma rec6step4 : ∀ v : V, vals 5 (4 + 1) v = transition 5 4 v := by
  decide +kernel

private lemma rec6step5 : ∀ v : V, vals 5 (5 + 1) v = transition 5 5 v := by
  decide +kernel

private lemma rec6step6 : ∀ v : V, vals 5 (6 + 1) v = transition 5 6 v := by
  decide +kernel

private lemma rec6step7 : ∀ v : V, vals 5 (7 + 1) v = transition 5 7 v := by
  decide +kernel

private lemma rec6step8 : ∀ v : V, vals 5 (8 + 1) v = transition 5 8 v := by
  decide +kernel

private lemma rec6 (n : Fin 9) : ∀ v : V, vals 5 (n.val + 1) v = transition 5 n v := by
  fin_cases n
  · exact rec6step0
  · exact rec6step1
  · exact rec6step2
  · exact rec6step3
  · exact rec6step4
  · exact rec6step5
  · exact rec6step6
  · exact rec6step7
  · exact rec6step8

private lemma rec7step0 : ∀ v : V, vals 6 (0 + 1) v = transition 6 0 v := by
  decide +kernel

private lemma rec7step1 : ∀ v : V, vals 6 (1 + 1) v = transition 6 1 v := by
  decide +kernel

private lemma rec7step2 : ∀ v : V, vals 6 (2 + 1) v = transition 6 2 v := by
  decide +kernel

private lemma rec7step3 : ∀ v : V, vals 6 (3 + 1) v = transition 6 3 v := by
  decide +kernel

private lemma rec7step4 : ∀ v : V, vals 6 (4 + 1) v = transition 6 4 v := by
  decide +kernel

private lemma rec7step5 : ∀ v : V, vals 6 (5 + 1) v = transition 6 5 v := by
  decide +kernel

private lemma rec7step6 : ∀ v : V, vals 6 (6 + 1) v = transition 6 6 v := by
  decide +kernel

private lemma rec7step7 : ∀ v : V, vals 6 (7 + 1) v = transition 6 7 v := by
  decide +kernel

private lemma rec7step8 : ∀ v : V, vals 6 (8 + 1) v = transition 6 8 v := by
  decide +kernel

private lemma rec7step9 : ∀ v : V, vals 6 (9 + 1) v = transition 6 9 v := by
  decide +kernel

private lemma rec7 (n : Fin 10) : ∀ v : V, vals 6 (n.val + 1) v = transition 6 n v := by
  fin_cases n
  · exact rec7step0
  · exact rec7step1
  · exact rec7step2
  · exact rec7step3
  · exact rec7step4
  · exact rec7step5
  · exact rec7step6
  · exact rec7step7
  · exact rec7step8
  · exact rec7step9

private lemma rec8step0 : ∀ v : V, vals 7 (0 + 1) v = transition 7 0 v := by
  decide +kernel

private lemma rec8step1 : ∀ v : V, vals 7 (1 + 1) v = transition 7 1 v := by
  decide +kernel

private lemma rec8step2 : ∀ v : V, vals 7 (2 + 1) v = transition 7 2 v := by
  decide +kernel

private lemma rec8step3 : ∀ v : V, vals 7 (3 + 1) v = transition 7 3 v := by
  decide +kernel

private lemma rec8step4 : ∀ v : V, vals 7 (4 + 1) v = transition 7 4 v := by
  decide +kernel

private lemma rec8step5 : ∀ v : V, vals 7 (5 + 1) v = transition 7 5 v := by
  decide +kernel

private lemma rec8step6 : ∀ v : V, vals 7 (6 + 1) v = transition 7 6 v := by
  decide +kernel

private lemma rec8step7 : ∀ v : V, vals 7 (7 + 1) v = transition 7 7 v := by
  decide +kernel

private lemma rec8step8 : ∀ v : V, vals 7 (8 + 1) v = transition 7 8 v := by
  decide +kernel

private lemma rec8step9 : ∀ v : V, vals 7 (9 + 1) v = transition 7 9 v := by
  decide +kernel

private lemma rec8step10 : ∀ v : V, vals 7 (10 + 1) v = transition 7 10 v := by
  decide +kernel

private lemma rec8 (n : Fin 11) : ∀ v : V, vals 7 (n.val + 1) v = transition 7 n v := by
  fin_cases n
  · exact rec8step0
  · exact rec8step1
  · exact rec8step2
  · exact rec8step3
  · exact rec8step4
  · exact rec8step5
  · exact rec8step6
  · exact rec8step7
  · exact rec8step8
  · exact rec8step9
  · exact rec8step10

private lemma rec (g : Fin 8) (n : ℕ) (h : n < g.val + 4) :
    ∀ v : V, vals g (n + 1) v = transition g n v := by
  fin_cases g
  · exact rec1 ⟨n, h⟩
  · exact rec2 ⟨n, h⟩
  · exact rec3 ⟨n, h⟩
  · exact rec4 ⟨n, h⟩
  · exact rec5 ⟨n, h⟩
  · exact rec6 ⟨n, h⟩
  · exact rec7 ⟨n, h⟩
  · exact rec8 ⟨n, h⟩

private def mid (g : Fin 8) (m : ℕ) : ℕ :=
  ∑ v : V, (vals g m v) ^ 2

private lemma exactMom (g : Fin 8) :
    ∀ m : Fin 12,
      m.val ≤ g.val + 4 → mid g m.val = df (2 * m.val) - loss (g.val + 1) (2 * m.val) :=
  by fin_cases g <;> decide +kernel

private lemma bounds :
    ∀ g : Fin 8,
      ∀ k : Fin 3,
        boundary g k =
          df (2 * (g.val + k.val + 2)) - loss (g.val + 1) (2 * (g.val + k.val + 2)) :=
  by decide +kernel

private lemma parity (w : ℕ → V) (n : ℕ) (zero : w 0 = 0) (last : w n = 0)
    (valid : ∀ k < n, ∃ d : Fin 16, step (w k) d = (w (k + 1)).val) : n % 2 = 0 := by
  have h (k : ℕ) (hk : k ≤ n) : wt (w k) % 2 = k % 2 := by
    induction k with
    | zero => rw [zero]; decide +kernel
    | succ k ih =>
      obtain ⟨d, hd⟩ := valid k (by omega)
      have bd : step (w k) d < 188 := hd ▸ (w (k + 1)).isLt
      have z := (graph.2.2.2 (w k) d).2.2 bd
      have e : (⟨step (w k) d, bd⟩ : V) = w (k + 1) := Fin.ext hd
      rw [e, ih (by omega)] at z; omega
  have eq := h n le_rfl; rw [last] at eq; exact eq.symm.trans (by decide +kernel)

set_option maxRecDepth 8000 in
/-- **Exact symplectic trace moments in ranks one through eight.**
For $1\le g\le8$ let $M_g(n)$ be the $n$th trace moment of $\mathrm{USp}(2g)$.
Use the finite chamber-walk interpretation: a returning walk starts and ends at
zero, changes one coordinate by one at each step, and stays in
$x_1\ge\cdots\ge x_g\ge0$. For $0\le n\le2g+6$ the odd moments are zero. For even
$n\le2g$ the exact value is $(n-1)!!$, including $M_g(0)=1$.

At degrees $2g+2,2g+4,2g+6$ the exact moments are:

* $g=1$: $2,5,14$; $g=2$: $14,84,594$.
* $g=3$: $104,909,9449$; $g=4$: $944,10340,133055$.
* $g=5$: $10394,135057,2023020$; $g=6$: $135134,2026920,34452404$.
* $g=7$: $2027024,34459289,654717599$; $g=8$: $34459424,654728904,13749292809$.

Subtract the moment from $(n-1)!!$. At the three boundary degrees the differences
are $1$, $1+\binom n2-n$, and
$1+\binom n2-n+\binom n4-\binom n3+n(n-1)(n-4)(n-5)/12$, respectively.
For $n=2m$, join two length-$m$ walks at their common end, reversing the second.
Thus the moment is the sum of the squares of the endpoint counts. Propagation
needs at most eleven steps. Every allowed step changes the parity of the sum of
the coordinates, excluding odd closed walks.

Source: posed as an exercise in A. V. Sutherland, [Sato-Tate distributions](https://swc-math.github.io/aws/2016/2016SutherlandNotes.pdf#page=41),
§4.4 and Exercise 4.2, pp. 40–41. The chamber-walk interpretation and first
differing degree are from the lectures. The bounded formulas and exact values
are derived here. -/
public theorem three_boundary_deficits_of_symplectic_trace_moments_through_rank_eight :
    ∃ shape : Fin 188 → ℕ,
      ∃ step : Fin 188 → Fin 16 → ℕ,
        let x (v : Fin 188) (j : ℕ) := (shape v >>> (4 * j)) % 16
        let w (v : Fin 188) := ∑ j : Fin 8, x v j.val
        let h (v : Fin 188) :=
          ((univ : Finset (Fin 8)).filter fun j => x v j.val ≠ 0).card
        shape 0 = 0 ∧
          Function.Injective shape ∧
            (∀ v, w v ≤ 11 ∧ ∀ i j : Fin 8, i ≤ j → x v j.val ≤ x v i.val) ∧
              (∀ v d,
                  let i := d.val / 2
                  (step v d < 188 ↔
                      (if d.val % 2 = 0 then (w v < 11 ∧ (i = 0 ∨ x v i < x v (i - 1)))
                      else x v i > 0 ∧ (i = 7 ∨ x v (i + 1) < x v i))) ∧
                    (∀ hd : step v d < 188,
                      shape ⟨step v d, hd⟩ =
                        if d.val % 2 = 0 then shape v + 16 ^ i else shape v - 16 ^ i)) ∧
                (∀ p : ℕ → Fin 188,
                    ∀ n,
                      p 0 = 0 →
                        p n = 0 →
                          (∀ k < n, ∃ d : Fin 16, step (p k) d = (p (k + 1)).val) →
                            n % 2 = 0) ∧
                  ∃ W : Fin 8 → ℕ → Fin 188 → ℕ,
                    (∀ g v, W g 0 v = if v = 0 then 1 else 0) ∧
                      (∀ g : Fin 8,
                          ∀ m : ℕ,
                            m < g.val + 4 →
                              ∀ v,
                                W g (m + 1) v =
                                  if h v ≤ g.val + 1 then
                                    ∑ d : Fin 16,
                                      if hh : step v d < 188 then W g m ⟨step v d, hh⟩
                                      else 0
                                  else 0) ∧
                        let M (g : Fin 8) (m : ℕ) := ∑ v : Fin 188, (W g m v) ^ 2
                        let df (n : ℕ) := ∏ i ∈ range (n / 2), (2 * i + 1)
                        (∀ t : Fin 8,
                            ∀ u : Fin 12,
                              u.val ≤ t.val + 4 →
                                let g := t.val + 1
                                let n := 2 * u.val
                                M t u.val =
                                  df n -
                                    (if n ≤ 2 * g then 0
                                    else
                                      if n = 2 * g + 2 then 1
                                      else
                                        if n = 2 * g + 4 then 1 + n.choose 2 - n
                                        else
                                          1 + n.choose 2 - n + n.choose 4 - n.choose 3 +
                                            n * (n - 1) * (n - 4) * (n - 5) / 12)) ∧
                          ∀ t : Fin 8,
                            ∀ j : Fin 3,
                              M t (t.val + j.val + 2) =
                                (![![2, 5, 14], ![14, 84, 594], ![104, 909, 9449],
                                      ![944, 10340, 133055], ![10394, 135057, 2023020],
                                      ![135134, 2026920, 34452404],
                                      ![2027024, 34459289, 654717599],
                                      ![34459424, 654728904, 13749292809]]
                                    t j :
                                  ℕ) := by
  refine ⟨shape, step, ?_⟩; intro x w h
  refine
    ⟨graph.1, fun u v e => graph.2.1 u v e, graph.2.2.1, ?_, parity, vals, start, rec, ?_⟩
  · intro v d i; have q := graph.2.2.2 v d
    refine ⟨?_, q.2.1⟩
    by_cases e : d.val % 2 = 0
    · simp only [e, ↓reduceIte]; have h := q.1; simp only [valid, e, ↓reduceIte] at h
      exact h.trans ⟨of_decide_eq_true, decide_eq_true⟩
    · simp only [e, ↓reduceIte]; have h := q.1; simp only [valid, e, ↓reduceIte] at h
      exact h.trans ⟨of_decide_eq_true, decide_eq_true⟩
  · intro M df; refine ⟨exactMom, ?_⟩; intro t j
    let u : Fin 12 := ⟨t.val + j.val + 2, by have := t.isLt; have := j.isLt; omega⟩
    exact (exactMom t u (by dsimp [u]; have := j.isLt; omega)).trans (bounds t j).symm


end SymplecticBoundaryMoments
