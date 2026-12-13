/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Integral weight differences in finite Atkin operators
-/
namespace AtkinWeightDefects
open Finset Matrix Polynomial
private abbrev Series :=
  ℕ → ℤ

private def conv (a b : Series) (n : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), a j * b (n - j)

private def unit (n : ℕ) : ℤ :=
  if n = 0 then 1 else 0

private def eisen (n : ℕ) : ℤ :=
  if n = 0 then 1 else 24 * ∑ j ∈ range (n + 1), if j % 2 = 1 ∧ j ∣ n then (j : ℤ) else 0

private def doubled (n : ℕ) : ℤ :=
  if n % 2 = 0 then eisen (n / 2) else 0

private def readAt (a : Array ℤ) (n : ℕ) : ℤ :=
  a.getD n 0

private def dd : Series :=
  readAt
    #[0, 1, 0, (-20), 0, 462, 0, (-10696), 0, 247525, 0, (-5727900), 0, 132547526, 0,
      (-3067241496), 0]

private def ee : Series :=
  readAt #[1, 24, 24, 96, 24, 144, 96, 192, 24, 312, 144, 288, 96, 336, 192, 576, 24]

private def ee2 : Series :=
  readAt #[1, 0, 24, 0, 24, 0, 96, 0, 24, 0, 144, 0, 96, 0, 192, 0, 24]

private abbrev Bound :=
  Fin 17

private lemma inputs : ∀ j : Bound, eisen j.val = ee j.val ∧ doubled j.val = ee2 j.val :=
  by decide +kernel

private lemma coord :
    ∀ j : Bound, conv ee2 (fun n => unit n + 24 * dd n) j.val = ee j.val := by
  decide +kernel

private lemma coordEq (r : ℕ) (hr : r < 17) :
    conv doubled (fun n => unit n + 24 * dd n) r = eisen r := by
  rw [(inputs ⟨r, hr⟩).1, ← coord ⟨r, hr⟩]; unfold conv; apply sum_congr rfl; intro i hi
  rw [(inputs ⟨i, by have l := mem_range.mp hi; omega⟩).2]

private def ep0 : Array ℤ :=
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def ep1 : Array ℤ :=
  #[1, 24, 24, 96, 24, 144, 96, 192, 24, 312, 144, 288, 96, 336, 192, 576, 24]

private def ep2 : Array ℤ :=
  #[1, 48, 624, 1344, 5232, 6048, 17472, 16512, 42096, 36336, 78624, 63936, 146496,
    105504, 214656, 169344, 337008]

private def ep3 : Array ℤ :=
  #[1, 72, 1800, 17568, 57096, 225072, 439200, 1210176, 1826568, 4269096, 5626800,
    11595744, 13931424, 26733168, 30254400, 54917568, 58449672]

private def ep4 : Array ℤ :=
  #[1, 96, 3552, 62592, 528864, 2191680, 8951424, 23321856, 67105248, 134971872,
    319970880, 550300032, 1147717248, 1771816512, 3371135232, 4826361600, 8594190816]

private def ep5 : Array ℤ :=
  #[1, 120, 5880, 150240, 2125560, 16730064, 80352480, 343550400, 1074130680, 3300009240,
    8002059984, 20074327200, 41273292000, 90329139600, 165297094080, 327390278976,
    549728415480]

private def ep6 : Array ℤ :=
  #[1, 144, 8784, 294336, 5883984, 71916768, 547468992, 2882049408, 12927121488,
    45761350608, 150532923744, 416276152128, 1118182645440, 2614241349216, 6094718050176,
    12618123283584, 26478496036944]

private def ep7 : Array ℤ :=
  #[1, 168, 12264, 508704, 13172712, 221043312, 2443174944, 18320513088, 102324043752,
    480341718024, 1859849898480, 6524390680416, 19906555552800, 57237588602544,
    147668696574528, 367773209834688, 837881010388968]

private def ep8 : Array ℤ :=
  #[1, 192, 16320, 807168, 25692096, 550578816, 8113513728, 83540322816, 622263322560,
    3617608981440, 17694426471552, 73327372561152, 272612527097088, 898626102559872,
    2752745559618048, 7687953810058752, 20399924754171840]

private def ep9 : Array ℤ :=
  #[1, 216, 20952, 1203552, 45474264, 1188132624, 22021923168, 293966725824,
    2875545412056, 21352787968248, 127747862306064, 647784629063712, 2832275771629920,
    11085876186032592, 38923649825524416, 126270918826883136, 376782232191033816]

private def ep10 : Array ℤ :=
  #[1, 240, 26160, 1711680, 74883120, 2310416928, 51744563520, 855405517440,
    10574600466480, 99570366947760, 738152883548064, 4512601780804800, 23608611203922240,
    107830157932083360, 441620771453765760, 0x16b08862eafd9380, 0x4d7c80e956d47030]

private def ep11 : Array ℤ :=
  #[1, 264, 31944, 2345376, 116614344, 4151209392, 109156748448, 2159958698304,
    32570048668872, 378924391185384, 3465333118851120, 25661338613913312,
    159567860594306208, 857606510613514992, 0x38613db2d9407f40, 0xf04934af14367fc0,
    0x3a2ebe6542bce64c8]

private def ep12 : Array ℤ :=
  #[1, 288, 38304, 3118464, 173695392, 7009315776, 211810478976, 4890605577984,
    87430475088288, 1223040268635552, 13551784892644032, 121118222079886464,
    896088718570290048, 0x4e6817e273b63ac0, 0x1af50bc4d7d2d8300, 0x83bb1d35dbd8c7d00,
    0x2457899c1a330c01a0]

private def ep13 : Array ℤ :=
  #[1, 312, 45240, 4044768, 249485496, 11256532560, 384503080416, 10159035796416,
    210565976250552, 3459273553056984, 45478690944981840, 484255933132581792,
    0x3af55dda27e105e0, 0x1b3d92d47c371a210, 0xadbfb1bea1d1b67c0, 0x3cf423bfe9d3b8cb40,
    0x131f8ad59dad59f58b8]

private def ep14 : Array ℤ :=
  #[1, 336, 52752, 5138112, 347675664, 17345609568, 661036942272, 19681320734592,
    464698110921744, 8793892617588624, 134540980827823584, 0x174e01d5c7d19240,
    0xf0185e73a8fc8bc0, 0x81a518348bc595ae0, 0x3bdadeffdadbd38180, 0x1818d672e378116aa80,
    0x89a81aca7f6ae6bcc10]

private def ep15 : Array ℤ :=
  #[1, 360, 60840, 6412320, 472288680, 25818212592, 1086170361120, 35996009785920,
    954588962917800, 20482925387119560, 358654962121737840, 0x47abfc76670c3e60,
    0x358215f87406ced20, 0x21830bde5e6c607f30, 0x11dd11b5e9e9217a440,
    0x83ddc3ba3e3bb925ac0, 0x358a8fe700d6ed0a8da8]

private def ep16 : Array ℤ :=
  #[1, 384, 69504, 7881216, 627679104, 37312886016, 1717759486464, 62729237959680,
    1847052099067776, 44361925360621440, 876640755945814272, 0xc73c6ef3e7d53600,
    0xaa363ea9976f26a00, 0x7a64e765953a41e900, 0x4addf99bb0515862400,
    0x27786f22c43e77801c00, 0x1232e9d4258eb5c031f80]

private def ep (r n : ℕ) : ℤ :=
  readAt
    (#[ep0, ep1, ep2, ep3, ep4, ep5, ep6, ep7, ep8, ep9, ep10, ep11, ep12, ep13, ep14,
          ep15, ep16].getD
      r #[])
    n

private lemma wt0 : ∀ j : Bound, ep 0 j.val = unit j.val := by decide +kernel

private lemma wtNext :
    ∀ v : Fin 16, ∀ j : Bound, ep (v.val + 1) j.val = conv ee (ep v.val) j.val := by
  decide +kernel

private lemma wtEq (v r : ℕ) (hv : v < 16) (hr : r < 17) :
    ep (v + 1) r = conv eisen (ep v) r := by
  rw [wtNext ⟨v, hv⟩ ⟨r, hr⟩]; unfold conv
  apply sum_congr rfl; intro i hi
  rw [(inputs ⟨i, by have h := mem_range.mp hi; omega⟩).1]

private def basis00 : Array ℤ :=
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def basis01 : Array ℤ :=
  #[0, 1, 0, (-20), 0, 462, 0, (-10696), 0, 247525, 0, (-5727900), 0, 132547526, 0,
    (-3067241496), 0]

private def basis02 : Array ℤ :=
  #[0, 0, 1, 0, (-40), 0, 1324, 0, (-39872), 0, 1136334, 0, (-31239904), 0, 837328568, 0,
    (-22024018432)]

private def basis03 : Array ℤ :=
  #[0, 0, 0, 1, 0, (-60), 0, 2586, 0, (-95528), 0, 3220827, 0, (-102177852), 0,
    3102970494, 0]

private def basis04 : Array ℤ :=
  #[0, 0, 0, 0, 1, 0, (-80), 0, 4248, 0, (-185664), 0, 7215404, 0, (-258967584), 0,
    8772638272]

private def basis05 : Array ℤ :=
  #[0, 0, 0, 0, 0, 1, 0, (-100), 0, 6310, 0, (-318280), 0, 13994465, 0, (-560018940), 0]

private def basis06 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 1, 0, (-120), 0, 8772, 0, (-501376), 0, 24592410, 0, (-1084925760)]

private def basis07 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, (-140), 0, 11634, 0, (-742952), 0, 40203639, 0]

private def basis08 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-160), 0, 14896, 0, (-1051008), 0, 62182552]

private def basis0 (r n : ℕ) : ℤ :=
  readAt
    (#[basis00, basis01, basis02, basis03, basis04, basis05, basis06, basis07,
          basis08].getD
      r #[])
    n

private def proj00 : Array ℤ :=
  #[0, 1, 0, 0, 0, 0, 0, 0]

private def proj01 : Array ℤ :=
  #[0, (-40), 0, 1, 0, 0, 0, 0]

private def proj02 : Array ℤ :=
  #[0, 1344, 0, (-80), 0, 1, 0, 0]

private def proj03 : Array ℤ :=
  #[0, (-41472), 0, 4288, 0, (-120), 0, 1]

private def proj04 : Array ℤ :=
  #[0, 1216512, 0, (-190464), 0, 8832, 0, (-160)]

private def proj05 : Array ℤ :=
  #[0, (-34504704), 0, 7557120, 0, (-510976), 0, 14976]

private def proj06 : Array ℤ :=
  #[0, 955514880, 0, (-277807104), 0, 25473024, 0, (-1067008)]

private def proj07 : Array ℤ :=
  #[0, (-25990004736), 0, 9661317120, 0, (-1145733120), 0, 63975424]

private def proj0 (r n : ℕ) : ℤ :=
  readAt (#[proj00, proj01, proj02, proj03, proj04, proj05, proj06, proj07].getD r #[]) n

private def basis10 : Array ℤ :=
  #[1, 48, 624, 1344, 5232, 6048, 17472, 16512, 42096, 36336, 78624, 63936, 146496,
    105504, 214656, 169344, 337008]

private def basis11 : Array ℤ :=
  #[0, 1, 48, 604, 384, (-6786), 1344, 190424, 3072, (-4316939), 6048, 100074996, 10752,
    (-2315469418), 16512, 53582148936, 24576]

private def basis12 : Array ℤ :=
  #[0, 0, 1, 48, 584, (-576), (-18404), 15840, 594496, (-359808), (-17473410), 8339472,
    490749920, (-192955968), (-13354978984), 4465178784, 355295859200]

private def basis13 : Array ℤ :=
  #[0, 0, 0, 1, 48, 564, (-1536), (-29622), 49536, 1221688, (-1456128), (-43864917),
    40895808, 1450551156, (-1112914944), (-45369418194), 29607988224]

private def basis14 : Array ℤ :=
  #[0, 0, 0, 0, 1, 48, 544, (-2496), (-40440), 102432, 2064000, (-3669888), (-87769060),
    121214256, 3342982464, (-3788536896), (-118143381440)]

private def basis15 : Array ℤ :=
  #[0, 0, 0, 0, 0, 1, 48, 524, (-3456), (-50858), 174528, 3113432, (-7385088),
    (-153303439), 280514016, 6613403604, (-9896684544)]

private def basis16 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 1, 48, 504, (-4416), (-60876), 265824, 4361984, (-12985728),
    (-244425654), 557694288, 11785830336]

private def basis17 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 1, 48, 484, (-5376), (-70494), 376320, 5801656, (-20855808),
    (-364933305), 999334272]

private def basis18 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 48, 464, (-6336), (-79712), 506016, 7424448, (-31379328),
    (-518463992)]

private def basis1 (r n : ℕ) : ℤ :=
  readAt
    (#[basis10, basis11, basis12, basis13, basis14, basis15, basis16, basis17,
          basis18].getD
      r #[])
    n

private def proj10 : Array ℤ :=
  #[48, 1, 0, 0, 0, 0, 0, 0]

private def proj11 : Array ℤ :=
  #[(-1920), 536, 48, 1, 0, 0, 0, 0]

private def proj12 : Array ℤ :=
  #[64512, (-44736), (-3840), 496, 48, 1, 0, 0]

private def proj13 : Array ℤ :=
  #[(-1990656), 2428416, 205824, (-64832), (-5760), 456, 48, 1]

private def proj14 : Array ℤ :=
  #[58392576, (-108490752), (-9142272), 4896768, 423936, (-83328), (-7680), 416]

private def proj15 : Array ℤ :=
  #[(-1656225792), 4318396416, 362741760, (-286765056), (-24526848), 8115200, 718848,
    (-100224)]

private def proj16 : Array ℤ :=
  #[45864714240, (-159061377024), (-13334740992), 14394654720, 1222705152, (-589123584),
    (-51216384), 12019712]

private def proj17 : Array ℤ :=
  #[(-1247520227328), 5538928656384, 463743221760, (-650280960000), (-54995189760),
    35704111104, 3070820352, (-1043419136)]

private def proj1 (r n : ℕ) : ℤ :=
  readAt (#[proj10, proj11, proj12, proj13, proj14, proj15, proj16, proj17].getD r #[]) n

private def basis20 : Array ℤ :=
  #[1, 96, 3552, 62592, 528864, 2191680, 8951424, 23321856, 67105248, 134971872,
    319970880, 550300032, 1147717248, 1771816512, 3371135232, 4826361600, 8594190816]

private def basis21 : Array ℤ :=
  #[0, 1, 96, 3532, 60672, 458286, 984192, 4472, 7378944, 94667269, 35369280,
    (-1669824636), 126557184, 40700601446, 371686656, (-935351704920), 947601408]

private def basis22 : Array ℤ :=
  #[0, 0, 1, 96, 3512, 58752, 388108, (-184896), (-7540160), 14698752, 268775214,
    (-282698208), (-7594400608), 6769284480, 211124386808, (-155930496192),
    (-5692202652160)]

private def basis23 : Array ℤ :=
  #[0, 0, 0, 1, 96, 3492, 56832, 318330, (-1315584), (-13690472), 44513280, 561567483,
    (-1266744192), (-19741082076), 35184430080, 643918694622, (-948708009984)]

private def basis24 : Array ℤ :=
  #[0, 0, 0, 0, 1, 96, 3472, 54912, 248952, (-2407872), (-18454464), 96054528, 945342476,
    (-3348922272), (-39843658080), 108673398144, 1503543155776]

private def basis25 : Array ℤ :=
  #[0, 0, 0, 0, 0, 1, 96, 3452, 52992, 179974, (-3461760), (-21840136), 168554496,
    1392558593, (-6946026048), (-69085581660), 258825848832]

private def basis26 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 1, 96, 3432, 51072, 111396, (-4477248), (-23855488), 261245184,
    1875834234, (-12459489120), (-108103169856)]

private def basis27 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 1, 96, 3412, 49152, 43218, (-5454336), (-24508520), 373358592,
    2367947799, (-20275385088)]

private def basis28 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 96, 3392, 47232, (-24560), (-6393024), (-23807232),
    504126720, 2841837688]

private def basis2 (r n : ℕ) : ℤ :=
  readAt
    (#[basis20, basis21, basis22, basis23, basis24, basis25, basis26, basis27,
          basis28].getD
      r #[])
    n

private def proj20 : Array ℤ :=
  #[96, 1, 0, 0, 0, 0, 0, 0]

private def proj21 : Array ℤ :=
  #[51456, 3416, 96, 1, 0, 0, 0, 0]

private def proj22 : Array ℤ :=
  #[(-4294656), 56640, 47616, 3376, 96, 1, 0, 0]

private def proj23 : Array ℤ :=
  #[233127936, (-25035264), (-6223872), (-78656), 43776, 3336, 96, 1]

private def proj24 : Array ℤ :=
  #[(-10415112192), 2273218560, 470089728, (-22751232), (-7999488), (-212352), 39936,
    3296]

private def proj25 : Array ℤ :=
  #[414566055936, (-143446671360), (-27529445376), 3210301440, 779059200, (-15109120),
    (-9621504), (-344448)]

private def proj26 : Array ℤ :=
  #[(-15269892194304), 7492192174080, 1381886853120, (-266250682368), (-56555864064),
    3875844096, 1153892352, (-2172928)]

private def proj27 : Array ℤ :=
  #[531737151012864, (-346763229659136), (-62426972160000), 17275517927424, 3427594665984,
    (-417905934336), (-100168237056), 4057673728]

private def proj2 (r n : ℕ) : ℤ :=
  readAt (#[proj20, proj21, proj22, proj23, proj24, proj25, proj26, proj27].getD r #[]) n

private def basis30 : Array ℤ :=
  #[1, 192, 16320, 807168, 25692096, 550578816, 8113513728, 83540322816, 622263322560,
    3617608981440, 17694426471552, 73327372561152, 272612527097088, 898626102559872,
    2752745559618048, 7687953810058752, 20399924754171840]

private def basis31 : Array ℤ :=
  #[0, 1, 192, 16300, 803328, 25366158, 534524160, 7607200952, 72899604480, 471688485157,
    2192583993984, 8726834583972, 33880525559808, 125693599136006, 341550800890368,
    682887386659176, 2529789432594432]

private def basis32 : Array ℤ :=
  #[0, 0, 1, 192, 16280, 799488, 25040620, 518546304, 7107397696, 62578205184,
    331089533838, 972997194816, 2540304224288, 18188936540928, 93895892252984,
    24912084774528, (-1104531998837248)]

private def basis33 : Array ℤ :=
  #[0, 0, 0, 1, 192, 16260, 795648, 24715482, 502645248, 6614095960, 52574588928,
    200336463003, (-47502315264), (-1061679209340), 22290545682432, 126137508444990,
    (-434879188979712)]

private def basis34 : Array ℤ :=
  #[0, 0, 0, 0, 1, 192, 16240, 791808, 24390744, 486820992, 6127287744, 42887219712,
    79299427052, (-875234715456), (-2273033902752), 42349601514240, 175206864726592]

private def basis35 : Array ℤ :=
  #[0, 0, 0, 0, 0, 1, 192, 16220, 787968, 24066406, 471073536, 5646965048, 33514561536,
    (-32151259615), (-1516489464960), (-1285084825788), 74656046518272]

private def basis36 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 1, 192, 16200, 784128, 23742468, 455402880, 5173119872, 24455078400,
    (-134145122598), (-1977525302976), 1713433067712]

private def basis37 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 1, 192, 16180, 780288, 23418930, 439809024, 4705744216,
    15707234304, (-226811527497), (-2264570248704)]

private def basis38 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 192, 16160, 776448, 23095792, 424291968, 4244830080,
    7269493248, (-310279679912)]

private def basis3 (r n : ℕ) : ℤ :=
  readAt
    (#[basis30, basis31, basis32, basis33, basis34, basis35, basis36, basis37,
          basis38].getD
      r #[])
    n

private def proj30 : Array ℤ :=
  #[192, 1, 0, 0, 0, 0, 0, 0]

private def proj31 : Array ℤ :=
  #[766464, 16088, 192, 1, 0, 0, 0, 0]

private def proj32 : Array ℤ :=
  #[384233472, 21935424, 758784, 16048, 192, 1, 0, 0]

private def proj33 : Array ℤ :=
  #[(-13505495040), 2633080320, 353832960, 21293248, 751104, 16008, 192, 1]

private def proj34 : Array ℤ :=
  #[(-2079646285824), (-544019410944), (-27852668928), 1777244160, 323739648, 20652672,
    743424, 15968]

private def proj35 : Array ℤ :=
  #[327491895951360, 46374542475264, (-1054569922560), (-620527398912), (-40994144256),
    947041280, 293953536, 20013696]

private def proj36 : Array ℤ :=
  #[(-28006694567018496), (-2621410036678656), 377517219250176, 70784009699328,
    503853613056, (-663663366144), (-52942209024), 142407680]

private def proj37 : Array ℤ :=
  #[0x19970bcae8000000, 104245552780148736, (-42900153648021504), (-5290622380670976),
    368508313534464, 97130136305664, 2547809255424, (-674450493440)]

private def proj3 (r n : ℕ) : ℤ :=
  readAt (#[proj30, proj31, proj32, proj33, proj34, proj35, proj36, proj37].getD r #[]) n

private def basis40 : Array ℤ :=
  #[1, 384, 69504, 7881216, 627679104, 37312886016, 1717759486464, 62729237959680,
    1847052099067776, 44361925360621440, 876640755945814272, 0xc73c6ef3e7d53600,
    0xaa363ea9976f26a00, 0x7a64e765953a41e900, 0x4addf99bb0515862400,
    0x27786f22c43e77801c00, 0x1232e9d4258eb5c031f80]

private def basis41 : Array ℤ :=
  #[0, 1, 384, 69484, 7873536, 626289486, 37155439104, 1705238004536, 61986617253888,
    1812986153917285, 43124494952330496, 840486622389758436, 0xbb51e101f2c83000,
    0x9bba9c9400e28be46, 0x6be76d4abc6a699400, 0x3ee041724975e5696e8,
    0x1f3737b53a2508310000]

private def basis42 : Array ℤ :=
  #[0, 0, 1, 384, 69464, 7865856, 624900268, 36998145792, 1692744305728, 61247141938176,
    1779169996615758, 41901844299827328, 805008037670465312, 0xafbe0947f8ed0600,
    0x8ddc11f33f38c53b8, 0x5e50734bf388da7d00, 0x33f6054f4c7c882c600]

private def basis43 : Array ℤ :=
  #[0, 0, 0, 1, 384, 69444, 7858176, 623511450, 36841006080, 1680278382040,
    60510808940544, 1745603071685595, 40693910566273536, 770200018862478660,
    0xa47fdc4056299000, 0x8097a54fbb1edd3fe, 0x51994b508bda856000]

private def basis44 : Array ℤ :=
  #[0, 0, 0, 0, 1, 384, 69424, 7850496, 622123032, 36684019968, 1667840225472,
    59777615188992, 1712284823809196, 39500630976270720, 736057594146198240,
    0x99964f89ad24a600, 0x73ea62d85a6df9e40]

private def basis45 : Array ℤ :=
  #[0, 0, 0, 0, 0, 1, 384, 69404, 7842816, 620735014, 36527187456, 1655429828024,
    59047557611520, 1679214697828961, 38321942815860480, 702575802804679812,
    0x8f0059e69e082000]

private def basis46 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 1, 384, 69384, 7835136, 619347396, 36370508544, 1643047181696,
    58320633136128, 1646392138747290, 37157783432524416, 669749695220435136]

private def basis47 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 1, 384, 69364, 7827456, 617960178, 36213983232, 1630692278488,
    57596838690816, 1613816591726583, 36008090235184128]

private def basis48 : Array ℤ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 384, 69344, 7819776, 616573360, 36057611520, 1618365110400,
    56876171203584, 1581487502089240]

private def basis4 (r n : ℕ) : ℤ :=
  readAt
    (#[basis40, basis41, basis42, basis43, basis44, basis45, basis46, basis47,
          basis48].getD
      r #[])
    n

private def proj40 : Array ℤ :=
  #[384, 1, 0, 0, 0, 0, 0, 0]

private def proj41 : Array ℤ :=
  #[7726080, 69080, 384, 1, 0, 0, 0, 0]

private def proj42 : Array ℤ :=
  #[34161942528, 598304064, 7710720, 69040, 384, 1, 0, 0]

private def proj43 : Array ℤ :=
  #[48328723464192, 1458189098496, 33853415424, 595542208, 7695360, 69000, 384, 1]

private def proj44 : Array ℤ :=
  #[22132910477279232, 1177132755750912, 46972613689344, 1434349737984, 33545502720,
    592781952, 7680000, 68960]

private def proj45 : Array ℤ :=
  #[0x1304549414400000, 247010955585748992, 20245355240620032, 1119606448803840,
    45628824354816, 1410620797952, 33238204416, 590023296]

private def proj46 : Array ℤ :=
  #[(-0x19a1c8dfb5f2000000), (-0x158725db5a50c0000), 548543188382515200,
    201860722640093184, 18411630371536896, 1063030006001664, 44297330884608,
    1387002214400]

private def proj47 : Array ℤ :=
  #[0x622d9810333d0000000, (-0x83e364478265200000), (-0x1b18e2c9f806000000),
    (-0x1cc705fe3ff240000), (-199534430354669568), 158979616362823680, 16631243878170624,
    1007399012675584]

private def proj4 (r n : ℕ) : ℤ :=
  readAt (#[proj40, proj41, proj42, proj43, proj44, proj45, proj46, proj47].getD r #[]) n

private def left00 : Array ℤ :=
  #[1, 0, 0, 0, 0, 0, 0, 0]

private def left01 : Array ℤ :=
  #[0, 1, 0, 0, 0, 0, 0, 0]

private def left02 : Array ℤ :=
  #[20, 0, 1, 0, 0, 0, 0, 0]

private def left03 : Array ℤ :=
  #[0, 40, 0, 1, 0, 0, 0, 0]

private def left04 : Array ℤ :=
  #[738, 0, 60, 0, 1, 0, 0, 0]

private def left05 : Array ℤ :=
  #[0, 1876, 0, 80, 0, 1, 0, 0]

private def left06 : Array ℤ :=
  #[32776, 0, 3414, 0, 100, 0, 1, 0]

private def left07 : Array ℤ :=
  #[0, 95072, 0, 5352, 0, 120, 0, 1]

private def left0 (r n : ℕ) : ℤ :=
  readAt (#[left00, left01, left02, left03, left04, left05, left06, left07].getD r #[]) n

private def left10 : Array ℤ :=
  #[1, 0, 0, 0, 0, 0, 0, 0]

private def left11 : Array ℤ :=
  #[(-48), 1, 0, 0, 0, 0, 0, 0]

private def left12 : Array ℤ :=
  #[1700, (-48), 1, 0, 0, 0, 0, 0]

private def left13 : Array ℤ :=
  #[(-53952), 1720, (-48), 1, 0, 0, 0, 0]

private def left14 : Array ℤ :=
  #[1610034, (-54912), 1740, (-48), 1, 0, 0, 0]

private def left15 : Array ℤ :=
  #[(-46205280), 1644772, (-55872), 1760, (-48), 1, 0, 0]

private def left16 : Array ℤ :=
  #[1290458728, (-47319744), 1679910, (-56832), 1780, (-48), 1, 0]

private def left17 : Array ℤ :=
  #[(-35327777664), 1323946784, (-48453408), 1715448, (-57792), 1800, (-48), 1]

private def left1 (r n : ℕ) : ℤ :=
  readAt (#[left10, left11, left12, left13, left14, left15, left16, left17].getD r #[]) n

private def left20 : Array ℤ :=
  #[1, 0, 0, 0, 0, 0, 0, 0]

private def left21 : Array ℤ :=
  #[(-96), 1, 0, 0, 0, 0, 0, 0]

private def left22 : Array ℤ :=
  #[5684, (-96), 1, 0, 0, 0, 0, 0]

private def left23 : Array ℤ :=
  #[(-269184), 5704, (-96), 1, 0, 0, 0, 0]

private def left24 : Array ℤ :=
  #[11175042, (-271104), 5724, (-96), 1, 0, 0, 0]

private def left25 : Array ℤ :=
  #[(-424956096), 11289460, (-273024), 5744, (-96), 1, 0, 0]

private def left26 : Array ℤ :=
  #[15173829832, (-430410624), 11404278, (-274944), 5764, (-96), 1, 0]

private def left27 : Array ℤ :=
  #[(-516665727744), 15401558240, (-435903552), 11519496, (-276864), 5784, (-96), 1]

private def left2 (r n : ℕ) : ℤ :=
  readAt (#[left20, left21, left22, left23, left24, left25, left26, left27].getD r #[]) n

private def left30 : Array ℤ :=
  #[1, 0, 0, 0, 0, 0, 0, 0]

private def left31 : Array ℤ :=
  #[(-192), 1, 0, 0, 0, 0, 0, 0]

private def left32 : Array ℤ :=
  #[20564, (-192), 1, 0, 0, 0, 0, 0]

private def left33 : Array ℤ :=
  #[(-1625856), 20584, (-192), 1, 0, 0, 0, 0]

private def left34 : Array ℤ :=
  #[105929250, (-1629696), 20604, (-192), 1, 0, 0, 0]

private def left35 : Array ℤ :=
  #[(-6022945152), 106341268, (-1633536), 20624, (-192), 1, 0, 0]

private def left36 : Array ℤ :=
  #[309303339400, (-6055603968), 106753686, (-1637376), 20644, (-192), 1, 0]

private def left37 : Array ℤ :=
  #[(-14672227616256), 311437133408, (-6088339584), 107166504, (-1641216), 20664, (-192),
    1]

private def left3 (r n : ℕ) : ℤ :=
  readAt (#[left30, left31, left32, left33, left34, left35, left36, left37].getD r #[]) n

private def left40 : Array ℤ :=
  #[1, 0, 0, 0, 0, 0, 0, 0]

private def left41 : Array ℤ :=
  #[(-384), 1, 0, 0, 0, 0, 0, 0]

private def left42 : Array ℤ :=
  #[77972, (-384), 1, 0, 0, 0, 0, 0]

private def left43 : Array ℤ :=
  #[(-11140608), 77992, (-384), 1, 0, 0, 0, 0]

private def left44 : Array ℤ :=
  #[1257505122, (-11148288), 78012, (-384), 1, 0, 0, 0]

private def left45 : Array ℤ :=
  #[(-119367832320), 1259065300, (-11155968), 78032, (-384), 1, 0, 0]

private def left46 : Array ℤ :=
  #[9906275865352, (-119590927872), 1260625878, (-11163648), 78052, (-384), 1, 0]

private def left47 : Array ℤ :=
  #[(-737884448148480), 9931483543904, (-119814177024), 1262186856, (-11171328), 78072,
    (-384), 1]

private def left4 (r n : ℕ) : ℤ :=
  readAt (#[left40, left41, left42, left43, left44, left45, left46, left47].getD r #[]) n

private abbrev Case :=
  Fin 5

private def height (i : Case) : ℕ :=
  (![7, 7, 7, 7, 7] : Case → ℕ) i + 1

private abbrev J (i : Case) :=
  Fin (height i)

private def weight (i : Case) : ℤ :=
  (![0, 2, 4, 8, 16] : Case → ℤ) i

private def basisC (i : Case) : ℕ → Series :=
  ![basis0, basis1, basis2, basis3, basis4] i

private def Pm (i : Case) : Matrix (J i) (J i) ℤ := fun r c =>
  (![proj0, proj1, proj2, proj3, proj4] i) r.val c.val

private def leftInv (i : Case) : Matrix (J i) (J i) ℤ := fun r c =>
  (![left0, left1, left2, left3, left4] i) r.val c.val

private def columns (i : Case) : Matrix (J i) (J i) ℤ := fun r c =>
  basisC i (c.val + 1) (r.val + 1)

private def extracted (i : Case) : Matrix (J i) (J i) ℤ := fun r c =>
  basisC i (c.val + 1) (2 * (r.val + 1))

private def baseOK (i : Case) (n : ℕ) : Prop :=
  if weight i < 0 then conv ee (basisC i 0) n = unit n
  else basisC i 0 n = ep (weight i).toNat n

private instance instBase (i : Case) (n : ℕ) : Decidable (baseOK i n) := by
  unfold baseOK
  infer_instance

private lemma bases : ∀ i : Case, ∀ n : Fin (2 * height i + 1), baseOK i n.val := by
  decide +kernel

private lemma lower : ∀ i : Case, 2 * height i < 17 ∧ (weight i).toNat ≤ 16 := by
  decide +kernel

private def advance (i : Case) (r : J i) : Prop :=
  ∀ n : Fin (2 * height i + 1),
    basisC i (r.val + 1) n.val = conv dd (basisC i r.val) n.val

private instance instAdvance (i : Case) (r : J i) : Decidable (advance i r) := by
  unfold advance; infer_instance

private lemma p0r0 : advance 0 ⟨0, by decide⟩ := by decide +kernel

private lemma p0r1 : advance 0 ⟨1, by decide⟩ := by decide +kernel

private lemma p0r2 : advance 0 ⟨2, by decide⟩ := by decide +kernel

private lemma p0r3 : advance 0 ⟨3, by decide⟩ := by decide +kernel

private lemma p0r4 : advance 0 ⟨4, by decide⟩ := by decide +kernel

private lemma p0r5 : advance 0 ⟨5, by decide⟩ := by decide +kernel

private lemma p0r6 : advance 0 ⟨6, by decide⟩ := by decide +kernel

private lemma p0r7 : advance 0 ⟨7, by decide⟩ := by decide +kernel

private lemma adv0 (r : J 0) : advance 0 r := by
  fin_cases r
  · exact p0r0
  · exact p0r1
  · exact p0r2
  · exact p0r3
  · exact p0r4
  · exact p0r5
  · exact p0r6
  · exact p0r7

private lemma mat0 : columns 0 * Pm 0 = extracted 0 ∧ leftInv 0 * columns 0 = 1 := by
  decide +kernel

private lemma p1r0 : advance 1 ⟨0, by decide⟩ := by decide +kernel

private lemma p1r1 : advance 1 ⟨1, by decide⟩ := by decide +kernel

private lemma p1r2 : advance 1 ⟨2, by decide⟩ := by decide +kernel

private lemma p1r3 : advance 1 ⟨3, by decide⟩ := by decide +kernel

private lemma p1r4 : advance 1 ⟨4, by decide⟩ := by decide +kernel

private lemma p1r5 : advance 1 ⟨5, by decide⟩ := by decide +kernel

private lemma p1r6 : advance 1 ⟨6, by decide⟩ := by decide +kernel

private lemma p1r7 : advance 1 ⟨7, by decide⟩ := by decide +kernel

private lemma adv1 (r : J 1) : advance 1 r := by
  fin_cases r
  · exact p1r0
  · exact p1r1
  · exact p1r2
  · exact p1r3
  · exact p1r4
  · exact p1r5
  · exact p1r6
  · exact p1r7

private lemma mat1 : columns 1 * Pm 1 = extracted 1 ∧ leftInv 1 * columns 1 = 1 := by
  decide +kernel

private lemma p2r0 : advance 2 ⟨0, by decide⟩ := by decide +kernel

private lemma p2r1 : advance 2 ⟨1, by decide⟩ := by decide +kernel

private lemma p2r2 : advance 2 ⟨2, by decide⟩ := by decide +kernel

private lemma p2r3 : advance 2 ⟨3, by decide⟩ := by decide +kernel

private lemma p2r4 : advance 2 ⟨4, by decide⟩ := by decide +kernel

private lemma p2r5 : advance 2 ⟨5, by decide⟩ := by decide +kernel

private lemma p2r6 : advance 2 ⟨6, by decide⟩ := by decide +kernel

private lemma p2r7 : advance 2 ⟨7, by decide⟩ := by decide +kernel

private lemma adv2 (r : J 2) : advance 2 r := by
  fin_cases r
  · exact p2r0
  · exact p2r1
  · exact p2r2
  · exact p2r3
  · exact p2r4
  · exact p2r5
  · exact p2r6
  · exact p2r7

private lemma mat2 : columns 2 * Pm 2 = extracted 2 ∧ leftInv 2 * columns 2 = 1 := by
  decide +kernel

private lemma p3r0 : advance 3 ⟨0, by decide⟩ := by decide +kernel

private lemma p3r1 : advance 3 ⟨1, by decide⟩ := by decide +kernel

private lemma p3r2 : advance 3 ⟨2, by decide⟩ := by decide +kernel

private lemma p3r3 : advance 3 ⟨3, by decide⟩ := by decide +kernel

private lemma p3r4 : advance 3 ⟨4, by decide⟩ := by decide +kernel

private lemma p3r5 : advance 3 ⟨5, by decide⟩ := by decide +kernel

private lemma p3r6 : advance 3 ⟨6, by decide⟩ := by decide +kernel

private lemma p3r7 : advance 3 ⟨7, by decide⟩ := by decide +kernel

private lemma adv3 (r : J 3) : advance 3 r := by
  fin_cases r
  · exact p3r0
  · exact p3r1
  · exact p3r2
  · exact p3r3
  · exact p3r4
  · exact p3r5
  · exact p3r6
  · exact p3r7

private lemma mat3 : columns 3 * Pm 3 = extracted 3 ∧ leftInv 3 * columns 3 = 1 := by
  decide +kernel

private lemma p4r0 : advance 4 ⟨0, by decide⟩ := by decide +kernel

private lemma p4r1 : advance 4 ⟨1, by decide⟩ := by decide +kernel

private lemma p4r2 : advance 4 ⟨2, by decide⟩ := by decide +kernel

private lemma p4r3 : advance 4 ⟨3, by decide⟩ := by decide +kernel

private lemma p4r4 : advance 4 ⟨4, by decide⟩ := by decide +kernel

private lemma p4r5 : advance 4 ⟨5, by decide⟩ := by decide +kernel

private lemma p4r6 : advance 4 ⟨6, by decide⟩ := by decide +kernel

private lemma p4r7 : advance 4 ⟨7, by decide⟩ := by decide +kernel

private lemma adv4 (r : J 4) : advance 4 r := by
  fin_cases r
  · exact p4r0
  · exact p4r1
  · exact p4r2
  · exact p4r3
  · exact p4r4
  · exact p4r5
  · exact p4r6
  · exact p4r7

private lemma mat4 : columns 4 * Pm 4 = extracted 4 ∧ leftInv 4 * columns 4 = 1 := by
  decide +kernel

private lemma steps (i : Case) (r : J i) : advance i r := by
  fin_cases i
  · exact adv0 r
  · exact adv1 r
  · exact adv2 r
  · exact adv3 r
  · exact adv4 r

private lemma matrixOK (i : Case) :
    columns i * Pm i = extracted i ∧ leftInv i * columns i = 1 := by
  fin_cases i
  · exact mat0
  · exact mat1
  · exact mat2
  · exact mat3
  · exact mat4

private lemma uniqueM (i : Case) (T : Matrix (J i) (J i) ℤ)
    (h : columns i * T = extracted i) : T = Pm i := by
  have e := congrArg (leftInv i * ·) (h.trans (matrixOK i).1.symm)
  simpa only [← Matrix.mul_assoc, (matrixOK i).2, Matrix.one_mul] using e

private lemma seed (i : Case) (n : ℕ) (hn : n ≤ 2 * height i) :
    if weight i < 0 then conv eisen (basisC i 0) n = unit n
    else basisC i 0 n = ep (weight i).toNat n := by
  have z := bases i ⟨n, by omega⟩; unfold baseOK at z
  by_cases hh : weight i < 0 <;> simp only [hh, ↓reduceIte] at z ⊢
  · rw [← z]; unfold conv; apply sum_congr rfl; intro j hj
    rw [(inputs ⟨j, by have lt := mem_range.mp hj; have le := (lower i).1; omega⟩).1]
  · exact z

private abbrev H :=
  Fin 4

private abbrev F :=
  Fin 8

private def level (i : H) : ℕ :=
  (![2, 4, 8, 16] : H → ℕ) i

private def idx (i : H) : Case :=
  i.succ

private def b0m0 : Array (Array ℤ) :=
  #[#[3, 0, 0, 0, 0, 0, 0, 0], #[(-120), 36, 3, 0, 0, 0, 0, 0],
    #[4032, (-2880), (-240), 36, 3, 0, 0, 0],
    #[(-124416), 154368, 12864, (-4320), (-360), 36, 3, 0],
    #[3649536, (-6856704), (-571392), 317952, 26496, (-5760), (-480), 36],
    #[(-103514112), 272056320, 22671360, (-18395136), (-1532928), 539136, 44928, (-7200)],
    #[2866544640, (-10001055744), (-833421312), 917028864, 76419072, (-38412288),
      (-3201024), 817920],
    #[(-77970014208), 347807416320, 28983951360, (-41246392320), (-3437199360),
      2303115264, 191926272, (-69212160)]]

private def b0m1 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[(-4), (-4), 0, (-8), 1, 0, 0, 0],
    #[5137433100288, 383956549632, 13401784320, 243634176, 1922560, 0, 0, 1],
    #[(-48144580608), (-3676569600), (-132993024), (-2568192), (-22720), 0, 1, 0],
    #[260210688, 20533248, 787456, 17024, 200, 1, 0, 0]]

private def b0m2 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[4, 4, 0, 8, 1, 0, 0, 0],
    #[(-260211488), (-20534048), (-787456), (-18624), (-200), 0, 0, 1],
    #[48144671488, 3676660480, 132993024, 2749952, 22720, 0, 1, 0],
    #[(-5137440790528), (-383964239872), (-13401784320), (-259014656), (-1922560), 1, 0,
      0]]

private def b0m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1], #[40, 1, 0, 0, 0, 0, 0, (-12)],
    #[0, 0, 0, 0, 0, 0, 1, 0], #[1856, 80, 1, 0, 0, 0, (-12), 0],
    #[0, 0, 0, 0, 0, 1, 0, 0], #[92672, 5312, 120, 1, 0, (-12), 0, 0],
    #[403115, 27819, 864, 14, 1, 0, 0, 0]]

private def b0m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[(-40), 12, 1, 0, 0, 0, 0, 0],
    #[1344, (-960), (-80), 12, 1, 0, 0, 0],
    #[(-41472), 51456, 4288, (-1440), (-120), 12, 1, 0],
    #[129037, (-224772), (-18731), 9792, 816, (-168), (-14), 1],
    #[0, 0, 0, 0, 0, 1, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0]]

private def b0ms : Array (Array (Array ℤ)) :=
  #[b0m0, b0m1, b0m2, b0m3, b0m4]

private def b1m0 : Array (Array ℤ) :=
  #[#[3, 0, 0, 0, 0, 0, 0, 0], #[1608, 108, 3, 0, 0, 0, 0, 0],
    #[(-134208), 1728, 1488, 108, 3, 0, 0, 0],
    #[7285248, (-781056), (-194496), (-2592), 1368, 108, 3, 0],
    #[(-325472256), 71000064, 14690304, (-705024), (-249984), (-6912), 1248, 108],
    #[12955189248, (-4481630208), (-860295168), 100085760, 24345600, (-456192), (-300672),
      (-11232)],
    #[(-477184131072), 234101145600, 43183964160, (-8311652352), (-1767370752), 120324096,
      36059136, (-34560)],
    #[16616785969152, (-10835538739200), (-1950842880000), 539558019072, 107112333312,
      (-13023756288), (-3130257408), 124803072]]

private def b1m1 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[(-16), (-4), 0, (-20), 1, 0, 0, 0],
    #[49152, (-933888), (-539648), (-680320), (-45976), 1, 0, 0],
    #[(-3205962399744), (-274421514240), (-11847204864), (-302223360), (-4490240),
      (-32064), 0, 1],
    #[14305984512, 1251409920, 55996416, 1517568, 25280, 240, 1, 0]]

private def b1m2 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[16, 4, 0, 20, 1, 0, 0, 0],
    #[686464, 1117792, 539648, 1599840, 45976, 1, 0, 0],
    #[(-14471140352), (-1519781120), (-185511936), (-385984768), (-11059520), (-240), 0,
      1],
    #[3228045025280, 310280357888, 29150478336, 51689297920, 1478664704, 32064, 1, 0]]

private def b1m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1],
    #[(-536), 1, 0, 0, 0, 0, 0, (-36)], #[0, 0, 0, 0, 0, 0, 1, 0],
    #[310592, (-496), 1, 0, 0, 0, (-36), 17280],
    #[(-5960400), 9694, (-15), 1, 1, 1, 576, (-331776)],
    #[35766080, (-57976), 84, (-35), (-36), (-36), (-3456), 1990656],
    #[75492, 6265, 384, 469, 481, 480, 0, 0]]

private def b1m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[536, 36, 1, 0, 0, 0, 0, 0],
    #[(-44736), 576, 496, 36, 1, 0, 0, 0],
    #[2428416, (-260352), (-64832), (-864), 456, 36, 1, 0],
    #[(-4362812), 802044, 172039, (-6048), (-2568), (-84), 11, 1],
    #[2027772, (-550260), (-109461), 6876, 2127, 49, (-12), (-1)],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0]]

private def b1ms : Array (Array (Array ℤ)) :=
  #[b1m0, b1m1, b1m2, b1m3, b1m4]

private def b2m0 : Array (Array ℤ) :=
  #[#[3, 0, 0, 0, 0, 0, 0, 0], #[11976, 252, 3, 0, 0, 0, 0, 0],
    #[6003648, 342720, 11856, 252, 3, 0, 0, 0],
    #[(-211023360), 41142528, 5528640, 332640, 11736, 252, 3, 0],
    #[(-32494473216), (-8500322304), (-435197952), 27772416, 5058432, 322560, 11616, 252],
    #[5117060874240, 724602765312, (-16477655040), (-9695858688), (-640533504), 14805504,
      4593024, 312480],
    #[(-437604602609664), (-40959546753024), 5898706550784, 1106004492288, 7872712704,
      (-10370138112), (-827222016), 2241792],
    #[28811805289611264, 1628837168283648, (-670314900750336), (-82666125656064),
      5757942398976, 1517676281856, 39809519616, (-10539288576)]]

private def b2m1 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[(-4), (-4), 0, (-8), 1, 0, 0, 0],
    #[(-1081344), (-2322432), (-2198528), (-2701696), (-1240), 1, 0, 0],
    #[(-1222512476160), 666183598080, 413562138624, 564042172416, 537516224, (-433488), 1,
      0],
    #[0x121d0293185600000, (-0x39efc9d888f540000), (-0x2aa39e88ec1728000),
      (-0x3064af9f2b9045000), (-0x7660db4b19464e00), 5875820062272, (-28397816), 1]]

private def b2m2 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[4, 4, 0, 8, 1, 0, 0, 0],
    #[1086304, 2327392, 2198528, 2711616, 1240, 1, 0, 0],
    #[1691262159616, 340562840320, 539473367040, 607110694400, 8896, 433488, 1, 0],
    #[0x2f9a4d3456bc2c800, 0x540eea2dac3bac800, 0x2cb8e7f84aba50000, 0x6cb77892152db0000,
      0x7646f8edeb38b200, 6434292399936, 28397816, 1]]

private def b2m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[755, 1483, 789, 1918, 1565, 294, 861, 2191],
    #[(-67412), (-124571), (-66276), (-161112), (-131460), (-24696), (-72324), (-184044)],
    #[3283114, 5913193, 3146038, 7647783, 6240240, 1172288, 3433129, 8736336],
    #[(-97621768), (-173821540), (-92479799), (-224811468), (-183435840), (-34460160),
      (-100919028), (-256810176)],
    #[1799674256, 3187877852, 1696077256, 4123036706, 3364208640, 631998673, 1850852736,
      4709892096],
    #[(-19359596608), (-34215433456), (-18203979240), (-44252506535), (-36108011520),
      (-6783239316), (-19865188224), (-50551216128)],
    #[95729710397, 169040925885, 89936573472, 218629025810, 178391215543, 33512571936,
      98143819776, 249747701760]]

private def b2m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[3992, 84, 1, 0, 0, 0, 0, 0],
    #[2001216, 114240, 3952, 84, 1, 0, 0, 0],
    #[(-70341120), 13714176, 1842880, 110880, 3912, 84, 1, 0],
    #[(-855731507), (-245262876), (-13317419), 697536, 137904, 8904, 322, 7],
    #[67236816, (-11235120), (-1611932), (-105312), (-4312), (-119), (-2), 0],
    #[(-22916994), 3106428, 487295, 34801, 1618, 52, 1, 0],
    #[672073530, 163428043, 7922567, (-594879), (-101985), (-6438), (-231), (-5)]]

private def b2ms : Array (Array (Array ℤ)) :=
  #[b2m0, b2m1, b2m2, b2m3, b2m4]

private def b3m0 : Array (Array ℤ) :=
  #[#[3, 0, 0, 0, 0, 0, 0, 0], #[60360, 540, 3, 0, 0, 0, 0, 0],
    #[266890176, 4674240, 60240, 540, 3, 0, 0, 0],
    #[377568152064, 11392102656, 264479808, 4652640, 60120, 540, 3, 0],
    #[172913363103744, 9196349644800, 366973544448, 11205858816, 262074240, 4631040,
      60000, 540],
    #[10705571731243008, 1929773090783232, 158166837817344, 8746925322240, 356475190272,
      11020478976, 259673472, 4609440],
    #[(-0x334391bf6be40000), (-193906277594431488), 4285493659238400, 1577036897796096,
      143840862277632, 8304921722880, 346072897536, 10835963136],
    #[0xc45b3020667a00000, (-0x107c6c88ef8b00000), (-0x3631c593f00c0000),
      (-259204092947988480), (-1558862737145856), 1242028261785600, 129931592798208,
      7870304286720]]

private def b3m1 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[(-16), (-4), 0, (-20), 1, 0, 0, 0],
    #[0x1e22ceed7ca7af2ceeb979e000, 0x91b6c3972d77646520fdbc49000,
      (-0x44bb2c7c6e2712d2e668708400), 0x7b66fb8a0bd6bd93f63a1423180,
      (-0x720ca4fd6e3ce93183c61b11a8), (-0x3e3c8c078317b3a36b71), 0x1355f3e4cc18830a,
      (-5)],
    #[(-0xdb8050a37cadef82ac0000), (-0x7307caea59124530c10000), 0x73ac2753d169d7c1447000,
      (-0xafdd9d9fb3d3654222c800), 0x6f084282ef2c173740cc0, (-528896456809452048),
      (-1395688024239), 65],
    #[(-0x1e2e717ce124ee319000000), (-0xfd1124d05e97dc7a840000), 0xfe7abceb998a46374b0000,
      (-0x182e78df8f2e4eb584cf000), 0xf4455f200efd6c0d5b800, (-0x1025d6c16c5edfc0),
      (-3070513653328), 143]]

private def b3m2 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[16, 4, 0, 20, 1, 0, 0, 0],
    #[400946560, 598349152, 749689856, 722556000, 8536, 143, (-0xacd032ed775507306),
      0x4e8d2e6bf06c77a1f],
    #[186628239698944, 19584158083840, 162049819103232, 169849600395008, 6487125248704,
      30164784, (-0x22c3d288ef6c04762362df), 0xfcd5fb29b5fa4eff1a201],
    #[0x7aea19323873cc54d2000, 0x5b7c03e2fe3d6049d4800, 0x625013fbea73719890000,
      0x8734ee588710842c7d800, 0x22e13f855e424b75200, 0x1922f043095310c0,
      (-0x1e6085eecd5fc6075a115cd921856d0), 0xdcec883d1b72b77c2a37e7d751fedf]]

private def b3m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0],
    #[848, 858, 922, 1268, 46, 1268, (-0x127743f579d436037877dfcf6),
      0x2b6a51b5ea24e3a10d9b25b65a4d49f7521],
    #[(-172760), (-154439), (-165960), (-228240), (-8280), (-228240),
      0xcfbdbc899a935fa70b4495dcf8, (-0x1e86c173e8a1f00d3d911684377e5801e5b34)],
    #[18624399, 15538269, 16697580, 22963700, 833068, 22963700,
      (-0x51a544dbfa2274e66114ec27020d), 0xbff52c8bd208b7e9e4ded93315503c9027f6b8],
    #[(-1293586252), (-1032585940), (-1109637359), (-1526052240), (-55361520),
      (-1526052240), 0x1531c16d2f4e49a57debe16bc8b624,
      (-0x31d48bc508da79cb873607eb28360920117388e0)],
    #[58541753238, 45472531310, 48866007145, 67204009399, 2438000640, 67204009399,
      (-0x3a55a6e70ea8794c31a737002e18000), 0x8926a702f8f02be09e81018b4d408dc24a21fa800],
    #[(-1613768205304), (-1232833028632), (-1324841386524), (-1822016121515),
      (-66098391552), (-1822016121516), 0x62d8cf4411188b9c7ff1748856f05980,
      (-0xe8666173f6b00a5c947402621ed41f3644a16ca400)],
    #[21216798556244, 16044363624037, 17241829654464, 23712190637553, 860221779149,
      23712190637664, (-0x5066b5c02db46773832e014badf4f4800),
      0xbd0834f3d3e9af5e594bbcf7a681c802da549e2c000]]

private def b3m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[20120, 180, 1, 0, 0, 0, 0, 0],
    #[88963392, 1558080, 20080, 180, 1, 0, 0, 0],
    #[125856050688, 3797367552, 88159936, 1550880, 20040, 180, 1, 0],
    #[1531129627972, 83041736940, 3348925447, 102896352, 2415480, 42780, 555, 5],
    #[(-0x42d7a90cccefa5b0e95815806374730a), (-0x39d8dafa0faaeb84a2284e9ded7e628),
      (-0x2545b5038147762028c53508686252), (-0x124ed9dd5dfc8fe74c89a6e993eec),
      (-0x6df841aee040530e94830184927), (-0x1f2765a03fd4701996f05e00ad),
      (-0x67749e55e5465fe2b76a0001), (-0xee99a48586665760360000)],
    #[0x14b5c1a4f3dbd85a9ec1b, 0x1211c82373540c31d3fc, 0xbb163002b182026efd,
      0x5c1fd476e21beb3ab, 0x22a2a3f29b6c0730, 44225417518779212, 573886058520516,
      5170144671356],
    #[605322443202, 33008984569, 1335026442, 41086714, 965442, 17108, 222, 2]]

private def b3ms : Array (Array (Array ℤ)) :=
  #[b3m0, b3m1, b3m2, b3m3, b3m4]

private def mat (i : H) (t : ℕ) : Matrix F F ℤ := fun a b =>
  (((![b0ms, b1ms, b2ms, b3ms] i).getD t #[]).getD a.val #[]).getD b.val 0

private def ord (i : H) (j : F) : ℕ :=
  (![#[3, 3, 3, 3, 36, 0, 0, 0], #[3, 3, 3, 3, 108, 4976640, 0, 0],
          #[3, 3, 3, 3, 36, 8957952, 5944066965504, 429547761499467939840],
          #[3, 3, 3, 3, 108, 16920576, 875759199584256, 4980581935037543874325118976]]
        i).getD
    j.val 0

private def primary (i : H) (j : F) : ℕ :=
  (![#[1, 1, 1, 1, 4, 0, 0, 0], #[1, 1, 1, 1, 4, 4096, 0, 0],
          #[1, 1, 1, 1, 4, 4096, 33554432, 8589934592],
          #[1, 1, 1, 1, 4, 4096, 67108864, 4294967296]]
        i).getD
    j.val 0

private def away (i : H) (j : F) : ℕ :=
  (![#[3, 3, 3, 3, 9, 1, 1, 1], #[3, 3, 3, 3, 27, 1215, 1, 1],
          #[3, 3, 3, 3, 9, 2187, 177147, 50005940895],
          #[3, 3, 3, 3, 27, 4131, 13049829, 1159632097705626831]]
        i).getD
    j.val 0

private lemma heightEight : ∀ i : Case, height i = 8 := by decide +kernel

private def sub (i : Case) (j : F) : J i :=
  ⟨j.val, by rw [heightEight]; exact j.isLt⟩

private def op (i : Case) : Matrix F F ℤ := fun a b => Pm i (sub i a) (sub i b)

private def checks (i : H) : Prop :=
  let B := mat i 0
  let U := mat i 1
  let Ui := mat i 2
  let V := mat i 3
  let Vi := mat i 4
  op (idx i) - op 0 = (8 * (level i : ℤ)) • B ∧
    U * Ui = 1 ∧
      Ui * U = 1 ∧
        V * Vi = 1 ∧
          Vi * V = 1 ∧
            U * B * V = Matrix.diagonal (fun j => (ord i j : ℤ)) ∧
              ∀ j : F,
                ord i j = primary i j * away i j ∧
                  (primary i j).Coprime (away i j) ∧ (away i j).Coprime 2 ∧ away i j ≠ 0

private instance instChecks (i : H) : Decidable (checks i) := by
  unfold checks
  infer_instance

private lemma verified : ∀ i : H, checks i := by decide +kernel

private def label (i : H) : (F → ℤ) →+ (∀ j : F, ZMod (ord i j))
    where
  toFun x := fun j => ((mat i 1 *ᵥ x) j : ZMod (ord i j))
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [Matrix.mulVec_add]

private lemma exactness (i : H) :
    Function.Surjective (label i) ∧
      ∀ x : F → ℤ, label i x = 0 ↔ ∃ v : F → ℤ, mat i 0 *ᵥ v = x := by
  obtain ⟨_, a, b, c, _, d, _⟩ := verified i; constructor
  · intro y; let v : F → ℤ := fun j => ZMod.cast (y j); refine ⟨mat i 2 *ᵥ v, ?_⟩
    funext j; change (((mat i 1 *ᵥ (mat i 2 *ᵥ v)) j) : ZMod (ord i j)) = _
    rw [Matrix.mulVec_mulVec, a, Matrix.one_mulVec]; exact ZMod.intCast_zmod_cast _
  · intro x; constructor
    · intro h
      have div (j : F) : (ord i j : ℤ) ∣ (mat i 1 *ᵥ x) j :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun h j)
      choose z hz using div
      have e : mat i 1 *ᵥ x = (Matrix.diagonal (fun j => (ord i j : ℤ))) *ᵥ z := by
        funext j; rw [Matrix.mulVec_diagonal]; exact hz j
      have inj : Function.Injective (mat i 1).mulVec := by
        intro v w eq
        have g := congrArg ((mat i 2).mulVec) eq
        change mat i 2 *ᵥ (mat i 1 *ᵥ v) = mat i 2 *ᵥ (mat i 1 *ᵥ w) at g
        simpa only [Matrix.mulVec_mulVec, b, Matrix.one_mulVec] using g
      refine ⟨mat i 3 *ᵥ z, inj ?_⟩
      rw [e, ← d, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    · rintro ⟨v, rfl⟩; let y := mat i 4 *ᵥ v
      have vEq : mat i 3 *ᵥ y = v := by
        change mat i 3 *ᵥ (mat i 4 *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, c, Matrix.one_mulVec]
      have h :
        mat i 1 *ᵥ (mat i 0 *ᵥ v) = (Matrix.diagonal (fun j => (ord i j : ℤ))) *ᵥ y := by
        rw [← d, ← Matrix.mulVec_mulVec, vEq, ← Matrix.mulVec_mulVec]
      funext j; change (((mat i 1 *ᵥ (mat i 0 *ᵥ v)) j) : ZMod (ord i j)) = 0
      rw [h, Matrix.mulVec_diagonal]; simp

private def factors (i : H) (j : F) :
    ZMod (ord i j) ≃+* (ZMod (primary i j) × ZMod (away i j)) :=
  let h := (verified i).2.2.2.2.2.2 j
  (ZMod.ringEquivCongr h.1).trans (ZMod.chineseRemainder h.2.1)

private def split (i : H) :
    (∀ j : F, ZMod (ord i j)) →+ (∀ j : F, ZMod (primary i j) × ZMod (away i j))
    where
  toFun x := fun j => factors i j (x j)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

private lemma group (i : H) :
    ∃ f : (F → ℤ) →+ (∀ j : F, ZMod (primary i j) × ZMod (away i j)),
      Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ v, mat i 0 *ᵥ v = x := by
  have surj : Function.Surjective (split i) := fun x =>
    ⟨fun j => (factors i j).symm (x j), funext fun j => (factors i j).apply_symm_apply _⟩
  have inj : Function.Injective (split i) := fun _ _ e =>
    funext fun j => (factors i j).injective (congrFun e j)
  refine ⟨(split i).comp (label i), surj.comp (exactness i).1, ?_⟩; intro x
  change split i (label i x) = 0 ↔ _; rw [← map_zero (split i), inj.eq_iff]
  exact (exactness i).2 x

private noncomputable def changeBasis {R : Type*} [CommRing R] (M N : Matrix F F R)
    (a : M * N = 1) (b : N * M = 1) : (F → R) ≃ (F → R)
    where
  toFun := M.mulVec
  invFun := N.mulVec
  left_inv v := by rw [Matrix.mulVec_mulVec, b, Matrix.one_mulVec]
  right_inv v := by rw [Matrix.mulVec_mulVec, a, Matrix.one_mulVec]

private lemma kerSmith (i : H) (q : ℕ) [NeZero q] :
    let f := Int.castRingHom (ZMod q)
    let B := f.mapMatrix (mat i 0)
    let D := Matrix.diagonal (fun j : F => (ord i j : ZMod q))
    Nat.card { x : F → ZMod q // B *ᵥ x = 0 } =
      Nat.card { x : F → ZMod q // D *ᵥ x = 0 } := by
  intro f B D; obtain ⟨_, a, b, c, d, e, _⟩ := verified i
  let lift : Matrix F F ℤ → Matrix F F (ZMod q) := f.mapMatrix
  have mul (x y : Matrix F F ℤ) : lift (x * y) = lift x * lift y := by
    exact map_mul f.mapMatrix x y
  have one : lift 1 = 1 := by exact map_one f.mapMatrix
  let u :=
    changeBasis (lift (mat i 1)) (lift (mat i 2)) (by rw [← mul, a, one])
      (by rw [← mul, b, one])
  let v :=
    changeBasis (lift (mat i 3)) (lift (mat i 4)) (by rw [← mul, c, one])
      (by rw [← mul, d, one])
  have eq : D = lift (mat i 1) * B * lift (mat i 3) := by
    change _ = lift _ * lift _ * lift _; rw [← mul, ← mul, e]; ext j k
    change Matrix.diagonal _ j k = f (Matrix.diagonal _ j k)
    by_cases eq : j = k <;> simp [Matrix.diagonal, eq]
  symm; apply Nat.card_congr (v.subtypeEquiv ?_); intro x
  change D *ᵥ x = 0 ↔ B *ᵥ (lift (mat i 3) *ᵥ x) = 0
  rw [eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; change u (_) = 0 ↔ _
  have z : u 0 = 0 := Matrix.mulVec_zero (lift (mat i 1)); constructor
  · intro e; apply u.injective; rw [e, z]
  · intro e; rw [e, z]

private lemma scalar (n d : ℕ) [NeZero n] :
    Nat.card { x : ZMod n // (d : ZMod n) * x = 0 } = Nat.gcd n d := by
  let g := n.gcd d; let t := n / g; have np := NeZero.pos n
  have gp : 0 < g := Nat.gcd_pos_of_pos_left d np
  have tg : t * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have tp : 0 < t := Nat.pos_of_ne_zero (fun z => by rw [z, zero_mul] at tg; omega)
  have criterion (x : ZMod n) : (d : ZMod n) * x = 0 ↔ t ∣ x.val := by
    rw [show (d : ZMod n) * x = x.val • (d : ZMod n) by
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm],
      addOrderOf_dvd_iff_nsmul_eq_zero.symm, ZMod.addOrderOf_coe d (NeZero.ne n)]
  let forward (x : Fin g) : ZMod n := (t * x.val : ℕ)
  have small (x : Fin g) : t * x.val < n := by
    rw [← tg]
    exact Nat.mul_lt_mul_of_pos_left x.isLt tp
  have ok (x : Fin g) : (d : ZMod n) * forward x = 0 :=
    (criterion _).mpr
      (by
        rw [show (forward x).val = t * x.val from ZMod.val_natCast_of_lt (small x)]
        exact dvd_mul_right ..)
  let e : Fin g ≃ { x : ZMod n // (d : ZMod n) * x = 0 } :=
    { toFun := fun x => ⟨forward x, ok x⟩,
      invFun := fun y =>
        ⟨y.val.val / t,
          (Nat.div_lt_iff_lt_mul tp).2 (by rw [Nat.mul_comm, tg]; exact y.val.val_lt)⟩,
      left_inv := by
        intro x; apply Fin.ext; change (forward x).val / t = x.val
        rw [show (forward x).val = t * x.val from ZMod.val_natCast_of_lt (small x),
          Nat.mul_div_cancel_left _ tp],
      right_inv := by
        intro y; apply Subtype.ext
        change ((t * (y.val.val / t) : ℕ) : ZMod n) = y.val
        rw [Nat.mul_div_cancel' ((criterion _).1 y.property), ZMod.natCast_zmod_val] }
  exact (Nat.card_congr e.symm).trans (Nat.card_fin g)

private def coordKer (q : ℕ) [NeZero q] (d : F → ℕ) :
    { x : F → ZMod q // Matrix.diagonal (fun j => (d j : ZMod q)) *ᵥ x = 0 } ≃
      (∀ j : F, { z : ZMod q // (d j : ZMod q) * z = 0 })
    where
  toFun x
    j :=
    ⟨x.val j, by
      have e := congrFun x.property j
      simpa only [Matrix.mulVec_diagonal, Pi.zero_apply] using e⟩
  invFun
    y :=
    ⟨fun j => (y j).val, by funext j; rw [Matrix.mulVec_diagonal]; exact (y j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma kernel (i : H) (j : ℕ) :
    Nat.card
        { x : F → ZMod (2 ^ j) //
          ((Int.castRingHom (ZMod (2 ^ j))).mapMatrix (mat i 0)) *ᵥ x = 0 } =
      ∏ k : F, Nat.gcd (2 ^ j) (ord i k) := by
  rw [kerSmith, Nat.card_congr (coordKer _ (ord i)), Nat.card_pi]
  apply prod_congr rfl; intro k _; exact scalar ..

private lemma spanSpec (i : Case) :
    let cols : Matrix F F ℤ := fun r c => basisC i (c.val + 1) (r.val + 1)
    let img : Matrix F F ℤ := fun r c => basisC i (c.val + 1) (2 * (r.val + 1))
    cols * op i = img ∧ ∀ M : Matrix F F ℤ, cols * M = img → M = op i := by
  fin_cases i
  · exact ⟨(matrixOK 0).1, uniqueM 0⟩
  · exact ⟨(matrixOK 1).1, uniqueM 1⟩
  · exact ⟨(matrixOK 2).1, uniqueM 2⟩
  · exact ⟨(matrixOK 3).1, uniqueM 3⟩
  · exact ⟨(matrixOK 4).1, uniqueM 4⟩

private lemma primaryValues :
    ∀ i : H,
      ∀ j : F,
        primary i j =
          (if j.val < 4 then 1
          else
            if j.val = 4 then 4
            else
              if i = 0 then 0
              else
                if j.val = 5 then 2 ^ 12
                else
                  if i = 1 then 0
                  else
                    if j.val = 6 then (if i = 2 then 2 ^ 25 else 2 ^ 26)
                    else if i = 2 then 2 ^ 33 else 2 ^ 32) :=
  by decide +kernel

private lemma equalSizes :
    ∀ n : Fin 26,
      (∏ j : F, Nat.gcd (2 ^ n.val) (ord 2 j)) =
        (∏ j : F, Nat.gcd (2 ^ n.val) (ord 3 j)) :=
  by decide +kernel

private lemma sizes :
    (∏ j : F, Nat.gcd (2 ^ 26) (ord 2 j)) = 2 ^ 65 ∧
      (∏ j : F, Nat.gcd (2 ^ 26) (ord 3 j)) = 2 ^ 66 :=
  by decide +kernel

/--
**Smith defects of four weight changes.** Use $E(q)=1+24\sum_{n\ge1}(\sum_{a\mid n,\ a\text{
odd}}a)q^n$ and $d(q)=(E(q)/E(q^2)-1)/24$. The leading term of $d$ is $q$. Write $U(\sum
c_iq^i)=\sum c_{2i}q^i$. For $1\le j\le N$, define the endomorphism $M_{m,N}$ on the
integral span of $d,\ldots,d^N$ by taking the unique polynomial in that span congruent to
$E(q)^{-m}U(E(q)^m d^j)$ modulo $q^{N+1}$ as its value on $d^j$. The input expansion through
$q^{2N}$ suffices. The weight is $2m$.

Fix $N=8$ and $h=2,4,8,16$. The difference $M_{h,8}-M_{0,8}$ is divisible by $8h$ over the
integers. Let $B_h$ be the quotient and $G_h=\mathbf Z^8/B_h\mathbf Z^8$. Write $C_j=\mathbf
Z/j\mathbf Z$. At $h=2$ the free rank is three and the two-primary torsion is $C_4$. At
$h=4$ the free rank is two and this torsion is $C_4\oplus C_{2^{12}}$. At $h=8$ and $h=16$
the free rank is zero. Both two-primary groups have order $2^{72}$ and contain the factors
$C_4\oplus C_{2^{12}}$. The other two factors have orders $2^{25},2^{33}$ at $h=8$ and
$2^{26},2^{32}$ at $h=16$. In particular the kernel sizes of $B_8,B_{16}$ modulo $2^j$ first
differ at $j=26$, where they are $2^{65}$ and $2^{66}$.

Source: Kevin Buzzard, [Project for “p-adic modular forms” lectures](https://swc-math.github.io/aws/2001/01BuzzardPD.pdf#page=2), pp. 1–2, “Introduction and weight 0” and “Other weights.” The Eisenstein series and the change of weight are from the project; the four integral differences and their Smith factors are derived here.
-/
public theorem smith_defects_of_dyadic_weight_changes_in_the_atkin_operator :
    let h : Fin 5 → ℕ := ![0, 2, 4, 8, 16]
    let one (n : ℕ) : ℤ := if n = 0 then 1 else 0
    let e (n : ℕ) : ℤ :=
      if n = 0 then 1
      else 24 * ∑ j ∈ range (n + 1), if j % 2 = 1 ∧ j ∣ n then (j : ℤ) else 0
    let cv (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), a j * b (n - j)
    ∃ (d : ℕ → ℤ) (p : ℕ → ℕ → ℤ) (b : Fin 5 → ℕ → ℕ → ℤ) (M :
      Fin 5 → Matrix (Fin 8) (Fin 8) ℤ),
      d 0 = 0 ∧
        d 1 = 1 ∧
          (∀ n ≤ 16,
              cv (fun t => if t % 2 = 0 then e (t / 2) else 0) (fun j => one j + 24 * d j)
                  n =
                e n) ∧
            (∀ n ≤ 16, p 0 n = one n) ∧
              (∀ j < 16, ∀ n ≤ 16, p (j + 1) n = cv e (p j) n) ∧
                (∀ i : Fin 5,
                    (∀ n ≤ 16, b i 0 n = p (h i) n) ∧
                      (∀ j : Fin 8, ∀ n ≤ 16, b i (j.val + 1) n = cv d (b i j.val) n) ∧
                        let U : Matrix (Fin 8) (Fin 8) ℤ := fun r c =>
                          b i (c.val + 1) (r.val + 1)
                        let V : Matrix (Fin 8) (Fin 8) ℤ := fun r c =>
                          b i (c.val + 1) (2 * (r.val + 1))
                        U * M i = V ∧ ∀ T, U * T = V → T = M i) ∧
                  ∃ B : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ,
                    (∀ i : Fin 4, M i.succ - M 0 = (8 * (h i.succ : ℤ)) • B i) ∧
                      (∀ i : Fin 4,
                          let factors (j : Fin 8) : ℕ :=
                            if j.val < 4 then 1
                            else
                              if j.val = 4 then 4
                              else
                                if i = 0 then 0
                                else
                                  if j.val = 5 then 2 ^ 12
                                  else
                                    if i = 1 then 0
                                    else
                                      if j.val = 6 then (if i = 2 then 2 ^ 25 else 2 ^ 26)
                                      else if i = 2 then 2 ^ 33 else 2 ^ 32
                          ∃ o : Fin 8 → ℕ,
                            (∀ j, (o j).Coprime 2 ∧ o j ≠ 0) ∧
                              ∃ f :
                                (Fin 8 → ℤ) →+
                                  (∀ j : Fin 8, ZMod (factors j) × ZMod (o j)),
                                Function.Surjective f ∧
                                  ∀ x, f x = 0 ↔ ∃ v, (B i) *ᵥ v = x) ∧
                        let size (i : Fin 4) (n : ℕ) : ℕ :=
                          Nat.card
                            { x : Fin 8 → ZMod (2 ^ n) //
                              ((Int.castRingHom (ZMod (2 ^ n))).mapMatrix (B i)) *ᵥ x =
                                0 }
                        (∀ n < 26, size 2 n = size 3 n) ∧
                          size 2 26 = 2 ^ 65 ∧ size 3 26 = 2 ^ 66 := by
  intro h one e cv
  refine
    ⟨dd, ep, basisC, op, by decide +kernel, by decide +kernel, fun n hn =>
      coordEq n (by omega), fun n hn => wt0 ⟨n, by omega⟩, fun j hj n hn =>
      wtEq j n hj (by omega), ?_, ?_⟩
  · intro i; refine ⟨?_, ?_, spanSpec i⟩
    · intro n hn
      have he : ∀ i : Case, (weight i).toNat = h i ∧ ¬weight i < 0 := by decide +kernel
      have hl : n ≤ 2 * height i := by rw [heightEight]; omega
      simpa only [(he i).1, (he i).2, ↓reduceIte] using seed i n hl
    · intro j n hn; exact steps i (sub i j) ⟨n, by rw [heightEight]; omega⟩
  · refine ⟨fun i => mat i 0, ?_, ?_, ?_⟩
    · intro i; have eq : ∀ i : H, level i = h i.succ := by decide +kernel
      rw [← eq]; exact (verified i).1
    · intro i factors; refine ⟨away i, fun j => ((verified i).2.2.2.2.2.2 j).2.2, ?_⟩
      let claim (f : F → ℕ) : Prop :=
        ∃ g : (F → ℤ) →+ (∀ j : F, ZMod (f j) × ZMod (away i j)),
          Function.Surjective g ∧ ∀ x, g x = 0 ↔ ∃ v, mat i 0 *ᵥ v = x
      exact
        (congrArg claim (show primary i = factors from funext (primaryValues i))).mp
          (group i)
    · intro size
      have e (i : H) (n : ℕ) : size i n = ∏ j : F, Nat.gcd (2 ^ n) (ord i j) := kernel i n
      exact
        ⟨fun n hn => (e 2 n).trans ((equalSizes ⟨n, hn⟩).trans (e 3 n).symm),
          (e 2 26).trans sizes.1, (e 3 26).trans sizes.2⟩


end AtkinWeightDefects
