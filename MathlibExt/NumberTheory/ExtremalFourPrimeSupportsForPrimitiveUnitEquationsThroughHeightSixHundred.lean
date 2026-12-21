/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Extremal four-prime supports for primitive unit equations through height 600 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def pool : Finset ℕ :=
  ({ 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31 } : Finset ℕ)

private def heights : Fin 5 → ℕ :=
  ![50, 100, 200, 400, 600]

private def cnt (S : Finset ℕ) (H : ℕ) : ℕ :=
  ∑ a ∈ range 301,
    ((range (601 - a)).filter
        (fun b ↦
          0 < a ∧
            a ≤ b ∧
              a + b ≤ H ∧
                Nat.Coprime a b ∧
                  a.primeFactors ⊆ S ∧ b.primeFactors ⊆ S ∧ (a + b).primeFactors ⊆ S)).card

private def first : Finset ℕ :=
  ({ 2, 3, 5, 7 } : Finset ℕ)

private def second : Finset ℕ :=
  ({ 2, 3, 5, 11 } : Finset ℕ)

private def peak : Fin 5 → ℕ :=
  ![42, 48, 53, 59, 59]

private def runner : Fin 5 → ℕ :=
  ![30, 35, 41, 44, 44]

private def skip : Fin 5 → ℕ :=
  ![11, 12, 15, 16, 16]

private def allowed : Fin 5 → Finset ℕ :=
  ![({ 11, 17 } : Finset ℕ), ({ 11, 13 } : Finset ℕ), ({ 11 } : Finset ℕ),
    ({ 11 } : Finset ℕ), ({ 11 } : Finset ℕ)]

private def primeAt : Fin 11 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def limbs : Array ℕ :=
  #[154756676622088774157862912, 116099416875683899523473409, 4951840448902361100660768769,
    19807074275429808257391149059, 658267192330735140749778945, 39615294912240721135518351365,
    386872790568664589465059331, 198270917968634560052207625, 39614142945368630902019735553,
    39614246567665496063616221187, 9951882147836009545700745221, 2562928642919302264566841361,
    39614400016871171109817417731, 39652868414240203824529727521,
    1402358712463198401259896841, 39614133208063819141729026055, 125733164409217693020856321,
    938133521880319469792788545, 39614116675457533267964608515, 39662445373476400536454701185,
    39623757411996724765985374213, 234548137864679265621114891, 39652962861570987117349183505,
    39614709343980353247730745601, 39614173343281120675369058307,
    5000124278106411181432381445, 39701131002576872376053071905,
    39623766941475050765181550595, 504148039831970142715142153, 39614428353951385965150863873,
    3104535686281616749875953671, 1363673360489670794100614145, 39623757978667777963535106049,
    39614116675457673423625404435, 19855404744973297297576337473,
    39769055313068866560254279693, 39691506817378941175754653699,
    39662445382691840455505684481, 39618942935739303718771769473,
    10222693259520737568811384867, 39662443053789268622775951365,
    39701131002576872376195123201, 155362333977855897888620555, 657719397962977396122478593,
    39623757471948643314786369553, 39623769196595003637728018439, 116441751840574399634743553,
    39623759749582230053428791297, 6189886730479857862065635331, 2678986699821231626925383689,
    39926026627385432807760199685, 39692677973490064910400356419,
    39662445373470841132808151073, 39623776333744458957672695809,
    39623767274087170049442840579, 39662445378655610203004772373, 860762269998067350478258185,
    39614211122283917250807201923, 39662464272165774179717636609,
    39623759749565209922540472321, 39614097790031348247327539207, 426302854168324050868250625,
    39623759749546201290641540097, 39769161411823111079098073099,
    39662483171422531523076169729, 21054656813492648614240976933,
    39701140481359303269709512723, 39662445373468450276717373441,
    12379501926615910421075345473, 40237903508912890906148897027, 203106626434113973344608269,
    5038847680955137684639057921, 39933254211162156418493054979,
    39662463229917978615682852865, 39615448385111550018562557953, 7]

private def mask (n : ℕ) :=
  (limbs[n / 8]! >>> (12 * (n % 8))) % 4096

private def sub (w m : ℕ) : Bool :=
  (w &&& m) == w

private def bag (w : ℕ) : Finset ℕ :=
  ((univ : Finset (Fin 11)).filter (fun j ↦ w.testBit j.val)).image primeAt

private theorem mFacts (n : Fin 601) :
    (mask n.val < 2048 ↔ 0 < n.val ∧ n.val.primeFactors ⊆ pool) ∧
      (mask n.val < 2048 → bag (mask n.val) = n.val.primeFactors) :=
  by revert n; decide +kernel

private def sm (m : ℕ) :=
  (range 601).filter (fun n ↦ sub (mask n) m)

private theorem smOK (m : Fin 2048) :
    sm m.val = (Icc 1 600).filter (fun n ↦ n.primeFactors ⊆ bag m.val) := by
  have inc (w : ℕ) : bag w ⊆ pool := by
    intro q h; rcases mem_image.mp h with ⟨i, _, rfl⟩
    exact (by decide +kernel : ∀ i : Fin 11, primeAt i ∈ pool) i
  have testSub {n : ℕ} (hn : n < 601) :
    sub (mask n) m.val = true ↔ 0 < n ∧ n.primeFactors ⊆ bag m.val := by
    have info := mFacts ⟨n, hn⟩; change (mask n < 2048 ↔ _) ∧ (mask n < 2048 → _) at info
    have pure : (mask n &&& m.val) = mask n → mask n < 2048 := fun e ↦
      e ▸ lt_of_le_of_lt Nat.and_le_right m.isLt
    have rule (a b : Fin 2048) : sub a.val b.val = true ↔ bag a.val ⊆ bag b.val := by
      unfold bag; constructor
      · intro h v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv; apply mem_image.mpr;
        refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩; have eq := beq_iff_eq.mp h;
        have e := congrArg (fun n : ℕ ↦ n.testBit i.val) eq; rw [Nat.testBit_and] at e;
        have ha : a.val.testBit i.val = true := (mem_filter.mp hi).2; rw [ha] at e;
        simpa using e
      · intro h; apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro j;
        rw [Nat.testBit_and]; by_cases e : a.val.testBit j = true
        · have lj : j < 11 := by
            by_contra! l
            have z :=
              Nat.testBit_lt_two_pow (x := a.val) (i := j)
                (lt_of_lt_of_le a.isLt
                  (show 2048 ≤ 2 ^ j from by
                    exact Nat.pow_le_pow_right (by
            decide : 0 < 2) l))
            simp [e] at z
          let i : Fin 11 := ⟨j, lj⟩;
          have mi :
            primeAt i ∈
              ((univ : Finset (Fin 11)).filter (fun i ↦ a.val.testBit i.val)).image primeAt :=
            mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, e⟩, rfl⟩;
          obtain ⟨v, mv, ev⟩ := mem_image.mp (h mi);
          have inj : Function.Injective primeAt := by
            unfold Function.Injective
            decide +kernel
          have vi := inj ev; subst v;
          have hv : b.val.testBit j = true := (mem_filter.mp mv).2; simp [e, hv]
        · simp [Bool.eq_false_iff.mpr e]
    constructor
    · intro h; have l := pure (beq_iff_eq.mp h);
      exact ⟨(info.1.mp l).1, info.2 l ▸ (rule ⟨mask n, l⟩ m).mp h⟩
    · rintro ⟨pos, h⟩; have l := info.1.mpr ⟨pos, Subset.trans h (inc _)⟩;
      apply (rule ⟨mask n, l⟩ m).mpr; rw [info.2 l]; exact h
  ext n; simp only [sm, mem_filter, mem_Icc, mem_range]; by_cases hn : n < 601
  · rw [testSub hn]; constructor
    · rintro ⟨_, pos, sub⟩; exact ⟨⟨pos, by omega⟩, sub⟩
    · rintro ⟨⟨pos, _⟩, sub⟩; exact ⟨hn, pos, sub⟩
  · omega

private def supports : Array ℕ :=
  #[15, 23, 39, 71, 135, 263, 519, 1031, 27, 43, 75, 139, 267, 523, 1035, 51, 83, 147, 275,
    531, 1043, 99, 163, 291, 547, 1059, 195, 323, 579, 1091, 387, 643, 1155, 771, 1283, 1539,
    29, 45, 77, 141, 269, 525, 1037, 53, 85, 149, 277, 533, 1045, 101, 165, 293, 549, 1061,
    197, 325, 581, 1093, 389, 645, 1157, 773, 1285, 1541, 57, 89, 153, 281, 537, 1049, 105,
    169, 297, 553, 1065, 201, 329, 585, 1097, 393, 649, 1161, 777, 1289, 1545, 113, 177, 305,
    561, 1073, 209, 337, 593, 1105, 401, 657, 1169, 785, 1297, 1553, 225, 353, 609, 1121, 417,
    673, 1185, 801, 1313, 1569, 449, 705, 1217, 833, 1345, 1601, 897, 1409, 1665, 1793, 30,
    46, 78, 142, 270, 526, 1038, 54, 86, 150, 278, 534, 1046, 102, 166, 294, 550, 1062, 198,
    326, 582, 1094, 390, 646, 1158, 774, 1286, 1542, 58, 90, 154, 282, 538, 1050, 106, 170,
    298, 554, 1066, 202, 330, 586, 1098, 394, 650, 1162, 778, 1290, 1546, 114, 178, 306, 562,
    1074, 210, 338, 594, 1106, 402, 658, 1170, 786, 1298, 1554, 226, 354, 610, 1122, 418, 674,
    1186, 802, 1314, 1570, 450, 706, 1218, 834, 1346, 1602, 898, 1410, 1666, 1794, 60, 92,
    156, 284, 540, 1052, 108, 172, 300, 556, 1068, 204, 332, 588, 1100, 396, 652, 1164, 780,
    1292, 1548, 116, 180, 308, 564, 1076, 212, 340, 596, 1108, 404, 660, 1172, 788, 1300,
    1556, 228, 356, 612, 1124, 420, 676, 1188, 804, 1316, 1572, 452, 708, 1220, 836, 1348,
    1604, 900, 1412, 1668, 1796, 120, 184, 312, 568, 1080, 216, 344, 600, 1112, 408, 664,
    1176, 792, 1304, 1560, 232, 360, 616, 1128, 424, 680, 1192, 808, 1320, 1576, 456, 712,
    1224, 840, 1352, 1608, 904, 1416, 1672, 1800, 240, 368, 624, 1136, 432, 688, 1200, 816,
    1328, 1584, 464, 720, 1232, 848, 1360, 1616, 912, 1424, 1680, 1808, 480, 736, 1248, 864,
    1376, 1632, 928, 1440, 1696, 1824, 960, 1472, 1728, 1856, 1920]

private def supportMask (j : Fin 330) :=
  supports[j.val]!

private def pick (j : Fin 330) :=
  bag (supportMask j)

private theorem sizes (j : Fin 330) : supportMask j < 2048 := by revert j; decide +kernel

private theorem cover : (univ : Finset (Fin 330)).image pick = pool.powersetCard 4 := by
  decide +kernel

private def classOK (S : Finset ℕ) (m : ℕ) (i : Fin 5) : Prop :=
  (m ≤ peak i ∧ (m = peak i ↔ S = first)) ∧
    (S ≠ first → m ≤ runner i ∧ (m = runner i ↔ S = second)) ∧
      (3 ∉ S → m ≤ skip i ∧ (m = skip i ↔ ∃ p ∈ allowed i, S = { 2, 5, 7, p }))

private instance dc (S : Finset ℕ) (m : ℕ) (i : Fin 5) : Decidable (classOK S m i) := by
  unfold classOK; infer_instance

private theorem bits (a b : ℕ) :
    sub a b = true ↔ ∀ i : ℕ, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i hi; have e := congrArg (fun x : ℕ ↦ x.testBit i) (beq_iff_eq.mp h);
    simpa only [Nat.testBit_and, hi, Bool.true_and] using e
  · intro h; apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and];
    by_cases e : a.testBit i = true
    · simp [e, h i e]
    · simp [Bool.eq_false_iff.mpr e]

private theorem unionOK (a b w : ℕ) :
    sub (a ||| b) w = true ↔ sub a w = true ∧ sub b w = true := by
  simp only [bits, Nat.testBit_or, Bool.or_eq_true_iff]; aesop

private def pc (m : ℕ) :=
  let a : Array ℕ :=
    #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3,
      4, 4, 5, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4,
      4, 5, 4, 5, 5, 6];
  a[m % 64]! + a[m / 64]!

private def tiny (m : ℕ) :=
  m < 2048 ∧ pc m ≤ 4

private theorem weight (m : Fin 2048) : pc m.val = (bag m.val).card := by
  revert m
  decide +kernel

private theorem reduced (u : ℕ) (j : Fin 330) (h : sub u (supportMask j) = true) : tiny u := by
  have size : u < 2048 :=
    lt_of_le_of_lt ((beq_iff_eq.mp h) ▸ (Nat.and_le_right (n := u) (m := supportMask j)))
      (sizes j)
  refine ⟨size, ?_⟩;
  have card : (pick j).card = 4 :=
    (mem_powersetCard.mp (cover ▸ mem_image_of_mem pick (mem_univ j))).2
  have incl : bag u ⊆ pick j := by
    intro x hx; rcases mem_image.mp hx with ⟨i, hi, rfl⟩
    exact
      mem_image.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, (bits _ _).mp h _ (mem_filter.mp hi).2⟩, rfl⟩
  exact (weight ⟨u, size⟩).le.trans ((card_le_card incl).trans card.le)

private theorem individual (j : Fin 330) (n : ℕ) (h : n < 601) :
    sub (mask n) (supportMask j) = true ↔ 0 < n ∧ n.primeFactors ⊆ pick j := by
  have e := smOK ⟨_, sizes j⟩;
  have f :
    n ∈ sm (supportMask j) ↔ n ∈ (Icc 1 600).filter (fun t : ℕ ↦ t.primeFactors ⊆ pick j) :=
    by rw [e]; rfl
  simp only [sm, mem_filter, mem_range, h, true_and, mem_Icc, show n ≤ 600 by omega,
    and_true] at f
  exact f.trans (and_congr_left (fun _ ↦ by omega))

private def joint (a b : ℕ) :=
  mask a ||| mask b ||| mask (a + b)

private def enc (a b : ℕ) :=
  (a + b) * 4096 + joint a b

private def basic (a b : ℕ) :=
  decide (a ≤ b ∧ Nat.Coprime a b ∧ joint a b < 2048 ∧ pc (joint a b) ≤ 4)

private def accept (w H n : ℕ) :=
  decide (n / 4096 ≤ H) && sub (n % 4096) w

private def genRow (a : ℕ) :=
  (((List.range (601 - a)).filter (basic a)).map (enc a))

private theorem onePair (j : Fin 330) (H a b : ℕ) (ha : a < 301) (hb : b < 601 - a) :
    (accept (supportMask j) H (enc a b) && basic a b) = true ↔
      0 < a ∧
        a ≤ b ∧
          a + b ≤ H ∧
            Nat.Coprime a b ∧
              a.primeFactors ⊆ pick j ∧
                b.primeFactors ⊆ pick j ∧ (a + b).primeFactors ⊆ pick j := by
  have ac : a + b < 601 := by omega
  have joins :
    sub (joint a b) (supportMask j) = true ↔
      (0 < a ∧ a.primeFactors ⊆ pick j) ∧
        (0 < b ∧ b.primeFactors ⊆ pick j) ∧ (0 < a + b ∧ (a + b).primeFactors ⊆ pick j) := by
    simp only [joint, unionOK, individual j a (by omega), individual j b (by omega),
      individual j (a + b) ac, and_assoc]
  have splitE (small : joint a b < 4096) :
    accept (supportMask j) H (enc a b) = true ↔
      a + b ≤ H ∧ sub (joint a b) (supportMask j) = true := by
    have q : enc a b / 4096 = a + b := by unfold enc; omega
    have r : enc a b % 4096 = joint a b := by unfold enc; omega
    simp only [accept, q, r, Bool.and_eq_true_iff, decide_eq_true_eq]
  simp only [Bool.and_eq_true_iff, basic, decide_eq_true_eq]; constructor
  · rintro ⟨yes, ab, g, lo, _⟩; obtain ⟨bd, t⟩ := (splitE (by omega)).mp yes
    obtain ⟨⟨ap, sa⟩, ⟨_, sb⟩, ⟨_, sc⟩⟩ := joins.mp t; exact ⟨ap, ab, bd, g, sa, sb, sc⟩
  · rintro ⟨ap, ab, bound, g, sa, sb, sc⟩;
    have ok := joins.mpr ⟨⟨ap, sa⟩, ⟨by omega, sb⟩, by omega, sc⟩
    have z : tiny (joint a b) := reduced _ _ ok; have lo := z.1
    exact ⟨(splitE (by omega)).mpr ⟨bound, ok⟩, ab, g, z⟩

private theorem rowCount (j : Fin 330) (H a : ℕ) (ha : a < 301) :
    (genRow a).countP (accept (supportMask j) H) =
      ((range (601 - a)).filter
          (fun b ↦
            0 < a ∧
              a ≤ b ∧
                a + b ≤ H ∧
                  Nat.Coprime a b ∧
                    a.primeFactors ⊆ pick j ∧
                      b.primeFactors ⊆ pick j ∧ (a + b).primeFactors ⊆ pick j)).card := by
  let test := fun b : ℕ ↦
    decide
      (0 < a ∧
        a ≤ b ∧
          a + b ≤ H ∧
            Nat.Coprime a b ∧
              a.primeFactors ⊆ pick j ∧
                b.primeFactors ⊆ pick j ∧ (a + b).primeFactors ⊆ pick j)
  rw [genRow, List.countP_map, List.countP_filter];
  calc
    _ = (List.range (601 - a)).countP test := by
      apply List.countP_congr; intro b hb
      change _ = true ↔ decide _ = true; rw [decide_eq_true_iff];
      exact onePair j H a b ha (List.mem_range.mp hb)
    _ = _ := by
      rw [List.countP_eq_length_filter, ←
        List.toFinset_card_of_nodup (List.nodup_range.filter test), List.toFinset_filter,
        List.toFinset_range];
      simp only [test, decide_eq_true_eq]

private def dataRow : Array (List ℕ) :=
  #[[],
    [8193, 12291, 16387, 20485, 24583, 28683, 32777, 36867, 40967, 45077, 49171, 53283, 57385,
      61455, 65543, 69697, 73795, 77955, 82053, 86031, 90139, 94481, 98563, 102407, 106533,
      110627, 114699, 119305, 123399, 128007, 132097, 135187, 139347, 143437, 147471, 159907,
      163879, 184343, 188679, 200715, 204813, 208967, 213091, 225303, 229405, 233611, 238211,
      259083, 262155, 266277, 282947, 311431, 315545, 331783, 360979, 377129, 382211, 393351,
      405531, 409623, 475909, 479779, 495639, 513029, 516111, 557127, 589875, 594439, 626883,
      659725, 663819, 692267, 696421, 720925, 852259, 856241, 889867, 921615, 995347, 1016993,
      1048647, 1183811, 1188421, 1311253, 1327299, 1331239, 1405067, 1441843, 1478791,
      1605961, 2101379, 2167059, 2359559],
    [20487, 28685, 36875, 45075, 53297, 61479, 69703, 78017, 86155, 94475, 102661, 110599,
      119299, 128513, 136211, 208971, 495705, 700579, 1003535, 1405977, 1486995, 2168129],
    [28683, 32775, 40975, 45075, 53287, 57371, 65571, 69707, 77955, 81991, 90259, 94471,
      102423, 106787, 114703, 119331, 128011, 131587, 140355, 143375, 200971, 213035, 508947,
      524295, 1048851],
    [36871, 45081, 53283, 61463, 69729, 77959, 86091, 94593, 102415, 110851, 119301, 128003,
      135699, 144397, 200719, 331803, 348231, 495667, 512021, 1011875],
    [45079, 49167, 53285, 57359, 65557, 69703, 73767, 77965, 86031, 90197, 94471, 98439,
      110615, 114957, 119303, 128037, 131079, 139845, 148487, 200733, 221199, 282887, 331911,
      496149, 544909, 1016839, 1069575, 1404973, 2097191],
    [53291, 69715, 77987, 94531, 102535, 119555, 128007],
    [61455, 65547, 69709, 73755, 77963, 81965, 94473, 98379, 102415, 106665, 110607, 119321,
      128011, 131085, 139339, 147979, 156809, 159787, 262283, 360475, 524313, 552975, 692267,
      720953, 1024015, 1507721],
    [69699, 77969, 86059, 94471, 102469, 110723, 119307, 128257, 135191, 143375, 160803,
      233611, 512039, 544909, 692521, 1216595, 1437739],
    [77959, 81943, 90163, 94475, 102407, 106595, 114827, 119303, 128019, 131331, 139335,
      156291, 164871, 200719, 238091, 262167, 495643, 512519, 524363, 692263, 1048739,
      1441819, 1478803],
    [94501, 110663, 119429],
    [94483, 98355, 102429, 110611, 114777, 119315, 128021, 131099, 139601, 147479, 155795,
      164373, 200857, 307223, 377107, 524339, 557141, 995859, 1048605],
    [102439, 119363, 128131],
    [110635, 119329, 128035, 131233, 147747, 155813, 163879, 181297, 184359, 200747, 255017,
      262243, 315449, 331875, 495667, 512045, 524581, 1048611],
    [128073], [128007, 131143, 262159],
    [135251, 143501, 160035, 184839, 200731, 266285, 331815, 692323, 1544865, 2167171],
    [147651, 164165, 180307, 189249, 197699, 200777, 331843, 401483, 495729, 512071, 594501,
      692449, 2167105],
    [201739, 1478795],
    [180373, 188803, 197251, 205957, 209091, 262279, 278729, 332931, 409735, 589959, 602251,
      995467, 1126549, 1405067, 2097857],
    [201229], [], [200731],
    [196871, 201001, 205063, 213793, 222467, 225557, 295179, 332547, 357123, 426275, 495897,
      590099, 786723, 1144067, 1405197, 1479073, 1573251],
    [200719],
    [213031, 221703, 230413, 233607, 262183, 331791, 495639, 626759, 692263, 1507597], [],
    [229899, 239107, 311435, 372779, 512015, 622727, 635911, 802859, 2207771], [],
    [262669, 332323, 382467, 496401, 512519, 524819, 1114691, 2167557], [],
    [259083, 263187, 328717, 332807, 390277, 459787, 623761, 820261, 1049607, 1311813,
      1606793],
    [331787, 513031, 626771, 1126423, 1536015], [1183827], [], [], [], [], [], [], [495639],
    [], [], [], [512023, 692277], [], [1184067], [], [692275],
    [495643, 512141, 1048843, 1384553, 2367817], [], [], [], [], [1405003], [], [], [495763],
    [], [], [], [], [], [], [594439, 774159, 1183815, 1405963, 1478803, 1740997], [], [], [],
    [], [], [], [], [1478851], [], [], [], [], [], [], [], [],
    [692275, 856211, 1024039, 1048591, 1183843, 2167051], [], [], [], [], [],
    [1049123, 1405451], [], [], [], [], [], [], [], [], [], [], [], [], [1404943], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [995591], [], [], [], [], [],
    [1048599, 1544753, 1901081, 2097489], [], [], [], [1036565, 1507591, 1990791], [], [],
    [1184073, 1216563], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [1478819, 1740901, 2097193], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], []]

private def stored (a : ℕ) :=
  dataRow[a]!

private theorem row0 : ∀ l : Fin 10, genRow (0 + l.val) = stored (0 + l.val) := by
  decide +kernel

private theorem row1 : ∀ l : Fin 10, genRow (10 + l.val) = stored (10 + l.val) := by
  decide +kernel

private theorem row2 : ∀ l : Fin 10, genRow (20 + l.val) = stored (20 + l.val) := by
  decide +kernel

private theorem row3 : ∀ l : Fin 10, genRow (30 + l.val) = stored (30 + l.val) := by
  decide +kernel

private theorem row4 : ∀ l : Fin 10, genRow (40 + l.val) = stored (40 + l.val) := by
  decide +kernel

private theorem row5 : ∀ l : Fin 10, genRow (50 + l.val) = stored (50 + l.val) := by
  decide +kernel

private theorem row6 : ∀ l : Fin 10, genRow (60 + l.val) = stored (60 + l.val) := by
  decide +kernel

private theorem row7 : ∀ l : Fin 10, genRow (70 + l.val) = stored (70 + l.val) := by
  decide +kernel

private theorem row8 : ∀ l : Fin 10, genRow (80 + l.val) = stored (80 + l.val) := by
  decide +kernel

private theorem row9 : ∀ l : Fin 10, genRow (90 + l.val) = stored (90 + l.val) := by
  decide +kernel

private theorem row10 : ∀ l : Fin 10, genRow (100 + l.val) = stored (100 + l.val) := by
  decide +kernel

private theorem row11 : ∀ l : Fin 10, genRow (110 + l.val) = stored (110 + l.val) := by
  decide +kernel

private theorem row12 : ∀ l : Fin 10, genRow (120 + l.val) = stored (120 + l.val) := by
  decide +kernel

private theorem row13 : ∀ l : Fin 10, genRow (130 + l.val) = stored (130 + l.val) := by
  decide +kernel

private theorem row14 : ∀ l : Fin 10, genRow (140 + l.val) = stored (140 + l.val) := by
  decide +kernel

private theorem row15 : ∀ l : Fin 10, genRow (150 + l.val) = stored (150 + l.val) := by
  decide +kernel

private theorem row16 : ∀ l : Fin 10, genRow (160 + l.val) = stored (160 + l.val) := by
  decide +kernel

private theorem row17 : ∀ l : Fin 10, genRow (170 + l.val) = stored (170 + l.val) := by
  decide +kernel

private theorem row18 : ∀ l : Fin 10, genRow (180 + l.val) = stored (180 + l.val) := by
  decide +kernel

private theorem row19 : ∀ l : Fin 10, genRow (190 + l.val) = stored (190 + l.val) := by
  decide +kernel

private theorem row20 : ∀ l : Fin 10, genRow (200 + l.val) = stored (200 + l.val) := by
  decide +kernel

private theorem row21 : ∀ l : Fin 10, genRow (210 + l.val) = stored (210 + l.val) := by
  decide +kernel

private theorem row22 : ∀ l : Fin 10, genRow (220 + l.val) = stored (220 + l.val) := by
  decide +kernel

private theorem row23 : ∀ l : Fin 10, genRow (230 + l.val) = stored (230 + l.val) := by
  decide +kernel

private theorem row24 : ∀ l : Fin 10, genRow (240 + l.val) = stored (240 + l.val) := by
  decide +kernel

private theorem row25 : ∀ l : Fin 10, genRow (250 + l.val) = stored (250 + l.val) := by
  decide +kernel

private theorem row26 : ∀ l : Fin 10, genRow (260 + l.val) = stored (260 + l.val) := by
  decide +kernel

private theorem row27 : ∀ l : Fin 10, genRow (270 + l.val) = stored (270 + l.val) := by
  decide +kernel

private theorem row28 : ∀ l : Fin 10, genRow (280 + l.val) = stored (280 + l.val) := by
  decide +kernel

private theorem row29 : ∀ l : Fin 10, genRow (290 + l.val) = stored (290 + l.val) := by
  decide +kernel

private theorem rowsOK (a : ℕ) (h : a < 301) : genRow a = stored a := by
  by_cases t : a = 300
  · subst a; decide +kernel
  let b : Fin 30 := ⟨a / 10, by omega⟩; let l : Fin 10 := Fin.ofNat 10 a;
  have f : ∀ b : Fin 30, genRow (10 * b.val + l.val) = stored (10 * b.val + l.val) := by
    intro i; fin_cases i
    · exact row0 l
    · exact row1 l
    · exact row2 l
    · exact row3 l
    · exact row4 l
    · exact row5 l
    · exact row6 l
    · exact row7 l
    · exact row8 l
    · exact row9 l
    · exact row10 l
    · exact row11 l
    · exact row12 l
    · exact row13 l
    · exact row14 l
    · exact row15 l
    · exact row16 l
    · exact row17 l
    · exact row18 l
    · exact row19 l
    · exact row20 l
    · exact row21 l
    · exact row22 l
    · exact row23 l
    · exact row24 l
    · exact row25 l
    · exact row26 l
    · exact row27 l
    · exact row28 l
    · exact row29 l
  have ea : 10 * b.val + l.val = a := by change 10 * (a / 10) + a % 10 = a; omega
  exact ea ▸ f b

private def allData :=
  (List.range 301).flatMap stored

private def shortC (w H : ℕ) :=
  allData.countP (accept w H)

private theorem equalsC (j : Fin 330) (H : ℕ) : cnt (pick j) H = shortC (supportMask j) H := by
  unfold cnt shortC allData
  rw [List.countP_flatMap, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range];
  congr 1; apply List.map_congr_left; intro a ha; have h := List.mem_range.mp ha;
  change _ = (stored a).countP _; rw [← rowsOK _ h, rowCount _ _ _ h]

private def numbers : Array ℕ :=
  #[1005542442, 749902046, 698505308, 613554009, 613029783, 528074457, 511301142, 511297046,
    579204887, 528074325, 460166675, 493979089, 408773970, 357909776, 391992592, 443114512,
    374940752, 374670287, 323552206, 289731469, 272692109, 357901389, 340587406, 306774926,
    272687948, 221561612, 323548044, 272421707, 221557450, 221561611, 255116044, 221299467,
    204255946, 204522250, 221561610, 187478729, 272691979, 255382282, 187478731, 204522057,
    204513865, 170435209, 187478664, 170435079, 153391559, 153387463, 153387462, 153387398,
    136348038, 170168839, 136348167, 136348102, 119304646, 153391558, 119038342, 119038342,
    136343942, 119300421, 85217605, 85217605, 119304581, 101994756, 102261061, 102261061,
    153125253, 136348038, 119304581, 119304517, 119038277, 102256900, 136077702, 101994821,
    136081797, 101994821, 101994820, 102261125, 152850757, 85217605, 102261126, 85213444,
    51130563, 85213444, 68174084, 85217605, 85217605, 85217540, 85213444, 51130563, 68169923,
    68174084, 68174084, 101728516, 34087042, 51130563, 68174084, 34087042, 68174019, 51130498,
    68174084, 51130563, 102261061, 67907779, 68174084, 68174084, 68169923, 68169923, 68169923,
    51130562, 51130563, 68174084, 84951300, 67907779, 68174084, 67907779, 101728516, 68174084,
    34087042, 68174084, 51130563, 68174084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def valC (j : Fin 330) (i : Fin 5) :=
  (numbers[j.val]! >>> (6 * i.val)) % 64

private def check (j : Fin 330) : Prop :=
  (∀ i : Fin 5, shortC (supportMask j) (heights i) = valC j i) ∧
    ∀ i : Fin 5, classOK (pick j) (valC j i) i

private theorem ck0 : ∀ l : Fin 10, check (Fin.ofNat 330 (0 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck1 : ∀ l : Fin 10, check (Fin.ofNat 330 (10 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck2 : ∀ l : Fin 10, check (Fin.ofNat 330 (20 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck3 : ∀ l : Fin 10, check (Fin.ofNat 330 (30 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck4 : ∀ l : Fin 10, check (Fin.ofNat 330 (40 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck5 : ∀ l : Fin 10, check (Fin.ofNat 330 (50 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck6 : ∀ l : Fin 10, check (Fin.ofNat 330 (60 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck7 : ∀ l : Fin 10, check (Fin.ofNat 330 (70 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck8 : ∀ l : Fin 10, check (Fin.ofNat 330 (80 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck9 : ∀ l : Fin 10, check (Fin.ofNat 330 (90 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck10 : ∀ l : Fin 10, check (Fin.ofNat 330 (100 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck11 : ∀ l : Fin 10, check (Fin.ofNat 330 (110 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck12 : ∀ l : Fin 10, check (Fin.ofNat 330 (120 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck13 : ∀ l : Fin 10, check (Fin.ofNat 330 (130 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck14 : ∀ l : Fin 10, check (Fin.ofNat 330 (140 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck15 : ∀ l : Fin 10, check (Fin.ofNat 330 (150 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck16 : ∀ l : Fin 10, check (Fin.ofNat 330 (160 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck17 : ∀ l : Fin 10, check (Fin.ofNat 330 (170 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck18 : ∀ l : Fin 10, check (Fin.ofNat 330 (180 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck19 : ∀ l : Fin 10, check (Fin.ofNat 330 (190 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck20 : ∀ l : Fin 10, check (Fin.ofNat 330 (200 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck21 : ∀ l : Fin 10, check (Fin.ofNat 330 (210 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck22 : ∀ l : Fin 10, check (Fin.ofNat 330 (220 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck23 : ∀ l : Fin 10, check (Fin.ofNat 330 (230 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck24 : ∀ l : Fin 10, check (Fin.ofNat 330 (240 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck25 : ∀ l : Fin 10, check (Fin.ofNat 330 (250 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck26 : ∀ l : Fin 10, check (Fin.ofNat 330 (260 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck27 : ∀ l : Fin 10, check (Fin.ofNat 330 (270 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck28 : ∀ l : Fin 10, check (Fin.ofNat 330 (280 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck29 : ∀ l : Fin 10, check (Fin.ofNat 330 (290 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck30 : ∀ l : Fin 10, check (Fin.ofNat 330 (300 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck31 : ∀ l : Fin 10, check (Fin.ofNat 330 (310 + l.val)) := by
  unfold check
  decide +kernel

private theorem ck32 : ∀ l : Fin 10, check (Fin.ofNat 330 (320 + l.val)) := by
  unfold check
  decide +kernel

private theorem info (j : Fin 330) : check j := by
  let b : Fin 33 := ⟨j.val / 10, by omega⟩; let k : Fin 10 := Fin.ofNat 10 j.val;
  have f : ∀ b : Fin 33, check (Fin.ofNat 330 (10 * b.val + k.val)) := by
    intro i; fin_cases i
    · exact ck0 k
    · exact ck1 k
    · exact ck2 k
    · exact ck3 k
    · exact ck4 k
    · exact ck5 k
    · exact ck6 k
    · exact ck7 k
    · exact ck8 k
    · exact ck9 k
    · exact ck10 k
    · exact ck11 k
    · exact ck12 k
    · exact ck13 k
    · exact ck14 k
    · exact ck15 k
    · exact ck16 k
    · exact ck17 k
    · exact ck18 k
    · exact ck19 k
    · exact ck20 k
    · exact ck21 k
    · exact ck22 k
    · exact ck23 k
    · exact ck24 k
    · exact ck25 k
    · exact ck26 k
    · exact ck27 k
    · exact ck28 k
    · exact ck29 k
    · exact ck30 k
    · exact ck31 k
    · exact ck32 k
  have e : Fin.ofNat 330 (10 * b.val + k.val) = j := by
    apply Fin.ext
    change (10 * (j.val / 10) + j.val % 10) % 330 = j.val; omega
  exact e ▸ f b

/-- **Extremal four-prime supports for primitive unit equations through height 600**

Let $S$ contain four of the eleven primes at most 31. For $H=50,100,200,400,600$, count
$1\le a\le b$ with $a+b\le H$, $\gcd(a,b)=1$, and every prime factor of $ab(a+b)$ in $S$.
The unique maximizing support is $\{2,3,5,7\}$, with counts $42,48,53,59,59$. Among the
other supports the unique maximizer is $\{2,3,5,11\}$, with $30,35,41,44,44$.
If three is excluded, the maxima are $11,12,15,16,16$. The optimal sets then consist of
$2,5,7$ and one further prime: $11$ or $17$ at height 50; $11$ or $13$ at height 100;
only $11$ at the other three heights. This compares all 330 possible supports.

Source: K. Soundararajan,
[*Transcendental Number Theory*](https://math.stanford.edu/~ksound/TransNotes.pdf#page=43),
Stanford Math 249A (Fall 2010), notes by I. Petrow dated September 19, 2011, §11, p. 43,
Conjecture 3 and Example 1 on the choice of the prime set.
The finite-height counts and maximizing supports are derived here. -/
public theorem
  extremal_four_prime_supports_for_primitive_unit_equations_through_height_six_hundred :
    let pool : Finset ℕ := ({ 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31 } : Finset ℕ)
    let heights : Fin 5 → ℕ := ![50, 100, 200, 400, 600]
    let cnt (S : Finset ℕ) (H : ℕ) : ℕ :=
      ∑ a ∈ range 301,
        ((range (601 - a)).filter
            (fun b ↦
              0 < a ∧
                a ≤ b ∧
                  a + b ≤ H ∧
                    Nat.Coprime a b ∧
                      a.primeFactors ⊆ S ∧
                        b.primeFactors ⊆ S ∧ (a + b).primeFactors ⊆ S)).card
    let first : Finset ℕ := ({ 2, 3, 5, 7 } : Finset ℕ)
    let second : Finset ℕ := ({ 2, 3, 5, 11 } : Finset ℕ)
    let peak : Fin 5 → ℕ := ![42, 48, 53, 59, 59]
    let runner : Fin 5 → ℕ := ![30, 35, 41, 44, 44]
    let skip : Fin 5 → ℕ := ![11, 12, 15, 16, 16]
    let allowed : Fin 5 → Finset ℕ :=
      ![({ 11, 17 } : Finset ℕ), ({ 11, 13 } : Finset ℕ), ({ 11 } : Finset ℕ),
        ({ 11 } : Finset ℕ), ({ 11 } : Finset ℕ)]
    (∀ p : ℕ, p ∈ pool ↔ Nat.Prime p ∧ p ≤ 31) ∧
      (∀ S : Finset ℕ,
          S ⊆ pool →
            S.card = 4 →
              ∀ i : Fin 5,
                (cnt S (heights i) ≤ peak i ∧ (cnt S (heights i) = peak i ↔ S = first)) ∧
                  (S ≠ first →
                      cnt S (heights i) ≤ runner i ∧
                        (cnt S (heights i) = runner i ↔ S = second)) ∧
                    (3 ∉ S →
                      cnt S (heights i) ≤ skip i ∧
                        (cnt S (heights i) = skip i ↔ ∃ p ∈ allowed i, S = { 2, 5, 7, p }))) ∧
        pool.card = 11 ∧ (pool.powersetCard 4).card = 330 := by
  intro pool heights cnt first second peak runner skip allowed
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro p; by_cases h : p ≤ 31
    · exact
        (by decide +kernel :
            ∀ n : Fin 32, n.val ∈ MetaMathlibExt.pool ↔ Nat.Prime n.val ∧ n.val ≤ 31)
          ⟨p, by omega⟩
    · have z : ∀ n ∈ MetaMathlibExt.pool, n ≤ 31 := by decide +kernel
      exact ⟨fun a ↦ False.elim (h (z _ a)), fun a ↦ False.elim (h a.2)⟩
  · intro S sub hs i;
    have mem : S ∈ MetaMathlibExt.pool.powersetCard 4 := mem_powersetCard.mpr ⟨sub, hs⟩;
    rw [← cover] at mem; obtain ⟨j, _, rfl⟩ := mem_image.mp mem; have h := info j;
    change classOK (pick j) (MetaMathlibExt.cnt (pick j) (MetaMathlibExt.heights i)) i;
    rw [equalsC, h.1 i]; exact h.2 i

end MetaMathlibExt
