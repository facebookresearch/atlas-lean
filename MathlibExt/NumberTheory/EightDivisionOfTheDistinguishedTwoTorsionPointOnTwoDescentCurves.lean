/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Finite eighth-division fibers on two descent curves
-/
namespace DescentCurveEightDivision
open WeierstrassCurve WeierstrassCurve.Affine Finset
private abbrev I :=
  Fin 166

private def ps0 : Array ℕ :=
  #[4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42]

private def ps1 : Array ℕ :=
  #[46, 52, 58, 60, 66, 70, 72, 78, 82, 88, 96, 100]

private def ps2 : Array ℕ :=
  #[102, 106, 108, 112, 126, 130, 136, 138, 148, 150, 156, 162]

private def ps3 : Array ℕ :=
  #[166, 172, 178, 180, 190, 192, 196, 198, 210, 222, 226, 228]

private def ps4 : Array ℕ :=
  #[232, 238, 240, 250, 256, 262, 268, 270, 276, 280, 282, 292]

private def ps5 : Array ℕ :=
  #[306, 310, 312, 316, 330, 336, 346, 348, 352, 358, 366, 372]

private def ps6 : Array ℕ :=
  #[378, 382, 388, 396, 400, 408, 418, 420, 430, 432, 438, 442]

private def ps7 : Array ℕ :=
  #[448, 456, 460, 462, 466, 478, 486, 490, 498, 502, 508, 520]

private def ps8 : Array ℕ :=
  #[522, 540, 546, 556, 562, 568, 570, 576, 586, 592, 598, 600]

private def ps9 : Array ℕ :=
  #[606, 612, 616, 618, 630, 640, 642, 646, 652, 658, 660, 672]

private def ps10 : Array ℕ :=
  #[676, 682, 690, 700, 708, 718, 726, 732, 738, 742, 750, 756]

private def ps11 : Array ℕ :=
  #[760, 768, 772, 786, 796, 808, 810, 820, 822, 826, 828, 838]

private def ps12 : Array ℕ :=
  #[852, 856, 858, 862, 876, 880, 882, 886, 906, 910, 918, 928]

private def ps13 : Array ℕ :=
  #[936, 940, 946, 952, 966, 970, 976, 982, 990, 996]

private def ps : Array (Array ℕ) :=
  #[ps0, ps1, ps2, ps3, ps4, ps5, ps6, ps7, ps8, ps9, ps10, ps11, ps12, ps13]

private def p (i : I) : ℕ :=
  ((ps.getD (i.val / 12) #[]).getD (i.val % 12) 4) + 1

private lemma prime0 : (p 0).Prime :=
  (by decide +kernel : Nat.Prime 5)

private lemma prime1 : (p 1).Prime :=
  (by decide +kernel : Nat.Prime 7)

private lemma prime2 : (p 2).Prime :=
  (by decide +kernel : Nat.Prime 11)

private lemma prime3 : (p 3).Prime :=
  (by decide +kernel : Nat.Prime 13)

private lemma prime4 : (p 4).Prime :=
  (by decide +kernel : Nat.Prime 17)

private lemma prime5 : (p 5).Prime :=
  (by decide +kernel : Nat.Prime 19)

private lemma prime6 : (p 6).Prime :=
  (by decide +kernel : Nat.Prime 23)

private lemma prime7 : (p 7).Prime :=
  (by decide +kernel : Nat.Prime 29)

private lemma prime8 : (p 8).Prime :=
  (by decide +kernel : Nat.Prime 31)

private lemma prime9 : (p 9).Prime :=
  (by decide +kernel : Nat.Prime 37)

private lemma prime10 : (p 10).Prime :=
  (by decide +kernel : Nat.Prime 41)

private lemma prime11 : (p 11).Prime :=
  (by decide +kernel : Nat.Prime 43)

private lemma prime12 : (p 12).Prime :=
  (by decide +kernel : Nat.Prime 47)

private lemma prime13 : (p 13).Prime :=
  (by decide +kernel : Nat.Prime 53)

private lemma prime14 : (p 14).Prime :=
  (by decide +kernel : Nat.Prime 59)

private lemma prime15 : (p 15).Prime :=
  (by decide +kernel : Nat.Prime 61)

private lemma prime16 : (p 16).Prime :=
  (by decide +kernel : Nat.Prime 67)

private lemma prime17 : (p 17).Prime :=
  (by decide +kernel : Nat.Prime 71)

private lemma prime18 : (p 18).Prime :=
  (by decide +kernel : Nat.Prime 73)

private lemma prime19 : (p 19).Prime :=
  (by decide +kernel : Nat.Prime 79)

private lemma prime20 : (p 20).Prime :=
  (by decide +kernel : Nat.Prime 83)

private lemma prime21 : (p 21).Prime :=
  (by decide +kernel : Nat.Prime 89)

private lemma prime22 : (p 22).Prime :=
  (by decide +kernel : Nat.Prime 97)

private lemma prime23 : (p 23).Prime :=
  (by decide +kernel : Nat.Prime 101)

private lemma prime24 : (p 24).Prime :=
  (by decide +kernel : Nat.Prime 103)

private lemma prime25 : (p 25).Prime :=
  (by decide +kernel : Nat.Prime 107)

private lemma prime26 : (p 26).Prime :=
  (by decide +kernel : Nat.Prime 109)

private lemma prime27 : (p 27).Prime :=
  (by decide +kernel : Nat.Prime 113)

private lemma prime28 : (p 28).Prime :=
  (by decide +kernel : Nat.Prime 127)

private lemma prime29 : (p 29).Prime :=
  (by decide +kernel : Nat.Prime 131)

private lemma prime30 : (p 30).Prime :=
  (by decide +kernel : Nat.Prime 137)

private lemma prime31 : (p 31).Prime :=
  (by decide +kernel : Nat.Prime 139)

private lemma prime32 : (p 32).Prime :=
  (by decide +kernel : Nat.Prime 149)

private lemma prime33 : (p 33).Prime :=
  (by decide +kernel : Nat.Prime 151)

private lemma prime34 : (p 34).Prime :=
  (by decide +kernel : Nat.Prime 157)

private lemma prime35 : (p 35).Prime :=
  (by decide +kernel : Nat.Prime 163)

private lemma prime36 : (p 36).Prime :=
  (by decide +kernel : Nat.Prime 167)

private lemma prime37 : (p 37).Prime :=
  (by decide +kernel : Nat.Prime 173)

private lemma prime38 : (p 38).Prime :=
  (by decide +kernel : Nat.Prime 179)

private lemma prime39 : (p 39).Prime :=
  (by decide +kernel : Nat.Prime 181)

private lemma prime40 : (p 40).Prime :=
  (by decide +kernel : Nat.Prime 191)

private lemma prime41 : (p 41).Prime :=
  (by decide +kernel : Nat.Prime 193)

private lemma prime42 : (p 42).Prime :=
  (by decide +kernel : Nat.Prime 197)

private lemma prime43 : (p 43).Prime :=
  (by decide +kernel : Nat.Prime 199)

private lemma prime44 : (p 44).Prime :=
  (by decide +kernel : Nat.Prime 211)

private lemma prime45 : (p 45).Prime :=
  (by decide +kernel : Nat.Prime 223)

private lemma prime46 : (p 46).Prime :=
  (by decide +kernel : Nat.Prime 227)

private lemma prime47 : (p 47).Prime :=
  (by decide +kernel : Nat.Prime 229)

private lemma prime48 : (p 48).Prime :=
  (by decide +kernel : Nat.Prime 233)

private lemma prime49 : (p 49).Prime :=
  (by decide +kernel : Nat.Prime 239)

private lemma prime50 : (p 50).Prime :=
  (by decide +kernel : Nat.Prime 241)

private lemma prime51 : (p 51).Prime :=
  (by decide +kernel : Nat.Prime 251)

private lemma prime52 : (p 52).Prime :=
  (by decide +kernel : Nat.Prime 257)

private lemma prime53 : (p 53).Prime :=
  (by decide +kernel : Nat.Prime 263)

private lemma prime54 : (p 54).Prime :=
  (by decide +kernel : Nat.Prime 269)

private lemma prime55 : (p 55).Prime :=
  (by decide +kernel : Nat.Prime 271)

private lemma prime56 : (p 56).Prime :=
  (by decide +kernel : Nat.Prime 277)

private lemma prime57 : (p 57).Prime :=
  (by decide +kernel : Nat.Prime 281)

private lemma prime58 : (p 58).Prime :=
  (by decide +kernel : Nat.Prime 283)

private lemma prime59 : (p 59).Prime :=
  (by decide +kernel : Nat.Prime 293)

private lemma prime60 : (p 60).Prime :=
  (by decide +kernel : Nat.Prime 307)

private lemma prime61 : (p 61).Prime :=
  (by decide +kernel : Nat.Prime 311)

private lemma prime62 : (p 62).Prime :=
  (by decide +kernel : Nat.Prime 313)

private lemma prime63 : (p 63).Prime :=
  (by decide +kernel : Nat.Prime 317)

private lemma prime64 : (p 64).Prime :=
  (by decide +kernel : Nat.Prime 331)

private lemma prime65 : (p 65).Prime :=
  (by decide +kernel : Nat.Prime 337)

private lemma prime66 : (p 66).Prime :=
  (by decide +kernel : Nat.Prime 347)

private lemma prime67 : (p 67).Prime :=
  (by decide +kernel : Nat.Prime 349)

private lemma prime68 : (p 68).Prime :=
  (by decide +kernel : Nat.Prime 353)

private lemma prime69 : (p 69).Prime :=
  (by decide +kernel : Nat.Prime 359)

private lemma prime70 : (p 70).Prime :=
  (by decide +kernel : Nat.Prime 367)

private lemma prime71 : (p 71).Prime :=
  (by decide +kernel : Nat.Prime 373)

private lemma prime72 : (p 72).Prime :=
  (by decide +kernel : Nat.Prime 379)

private lemma prime73 : (p 73).Prime :=
  (by decide +kernel : Nat.Prime 383)

private lemma prime74 : (p 74).Prime :=
  (by decide +kernel : Nat.Prime 389)

private lemma prime75 : (p 75).Prime :=
  (by decide +kernel : Nat.Prime 397)

private lemma prime76 : (p 76).Prime :=
  (by decide +kernel : Nat.Prime 401)

private lemma prime77 : (p 77).Prime :=
  (by decide +kernel : Nat.Prime 409)

private lemma prime78 : (p 78).Prime :=
  (by decide +kernel : Nat.Prime 419)

private lemma prime79 : (p 79).Prime :=
  (by decide +kernel : Nat.Prime 421)

private lemma prime80 : (p 80).Prime :=
  (by decide +kernel : Nat.Prime 431)

private lemma prime81 : (p 81).Prime :=
  (by decide +kernel : Nat.Prime 433)

private lemma prime82 : (p 82).Prime :=
  (by decide +kernel : Nat.Prime 439)

private lemma prime83 : (p 83).Prime :=
  (by decide +kernel : Nat.Prime 443)

private lemma prime84 : (p 84).Prime :=
  (by decide +kernel : Nat.Prime 449)

private lemma prime85 : (p 85).Prime :=
  (by decide +kernel : Nat.Prime 457)

private lemma prime86 : (p 86).Prime :=
  (by decide +kernel : Nat.Prime 461)

private lemma prime87 : (p 87).Prime :=
  (by decide +kernel : Nat.Prime 463)

private lemma prime88 : (p 88).Prime :=
  (by decide +kernel : Nat.Prime 467)

private lemma prime89 : (p 89).Prime :=
  (by decide +kernel : Nat.Prime 479)

private lemma prime90 : (p 90).Prime :=
  (by decide +kernel : Nat.Prime 487)

private lemma prime91 : (p 91).Prime :=
  (by decide +kernel : Nat.Prime 491)

private lemma prime92 : (p 92).Prime :=
  (by decide +kernel : Nat.Prime 499)

private lemma prime93 : (p 93).Prime :=
  (by decide +kernel : Nat.Prime 503)

private lemma prime94 : (p 94).Prime :=
  (by decide +kernel : Nat.Prime 509)

private lemma prime95 : (p 95).Prime :=
  (by decide +kernel : Nat.Prime 521)

private lemma prime96 : (p 96).Prime :=
  (by decide +kernel : Nat.Prime 523)

private lemma prime97 : (p 97).Prime :=
  (by decide +kernel : Nat.Prime 541)

private lemma prime98 : (p 98).Prime :=
  (by decide +kernel : Nat.Prime 547)

private lemma prime99 : (p 99).Prime :=
  (by decide +kernel : Nat.Prime 557)

private lemma prime100 : (p 100).Prime :=
  (by decide +kernel : Nat.Prime 563)

private lemma prime101 : (p 101).Prime :=
  (by decide +kernel : Nat.Prime 569)

private lemma prime102 : (p 102).Prime :=
  (by decide +kernel : Nat.Prime 571)

private lemma prime103 : (p 103).Prime :=
  (by decide +kernel : Nat.Prime 577)

private lemma prime104 : (p 104).Prime :=
  (by decide +kernel : Nat.Prime 587)

private lemma prime105 : (p 105).Prime :=
  (by decide +kernel : Nat.Prime 593)

private lemma prime106 : (p 106).Prime :=
  (by decide +kernel : Nat.Prime 599)

private lemma prime107 : (p 107).Prime :=
  (by decide +kernel : Nat.Prime 601)

private lemma prime108 : (p 108).Prime :=
  (by decide +kernel : Nat.Prime 607)

private lemma prime109 : (p 109).Prime :=
  (by decide +kernel : Nat.Prime 613)

private lemma prime110 : (p 110).Prime :=
  (by decide +kernel : Nat.Prime 617)

private lemma prime111 : (p 111).Prime :=
  (by decide +kernel : Nat.Prime 619)

private lemma prime112 : (p 112).Prime :=
  (by decide +kernel : Nat.Prime 631)

private lemma prime113 : (p 113).Prime :=
  (by decide +kernel : Nat.Prime 641)

private lemma prime114 : (p 114).Prime :=
  (by decide +kernel : Nat.Prime 643)

private lemma prime115 : (p 115).Prime :=
  (by decide +kernel : Nat.Prime 647)

private lemma prime116 : (p 116).Prime :=
  (by decide +kernel : Nat.Prime 653)

private lemma prime117 : (p 117).Prime :=
  (by decide +kernel : Nat.Prime 659)

private lemma prime118 : (p 118).Prime :=
  (by decide +kernel : Nat.Prime 661)

private lemma prime119 : (p 119).Prime :=
  (by decide +kernel : Nat.Prime 673)

private lemma prime120 : (p 120).Prime :=
  (by decide +kernel : Nat.Prime 677)

private lemma prime121 : (p 121).Prime :=
  (by decide +kernel : Nat.Prime 683)

private lemma prime122 : (p 122).Prime :=
  (by decide +kernel : Nat.Prime 691)

private lemma prime123 : (p 123).Prime :=
  (by decide +kernel : Nat.Prime 701)

private lemma prime124 : (p 124).Prime :=
  (by decide +kernel : Nat.Prime 709)

private lemma prime125 : (p 125).Prime :=
  (by decide +kernel : Nat.Prime 719)

private lemma prime126 : (p 126).Prime :=
  (by decide +kernel : Nat.Prime 727)

private lemma prime127 : (p 127).Prime :=
  (by decide +kernel : Nat.Prime 733)

private lemma prime128 : (p 128).Prime :=
  (by decide +kernel : Nat.Prime 739)

private lemma prime129 : (p 129).Prime :=
  (by decide +kernel : Nat.Prime 743)

private lemma prime130 : (p 130).Prime :=
  (by decide +kernel : Nat.Prime 751)

private lemma prime131 : (p 131).Prime :=
  (by decide +kernel : Nat.Prime 757)

private lemma prime132 : (p 132).Prime :=
  (by decide +kernel : Nat.Prime 761)

private lemma prime133 : (p 133).Prime :=
  (by decide +kernel : Nat.Prime 769)

private lemma prime134 : (p 134).Prime :=
  (by decide +kernel : Nat.Prime 773)

private lemma prime135 : (p 135).Prime :=
  (by decide +kernel : Nat.Prime 787)

private lemma prime136 : (p 136).Prime :=
  (by decide +kernel : Nat.Prime 797)

private lemma prime137 : (p 137).Prime :=
  (by decide +kernel : Nat.Prime 809)

private lemma prime138 : (p 138).Prime :=
  (by decide +kernel : Nat.Prime 811)

private lemma prime139 : (p 139).Prime :=
  (by decide +kernel : Nat.Prime 821)

private lemma prime140 : (p 140).Prime :=
  (by decide +kernel : Nat.Prime 823)

private lemma prime141 : (p 141).Prime :=
  (by decide +kernel : Nat.Prime 827)

private lemma prime142 : (p 142).Prime :=
  (by decide +kernel : Nat.Prime 829)

private lemma prime143 : (p 143).Prime :=
  (by decide +kernel : Nat.Prime 839)

private lemma prime144 : (p 144).Prime :=
  (by decide +kernel : Nat.Prime 853)

private lemma prime145 : (p 145).Prime :=
  (by decide +kernel : Nat.Prime 857)

private lemma prime146 : (p 146).Prime :=
  (by decide +kernel : Nat.Prime 859)

private lemma prime147 : (p 147).Prime :=
  (by decide +kernel : Nat.Prime 863)

private lemma prime148 : (p 148).Prime :=
  (by decide +kernel : Nat.Prime 877)

private lemma prime149 : (p 149).Prime :=
  (by decide +kernel : Nat.Prime 881)

private lemma prime150 : (p 150).Prime :=
  (by decide +kernel : Nat.Prime 883)

private lemma prime151 : (p 151).Prime :=
  (by decide +kernel : Nat.Prime 887)

private lemma prime152 : (p 152).Prime :=
  (by decide +kernel : Nat.Prime 907)

private lemma prime153 : (p 153).Prime :=
  (by decide +kernel : Nat.Prime 911)

private lemma prime154 : (p 154).Prime :=
  (by decide +kernel : Nat.Prime 919)

private lemma prime155 : (p 155).Prime :=
  (by decide +kernel : Nat.Prime 929)

private lemma prime156 : (p 156).Prime :=
  (by decide +kernel : Nat.Prime 937)

private lemma prime157 : (p 157).Prime :=
  (by decide +kernel : Nat.Prime 941)

private lemma prime158 : (p 158).Prime :=
  (by decide +kernel : Nat.Prime 947)

private lemma prime159 : (p 159).Prime :=
  (by decide +kernel : Nat.Prime 953)

private lemma prime160 : (p 160).Prime :=
  (by decide +kernel : Nat.Prime 967)

private lemma prime161 : (p 161).Prime :=
  (by decide +kernel : Nat.Prime 971)

private lemma prime162 : (p 162).Prime :=
  (by decide +kernel : Nat.Prime 977)

private lemma prime163 : (p 163).Prime :=
  (by decide +kernel : Nat.Prime 983)

private lemma prime164 : (p 164).Prime :=
  (by decide +kernel : Nat.Prime 991)

private lemma prime165 : (p 165).Prime :=
  (by decide +kernel : Nat.Prime 997)

private lemma primes (i : I) : (p i).Prime := by
  fin_cases i
  · exact prime0
  · exact prime1
  · exact prime2
  · exact prime3
  · exact prime4
  · exact prime5
  · exact prime6
  · exact prime7
  · exact prime8
  · exact prime9
  · exact prime10
  · exact prime11
  · exact prime12
  · exact prime13
  · exact prime14
  · exact prime15
  · exact prime16
  · exact prime17
  · exact prime18
  · exact prime19
  · exact prime20
  · exact prime21
  · exact prime22
  · exact prime23
  · exact prime24
  · exact prime25
  · exact prime26
  · exact prime27
  · exact prime28
  · exact prime29
  · exact prime30
  · exact prime31
  · exact prime32
  · exact prime33
  · exact prime34
  · exact prime35
  · exact prime36
  · exact prime37
  · exact prime38
  · exact prime39
  · exact prime40
  · exact prime41
  · exact prime42
  · exact prime43
  · exact prime44
  · exact prime45
  · exact prime46
  · exact prime47
  · exact prime48
  · exact prime49
  · exact prime50
  · exact prime51
  · exact prime52
  · exact prime53
  · exact prime54
  · exact prime55
  · exact prime56
  · exact prime57
  · exact prime58
  · exact prime59
  · exact prime60
  · exact prime61
  · exact prime62
  · exact prime63
  · exact prime64
  · exact prime65
  · exact prime66
  · exact prime67
  · exact prime68
  · exact prime69
  · exact prime70
  · exact prime71
  · exact prime72
  · exact prime73
  · exact prime74
  · exact prime75
  · exact prime76
  · exact prime77
  · exact prime78
  · exact prime79
  · exact prime80
  · exact prime81
  · exact prime82
  · exact prime83
  · exact prime84
  · exact prime85
  · exact prime86
  · exact prime87
  · exact prime88
  · exact prime89
  · exact prime90
  · exact prime91
  · exact prime92
  · exact prime93
  · exact prime94
  · exact prime95
  · exact prime96
  · exact prime97
  · exact prime98
  · exact prime99
  · exact prime100
  · exact prime101
  · exact prime102
  · exact prime103
  · exact prime104
  · exact prime105
  · exact prime106
  · exact prime107
  · exact prime108
  · exact prime109
  · exact prime110
  · exact prime111
  · exact prime112
  · exact prime113
  · exact prime114
  · exact prime115
  · exact prime116
  · exact prime117
  · exact prime118
  · exact prime119
  · exact prime120
  · exact prime121
  · exact prime122
  · exact prime123
  · exact prime124
  · exact prime125
  · exact prime126
  · exact prime127
  · exact prime128
  · exact prime129
  · exact prime130
  · exact prime131
  · exact prime132
  · exact prime133
  · exact prime134
  · exact prime135
  · exact prime136
  · exact prime137
  · exact prime138
  · exact prime139
  · exact prime140
  · exact prime141
  · exact prime142
  · exact prime143
  · exact prime144
  · exact prime145
  · exact prime146
  · exact prime147
  · exact prime148
  · exact prime149
  · exact prime150
  · exact prime151
  · exact prime152
  · exact prime153
  · exact prime154
  · exact prime155
  · exact prime156
  · exact prime157
  · exact prime158
  · exact prime159
  · exact prime160
  · exact prime161
  · exact prime162
  · exact prime163
  · exact prime164
  · exact prime165

private instance instDivisionPrime (i : I) : Fact (p i).Prime :=
  ⟨primes i⟩

private abbrev K (i : I) :=
  ZMod (p i)

private def abc {R : Type*} [CommRing R] (t x : R) : R :=
  x * (x * x - 12 * t * x - 12 * t * t)

private def curve {R : Type*} [CommRing R] (t : R) : WeierstrassCurve.Affine R :=
  ⟨0, -12 * t, 0, -12 * t ^ 2, 0⟩

private def ht {R : Type*} [CommRing R] (t : R) (u : R × R) : R × R :=
  let a := u.1
  let b := u.2
  ((a * a + 12 * t * t * b * b) ^ 2,
    4 * a * b * (a * a - 12 * t * a * b - 12 * t * t * b * b))

private def test {R : Type*} [CommRing R] (t x : R) : Prop :=
  let w := ht t (ht t (x, 1))
  w.1 * w.1 + 12 * t * t * w.2 * w.2 = 0

private instance instDivisionTest {R : Type*} [CommRing R] [DecidableEq R] (t x : R) :
    Decidable (test t x) := by unfold test; infer_instance

private def Xs (i : I) : Finset ℕ :=
  (#[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [3, 4, 8, 9, 16, 23, 25, 27, 32, 35, 50, 54, 55, 64, 69, 70], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [],
          [7, 13, 19, 46, 51, 57, 65, 71, 92, 93, 99, 105, 115, 117, 126, 127, 130, 136,
            137, 139, 152, 165, 178, 185, 189, 195, 202, 203, 210, 215, 224, 234],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [],
          [9, 46, 49, 64, 131, 133, 135, 142, 150, 202, 209, 249, 270, 281, 309, 332], [],
          [], [], [], [], [], [],
          [38, 51, 84, 127, 141, 144, 155, 192, 224, 239, 241, 243, 257, 260, 261, 403],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [],
          [102, 105, 193, 212, 249, 285, 342, 362, 369, 412, 426, 474, 548, 563, 566,
            567],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [],
          [5, 18, 41, 48, 49, 54, 57, 91, 131, 141, 154, 162, 192, 196, 199, 243, 319,
            340, 427, 445, 459, 462, 490, 512, 612, 655, 684, 687, 693, 709, 742, 749],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], []].getD
      i.val []).toFinset

private def listData (i : I) (b : Bool) : List (ℕ × ℕ) :=
  if b then
    (#[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [],
          [(83, 40), (83, 561), (123, 99), (123, 502), (137, 115), (137, 486), (204, 21),
            (204, 580), (210, 17), (210, 584), (223, 271), (223, 330), (251, 236),
            (251, 365), (347, 76), (347, 525), (386, 166), (386, 435), (424, 79),
            (424, 522), (495, 107), (495, 494), (498, 93), (498, 508), (525, 115),
            (525, 486), (531, 11), (531, 590), (533, 58), (533, 543), (570, 39),
            (570, 562)],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [],
          [(10, 71), (10, 698), (36, 130), (36, 639), (82, 370), (82, 399), (85, 336),
            (85, 433), (96, 284), (96, 485), (98, 104), (98, 665), (108, 134), (108, 635),
            (114, 47), (114, 722), (121, 259), (121, 510), (149, 212), (149, 557),
            (155, 266), (155, 503), (182, 363), (182, 406), (211, 180), (211, 589),
            (255, 280), (255, 489), (262, 187), (262, 582), (282, 46), (282, 723),
            (308, 182), (308, 587), (324, 168), (324, 601), (384, 367), (384, 402),
            (392, 109), (392, 660), (398, 42), (398, 727), (455, 52), (455, 717),
            (486, 214), (486, 555), (541, 309), (541, 460), (599, 376), (599, 393),
            (605, 355), (605, 414), (617, 297), (617, 472), (638, 115), (638, 654),
            (649, 1), (649, 768), (680, 106), (680, 663), (715, 228), (715, 541),
            (729, 105), (729, 664)],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], []].getD
      i.val [])
  else
    (#[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [],
          [(102, 264), (102, 337), (105, 42), (105, 559), (193, 198), (193, 403),
            (212, 123), (212, 478), (249, 53), (249, 548), (285, 61), (285, 540),
            (342, 184), (342, 417), (362, 215), (362, 386), (369, 72), (369, 529),
            (412, 285), (412, 316), (426, 124), (426, 477), (474, 11), (474, 590),
            (548, 229), (548, 372), (563, 72), (563, 529), (566, 291), (566, 310),
            (567, 214), (567, 387)],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [],
          [(5, 246), (5, 523), (18, 93), (18, 676), (41, 383), (41, 386), (48, 215),
            (48, 554), (49, 382), (49, 387), (54, 226), (54, 543), (57, 217), (57, 552),
            (91, 42), (91, 727), (131, 258), (131, 511), (141, 376), (141, 393),
            (154, 284), (154, 485), (162, 203), (162, 566), (192, 91), (192, 678),
            (196, 356), (196, 413), (199, 243), (199, 526), (243, 190), (243, 579),
            (319, 171), (319, 598), (340, 64), (340, 705), (427, 363), (427, 406),
            (445, 345), (445, 424), (459, 128), (459, 641), (462, 1), (462, 768),
            (490, 167), (490, 602), (512, 82), (512, 687), (612, 191), (612, 578),
            (655, 85), (655, 684), (684, 198), (684, 571), (687, 308), (687, 461),
            (693, 314), (693, 455), (709, 159), (709, 610), (742, 109), (742, 660),
            (749, 223), (749, 546)],
          [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
          [], [], [], [], [], [], [], [], [], [], [], []].getD
      i.val [])

private def data (i : I) (b : Bool) : Finset (ℕ × ℕ) :=
  (listData i b).toFinset

private def mult (b : Bool) : ℕ :=
  if b then 2 else 1

private def scaleX (i : I) (b : Bool) (x : ℕ) : ℕ :=
  (x * mult b) % p i

private def xtest (i : I) (x : ℕ) : Prop :=
  test (1 : K i) (x : K i) ↔ x ∈ Xs i

private instance instDivisionX (i : I) (x : ℕ) : Decidable (xtest i x) := by
  unfold xtest
  infer_instance

private def nextPair (p : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  let a := z.1
  let b := z.2
  ((a*a+12*b*b)^2, 4*a*b*(a*a+(p-1)*(12*a*b+12*b*b)))

private def finalNum (p x : ℕ) : ℕ :=
  let u := nextPair p (nextPair p (x,1))
  u.1*u.1+12*u.2*u.2

private def castPair (i : I) (z : ℕ × ℕ) : K i × K i := (z.1,z.2)

private lemma nextCast (i : I) (z : ℕ × ℕ) :
    castPair i (nextPair (p i) z) = ht 1 (castPair i z) := by
  have h : ((p i - 1 : ℕ) : K i) = -1 := by
    rw [Nat.cast_sub (by exact (primes i).one_lt.le), ZMod.natCast_self, Nat.cast_one, zero_sub]
  apply Prod.ext <;> simp only [castPair,nextPair,ht,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,h] <;> ring

private lemma testNum (i : I) (x : ℕ) : test (1 : K i) (x : K i) ↔ finalNum (p i) x % p i = 0 := by
  have e : castPair i (nextPair (p i) (nextPair (p i) (x,1))) = ht 1 (ht 1 ((x:K i),1)) := by
    rw [nextCast,nextCast];rfl
  change (ht 1 (ht 1 ((x:K i),1))).1 * _ + 12 * 1 * 1 * _ * _ = 0 ↔ _
  rw [← e,← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff];unfold finalNum
  simp only [castPair,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_one]

private def small (i : I) (x : ℕ) : Prop := finalNum (p i) x % p i = 0 ↔ x ∈ Xs i

private instance instDivisionSmall (i : I) (x : ℕ) : Decidable (small i x) := by
  unfold small
  infer_instance

private lemma xSound (i : I) (x : ℕ) (h : small i x) : xtest i x := (testNum i x).trans h

private lemma x0 (a : Fin 5) : xtest 0 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 5, small 0 x.val) a)

private lemma x1 (a : Fin 7) : xtest 1 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 7, small 1 x.val) a)

private lemma x2 (a : Fin 11) : xtest 2 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 11, small 2 x.val) a)

private lemma x3 (a : Fin 13) : xtest 3 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 13, small 3 x.val) a)

private lemma x4 (a : Fin 17) : xtest 4 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 17, small 4 x.val) a)

private lemma x5 (a : Fin 19) : xtest 5 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 19, small 5 x.val) a)

private lemma x6 (a : Fin 23) : xtest 6 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 23, small 6 x.val) a)

private lemma x7 (a : Fin 29) : xtest 7 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 29, small 7 x.val) a)

private lemma x8 (a : Fin 31) : xtest 8 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 31, small 8 x.val) a)

private lemma x9 (a : Fin 37) : xtest 9 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 37, small 9 x.val) a)

private lemma x10 (a : Fin 41) : xtest 10 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 41, small 10 x.val) a)

private lemma x11 (a : Fin 43) : xtest 11 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 43, small 11 x.val) a)

private lemma x12 (a : Fin 47) : xtest 12 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 47, small 12 x.val) a)

private lemma x13 (a : Fin 53) : xtest 13 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 53, small 13 x.val) a)

private lemma x14 (a : Fin 59) : xtest 14 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 59, small 14 x.val) a)

private lemma x15 (a : Fin 61) : xtest 15 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 61, small 15 x.val) a)

private lemma x16 (a : Fin 67) : xtest 16 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 67, small 16 x.val) a)

private lemma x17 (a : Fin 71) : xtest 17 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 71, small 17 x.val) a)

private lemma x18 (a : Fin 73) : xtest 18 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 73, small 18 x.val) a)

private lemma x19 (a : Fin 79) : xtest 19 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 79, small 19 x.val) a)

private lemma x20 (a : Fin 83) : xtest 20 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 83, small 20 x.val) a)

private lemma x21 (a : Fin 89) : xtest 21 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 89, small 21 x.val) a)

private lemma x22 (a : Fin 97) : xtest 22 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 97, small 22 x.val) a)

private lemma x23 (a : Fin 101) : xtest 23 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 101, small 23 x.val) a)

private lemma x24 (a : Fin 103) : xtest 24 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 103, small 24 x.val) a)

private lemma x25 (a : Fin 107) : xtest 25 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 107, small 25 x.val) a)

private lemma x26 (a : Fin 109) : xtest 26 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 109, small 26 x.val) a)

private lemma x27 (a : Fin 113) : xtest 27 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 113, small 27 x.val) a)

private lemma x28 (a : Fin 127) : xtest 28 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 127, small 28 x.val) a)

private lemma x29 (a : Fin 131) : xtest 29 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 131, small 29 x.val) a)

private lemma x30 (a : Fin 137) : xtest 30 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 137, small 30 x.val) a)

private lemma x31 (a : Fin 139) : xtest 31 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 139, small 31 x.val) a)

private lemma x32 (a : Fin 149) : xtest 32 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 149, small 32 x.val) a)

private lemma x33 (a : Fin 151) : xtest 33 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 151, small 33 x.val) a)

private lemma x34 (a : Fin 157) : xtest 34 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 157, small 34 x.val) a)

private lemma x35 (a : Fin 163) : xtest 35 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 163, small 35 x.val) a)

private lemma x36 (a : Fin 167) : xtest 36 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 167, small 36 x.val) a)

private lemma x37 (a : Fin 173) : xtest 37 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 173, small 37 x.val) a)

private lemma x38 (a : Fin 179) : xtest 38 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 179, small 38 x.val) a)

private lemma x39 (a : Fin 181) : xtest 39 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 181, small 39 x.val) a)

private lemma x40 (a : Fin 191) : xtest 40 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 191, small 40 x.val) a)

private lemma x41 (a : Fin 193) : xtest 41 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 193, small 41 x.val) a)

private lemma x42 (a : Fin 197) : xtest 42 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 197, small 42 x.val) a)

private lemma x43 (a : Fin 199) : xtest 43 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 199, small 43 x.val) a)

private lemma x44 (a : Fin 211) : xtest 44 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 211, small 44 x.val) a)

private lemma x45 (a : Fin 223) : xtest 45 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 223, small 45 x.val) a)

private lemma x46 (a : Fin 227) : xtest 46 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 227, small 46 x.val) a)

private lemma x47 (a : Fin 229) : xtest 47 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 229, small 47 x.val) a)

private lemma x48 (a : Fin 233) : xtest 48 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 233, small 48 x.val) a)

private lemma x49 (a : Fin 239) : xtest 49 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 239, small 49 x.val) a)

private lemma x50 (a : Fin 241) : xtest 50 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 241, small 50 x.val) a)

private lemma x51 (a : Fin 251) : xtest 51 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 251, small 51 x.val) a)

private lemma x52 (a : Fin 257) : xtest 52 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 257, small 52 x.val) a)

private lemma x53 (a : Fin 263) : xtest 53 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 263, small 53 x.val) a)

private lemma x54 (a : Fin 269) : xtest 54 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 269, small 54 x.val) a)

private lemma x55 (a : Fin 271) : xtest 55 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 271, small 55 x.val) a)

private lemma x56 (a : Fin 277) : xtest 56 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 277, small 56 x.val) a)

private lemma x57 (a : Fin 281) : xtest 57 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 281, small 57 x.val) a)

private lemma x58 (a : Fin 283) : xtest 58 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 283, small 58 x.val) a)

private lemma x59 (a : Fin 293) : xtest 59 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 293, small 59 x.val) a)

private lemma x60 (a : Fin 307) : xtest 60 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 307, small 60 x.val) a)

private lemma x61 (a : Fin 311) : xtest 61 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 311, small 61 x.val) a)

private lemma x62 (a : Fin 313) : xtest 62 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 313, small 62 x.val) a)

private lemma x63 (a : Fin 317) : xtest 63 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 317, small 63 x.val) a)

private lemma x64 (a : Fin 331) : xtest 64 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 331, small 64 x.val) a)

private lemma x65 (a : Fin 337) : xtest 65 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 337, small 65 x.val) a)

private lemma x66 (a : Fin 347) : xtest 66 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 347, small 66 x.val) a)

private lemma x67 (a : Fin 349) : xtest 67 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 349, small 67 x.val) a)

private lemma x68 (a : Fin 353) : xtest 68 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 353, small 68 x.val) a)

private lemma x69 (a : Fin 359) : xtest 69 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 359, small 69 x.val) a)

private lemma x70 (a : Fin 367) : xtest 70 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 367, small 70 x.val) a)

private lemma x71 (a : Fin 373) : xtest 71 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 373, small 71 x.val) a)

private lemma x72 (a : Fin 379) : xtest 72 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 379, small 72 x.val) a)

private lemma x73 (a : Fin 383) : xtest 73 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 383, small 73 x.val) a)

private lemma x74 (a : Fin 389) : xtest 74 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 389, small 74 x.val) a)

private lemma x75 (a : Fin 397) : xtest 75 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 397, small 75 x.val) a)

private lemma x76 (a : Fin 401) : xtest 76 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 401, small 76 x.val) a)

private lemma x77 (a : Fin 409) : xtest 77 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 409, small 77 x.val) a)

private lemma x78 (a : Fin 419) : xtest 78 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 419, small 78 x.val) a)

private lemma x79 (a : Fin 421) : xtest 79 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 421, small 79 x.val) a)

private lemma x80 (a : Fin 431) : xtest 80 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 431, small 80 x.val) a)

private lemma x81 (a : Fin 433) : xtest 81 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 433, small 81 x.val) a)

private lemma x82 (a : Fin 439) : xtest 82 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 439, small 82 x.val) a)

private lemma x83 (a : Fin 443) : xtest 83 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 443, small 83 x.val) a)

private lemma x84 (a : Fin 449) : xtest 84 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 449, small 84 x.val) a)

private lemma x85 (a : Fin 457) : xtest 85 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 457, small 85 x.val) a)

private lemma x86 (a : Fin 461) : xtest 86 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 461, small 86 x.val) a)

private lemma x87 (a : Fin 463) : xtest 87 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 463, small 87 x.val) a)

private lemma x88 (a : Fin 467) : xtest 88 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 467, small 88 x.val) a)

private lemma x89 (a : Fin 479) : xtest 89 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 479, small 89 x.val) a)

private lemma x90 (a : Fin 487) : xtest 90 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 487, small 90 x.val) a)

private lemma x91 (a : Fin 491) : xtest 91 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 491, small 91 x.val) a)

private lemma x92 (a : Fin 499) : xtest 92 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 499, small 92 x.val) a)

private lemma x93 (a : Fin 503) : xtest 93 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 503, small 93 x.val) a)

private lemma x94 (a : Fin 509) : xtest 94 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 509, small 94 x.val) a)

private lemma x95 (a : Fin 521) : xtest 95 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 521, small 95 x.val) a)

private lemma x96 (a : Fin 523) : xtest 96 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 523, small 96 x.val) a)

private lemma x97 (a : Fin 541) : xtest 97 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 541, small 97 x.val) a)

private lemma x98 (a : Fin 547) : xtest 98 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 547, small 98 x.val) a)

private lemma x99 (a : Fin 557) : xtest 99 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 557, small 99 x.val) a)

private lemma x100 (a : Fin 563) : xtest 100 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 563, small 100 x.val) a)

private lemma x101 (a : Fin 569) : xtest 101 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 569, small 101 x.val) a)

private lemma x102 (a : Fin 571) : xtest 102 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 571, small 102 x.val) a)

private lemma x103 (a : Fin 577) : xtest 103 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 577, small 103 x.val) a)

private lemma x104 (a : Fin 587) : xtest 104 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 587, small 104 x.val) a)

private lemma x105 (a : Fin 593) : xtest 105 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 593, small 105 x.val) a)

private lemma x106 (a : Fin 599) : xtest 106 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 599, small 106 x.val) a)

private lemma x107 (a : Fin 601) : xtest 107 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 601, small 107 x.val) a)

private lemma x108 (a : Fin 607) : xtest 108 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 607, small 108 x.val) a)

private lemma x109 (a : Fin 613) : xtest 109 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 613, small 109 x.val) a)

private lemma x110 (a : Fin 617) : xtest 110 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 617, small 110 x.val) a)

private lemma x111 (a : Fin 619) : xtest 111 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 619, small 111 x.val) a)

private lemma x112 (a : Fin 631) : xtest 112 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 631, small 112 x.val) a)

private lemma x113 (a : Fin 641) : xtest 113 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 641, small 113 x.val) a)

private lemma x114 (a : Fin 643) : xtest 114 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 643, small 114 x.val) a)

private lemma x115 (a : Fin 647) : xtest 115 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 647, small 115 x.val) a)

private lemma x116 (a : Fin 653) : xtest 116 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 653, small 116 x.val) a)

private lemma x117 (a : Fin 659) : xtest 117 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 659, small 117 x.val) a)

private lemma x118 (a : Fin 661) : xtest 118 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 661, small 118 x.val) a)

private lemma x119 (a : Fin 673) : xtest 119 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 673, small 119 x.val) a)

private lemma x120 (a : Fin 677) : xtest 120 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 677, small 120 x.val) a)

private lemma x121 (a : Fin 683) : xtest 121 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 683, small 121 x.val) a)

private lemma x122 (a : Fin 691) : xtest 122 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 691, small 122 x.val) a)

private lemma x123 (a : Fin 701) : xtest 123 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 701, small 123 x.val) a)

private lemma x124 (a : Fin 709) : xtest 124 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 709, small 124 x.val) a)

private lemma x125 (a : Fin 719) : xtest 125 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 719, small 125 x.val) a)

private lemma x126 (a : Fin 727) : xtest 126 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 727, small 126 x.val) a)

private lemma x127 (a : Fin 733) : xtest 127 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 733, small 127 x.val) a)

private lemma x128 (a : Fin 739) : xtest 128 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 739, small 128 x.val) a)

private lemma x129 (a : Fin 743) : xtest 129 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 743, small 129 x.val) a)

private lemma x130 (a : Fin 751) : xtest 130 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 751, small 130 x.val) a)

private lemma x131 (a : Fin 757) : xtest 131 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 757, small 131 x.val) a)

private lemma x132 (a : Fin 761) : xtest 132 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 761, small 132 x.val) a)

private lemma x133 (a : Fin 769) : xtest 133 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 769, small 133 x.val) a)

private lemma x134 (a : Fin 773) : xtest 134 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 773, small 134 x.val) a)

private lemma x135 (a : Fin 787) : xtest 135 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 787, small 135 x.val) a)

private lemma x136 (a : Fin 797) : xtest 136 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 797, small 136 x.val) a)

private lemma x137 (a : Fin 809) : xtest 137 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 809, small 137 x.val) a)

private lemma x138 (a : Fin 811) : xtest 138 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 811, small 138 x.val) a)

private lemma x139 (a : Fin 821) : xtest 139 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 821, small 139 x.val) a)

private lemma x140 (a : Fin 823) : xtest 140 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 823, small 140 x.val) a)

private lemma x141 (a : Fin 827) : xtest 141 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 827, small 141 x.val) a)

private lemma x142 (a : Fin 829) : xtest 142 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 829, small 142 x.val) a)

private lemma x143 (a : Fin 839) : xtest 143 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 839, small 143 x.val) a)

private lemma x144 (a : Fin 853) : xtest 144 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 853, small 144 x.val) a)

private lemma x145 (a : Fin 857) : xtest 145 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 857, small 145 x.val) a)

private lemma x146 (a : Fin 859) : xtest 146 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 859, small 146 x.val) a)

private lemma x147 (a : Fin 863) : xtest 147 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 863, small 147 x.val) a)

private lemma x148 (a : Fin 877) : xtest 148 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 877, small 148 x.val) a)

private lemma x149 (a : Fin 881) : xtest 149 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 881, small 149 x.val) a)

private lemma x150 (a : Fin 883) : xtest 150 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 883, small 150 x.val) a)

private lemma x151 (a : Fin 887) : xtest 151 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 887, small 151 x.val) a)

private lemma x152 (a : Fin 907) : xtest 152 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 907, small 152 x.val) a)

private lemma x153 (a : Fin 911) : xtest 153 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 911, small 153 x.val) a)

private lemma x154 (a : Fin 919) : xtest 154 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 919, small 154 x.val) a)

private lemma x155 (a : Fin 929) : xtest 155 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 929, small 155 x.val) a)

private lemma x156 (a : Fin 937) : xtest 156 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 937, small 156 x.val) a)

private lemma x157 (a : Fin 941) : xtest 157 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 941, small 157 x.val) a)

private lemma x158 (a : Fin 947) : xtest 158 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 947, small 158 x.val) a)

private lemma x159 (a : Fin 953) : xtest 159 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 953, small 159 x.val) a)

private lemma x160 (a : Fin 967) : xtest 160 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 967, small 160 x.val) a)

private lemma x161 (a : Fin 971) : xtest 161 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 971, small 161 x.val) a)

private lemma x162 (a : Fin 977) : xtest 162 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 977, small 162 x.val) a)

private lemma x163 (a : Fin 983) : xtest 163 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 983, small 163 x.val) a)

private lemma x164 (a : Fin 991) : xtest 164 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 991, small 164 x.val) a)

private lemma x165 (a : Fin 997) : xtest 165 a.val :=
  xSound _ _ ((by decide +kernel : ∀ x : Fin 997, small 165 x.val) a)

private lemma xCert (i : I) : ∀ x : Fin (p i), xtest i x.val := by
  fin_cases i
  · exact x0
  · exact x1
  · exact x2
  · exact x3
  · exact x4
  · exact x5
  · exact x6
  · exact x7
  · exact x8
  · exact x9
  · exact x10
  · exact x11
  · exact x12
  · exact x13
  · exact x14
  · exact x15
  · exact x16
  · exact x17
  · exact x18
  · exact x19
  · exact x20
  · exact x21
  · exact x22
  · exact x23
  · exact x24
  · exact x25
  · exact x26
  · exact x27
  · exact x28
  · exact x29
  · exact x30
  · exact x31
  · exact x32
  · exact x33
  · exact x34
  · exact x35
  · exact x36
  · exact x37
  · exact x38
  · exact x39
  · exact x40
  · exact x41
  · exact x42
  · exact x43
  · exact x44
  · exact x45
  · exact x46
  · exact x47
  · exact x48
  · exact x49
  · exact x50
  · exact x51
  · exact x52
  · exact x53
  · exact x54
  · exact x55
  · exact x56
  · exact x57
  · exact x58
  · exact x59
  · exact x60
  · exact x61
  · exact x62
  · exact x63
  · exact x64
  · exact x65
  · exact x66
  · exact x67
  · exact x68
  · exact x69
  · exact x70
  · exact x71
  · exact x72
  · exact x73
  · exact x74
  · exact x75
  · exact x76
  · exact x77
  · exact x78
  · exact x79
  · exact x80
  · exact x81
  · exact x82
  · exact x83
  · exact x84
  · exact x85
  · exact x86
  · exact x87
  · exact x88
  · exact x89
  · exact x90
  · exact x91
  · exact x92
  · exact x93
  · exact x94
  · exact x95
  · exact x96
  · exact x97
  · exact x98
  · exact x99
  · exact x100
  · exact x101
  · exact x102
  · exact x103
  · exact x104
  · exact x105
  · exact x106
  · exact x107
  · exact x108
  · exact x109
  · exact x110
  · exact x111
  · exact x112
  · exact x113
  · exact x114
  · exact x115
  · exact x116
  · exact x117
  · exact x118
  · exact x119
  · exact x120
  · exact x121
  · exact x122
  · exact x123
  · exact x124
  · exact x125
  · exact x126
  · exact x127
  · exact x128
  · exact x129
  · exact x130
  · exact x131
  · exact x132
  · exact x133
  · exact x134
  · exact x135
  · exact x136
  · exact x137
  · exact x138
  · exact x139
  · exact x140
  · exact x141
  · exact x142
  · exact x143
  · exact x144
  · exact x145
  · exact x146
  · exact x147
  · exact x148
  · exact x149
  · exact x150
  · exact x151
  · exact x152
  · exact x153
  · exact x154
  · exact x155
  · exact x156
  · exact x157
  · exact x158
  · exact x159
  · exact x160
  · exact x161
  · exact x162
  · exact x163
  · exact x164
  · exact x165

private def ytest (i : I) (b : Bool) : Prop :=
  let n := p i
  let t := mult b
  let d := data i b
  (∀ x ∈ Xs i,
      x < n ∧
        ∀ y : Fin n,
          ((y.val : K i) ^ 2 = abc (t : K i) (scaleX i b x : K i) ↔
            (scaleX i b x, y.val) ∈ d)) ∧
    (∀ z ∈ d, z.1 < n ∧ z.2 < n ∧ ∃ x ∈ Xs i, z.1 = scaleX i b x) ∧
      d.card = (if n = 601 then 32 else if n = 769 then 64 else 0)

private instance instDivisionY (i : I) (b : Bool) : Decidable (ytest i b) := by
  unfold ytest; infer_instance

private lemma sqNo {n : ℕ} [Fact n.Prime] (a : ZMod n) (hn : 2 * ((n - 1) / 2) = n - 1)
    (ha : a ≠ 0) (h : a ^ ((n - 1) / 2) ≠ 1) (y : ZMod n) : y ^ 2 ≠ a := by
  intro eq
  have ey : y ≠ 0 := fun z => ha (by rw [← eq, z, zero_pow (by decide)]); apply h
  rw [← eq, ← pow_mul, hn, ZMod.pow_card_sub_one_eq_one ey]

private def height (i : I) (b : Bool) (a : ℕ) : ℕ :=
  ((((listData i b).find? (fun z => z.1 = scaleX i b a)).map Prod.snd).getD (p i))

private def hits (i : I) (b : Bool) (a : ℕ) : Finset ℕ :=
  let v := height i b a
  if v = p i then ∅ else {v, p i - v}

private def quick (i : I) (b : Bool) : Prop :=
  let n := p i
  let t : K i := (mult b : ℕ)
  let d := data i b
  (∀ a ∈ Xs i,
      a < n ∧
        (((d.filter (fun z => z.1 = scaleX i b a)).image Prod.snd) = hits i b a) ∧
          (let v := height i b a
          let x : K i := (scaleX i b a : ℕ)
          if v = n then abc t x ≠ 0 ∧ (abc t x) ^ ((n - 1) / 2) ≠ 1
          else (v : K i) ^ 2 = abc t x ∧ 0 < v ∧ v < n)) ∧
    (∀ z ∈ d, z.1 < n ∧ z.2 < n ∧ ∃ a ∈ Xs i, z.1 = scaleX i b a) ∧
      d.card = (if n = 601 then 32 else if n = 769 then 64 else 0)

private instance instDivisionHeightTest (i : I) (b : Bool) : Decidable (quick i b) := by
  unfold quick; infer_instance

private lemma qToY (i : I) (b : Bool) (h : quick i b) : ytest i b := by
  refine ⟨?_, h.2⟩; intro a ha; have v := h.1 a ha; refine ⟨v.1, ?_⟩; intro y
  let t : K i := (mult b : ℕ); let z := scaleX i b a; let u := height i b a
  have mem : (z, y.val) ∈ data i b ↔ y.val ∈ hits i b a := by
    rw [← v.2.1]; simp only [mem_image, mem_filter]; constructor
    · intro e; exact ⟨(z, y.val), ⟨e, rfl⟩, rfl⟩
    · rintro ⟨⟨r, c⟩, ⟨hc, hz⟩, rfl⟩; change r = z at hz; rw [← hz]; exact hc
  change ((y.val : K i) ^ 2 = abc t z ↔ (z, y.val) ∈ data i b); rw [mem]; have q := v.2.2
  change (if u = p i then _ else _) at q
  by_cases eq : u = p i
  · rw [ite_eq_left eq] at q
    have hn : ∀ i : I, 2 * ((p i - 1) / 2) = p i - 1 := by decide +kernel
    exact
      iff_of_false (sqNo _ (hn i) q.1 q.2 _)
        (by
          change y.val ∉ (if u = p i then ∅ else _); rw [ite_eq_left eq]
          exact notMem_empty _)
  · rw [ite_eq_right eq] at q; change _ ↔ y.val ∈ (if u = p i then ∅ else {u, p i - u})
    rw [ite_eq_right eq, mem_insert, mem_singleton, ← q.1, sq_eq_sq_iff_eq_or_eq_neg]
    have hv : y.val < p i := y.isLt
    have neg : -(u : K i) = (p i - u : ℕ) := by
      rw [Nat.cast_sub q.2.2.le, ZMod.natCast_self, zero_sub]
    rw [neg]
    have test (v : ℕ) (h : v < p i) : ((y.val : K i) = (v : K i)) ↔ y.val = v := by
      constructor
      · intro e; have z := congrArg ZMod.val e
        simpa only [ZMod.val_natCast_of_lt h, ZMod.val_natCast_of_lt hv] using z
      · exact congrArg (fun n : ℕ => (n : K i))
    rw [test u q.2.2, test (p i - u) (by have h := q.2.1; have := q.2.2; omega)]

private lemma y0 (b : Bool) : ytest 0 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 0 b) b)

private lemma y1 (b : Bool) : ytest 1 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 1 b) b)

private lemma y2 (b : Bool) : ytest 2 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 2 b) b)

private lemma y3 (b : Bool) : ytest 3 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 3 b) b)

private lemma y4 (b : Bool) : ytest 4 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 4 b) b)

private lemma y5 (b : Bool) : ytest 5 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 5 b) b)

private lemma y6 (b : Bool) : ytest 6 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 6 b) b)

private lemma y7 (b : Bool) : ytest 7 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 7 b) b)

private lemma y8 (b : Bool) : ytest 8 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 8 b) b)

private lemma y9 (b : Bool) : ytest 9 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 9 b) b)

private lemma y10 (b : Bool) : ytest 10 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 10 b) b)

private lemma y11 (b : Bool) : ytest 11 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 11 b) b)

private lemma y12 (b : Bool) : ytest 12 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 12 b) b)

private lemma y13 (b : Bool) : ytest 13 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 13 b) b)

private lemma y14 (b : Bool) : ytest 14 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 14 b) b)

private lemma y15 (b : Bool) : ytest 15 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 15 b) b)

private lemma y16 (b : Bool) : ytest 16 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 16 b) b)

private lemma y17 (b : Bool) : ytest 17 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 17 b) b)

private lemma y18 (b : Bool) : ytest 18 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 18 b) b)

private lemma y19 (b : Bool) : ytest 19 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 19 b) b)

private lemma y20 (b : Bool) : ytest 20 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 20 b) b)

private lemma y21 (b : Bool) : ytest 21 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 21 b) b)

private lemma y22 (b : Bool) : ytest 22 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 22 b) b)

private lemma y23 (b : Bool) : ytest 23 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 23 b) b)

private lemma y24 (b : Bool) : ytest 24 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 24 b) b)

private lemma y25 (b : Bool) : ytest 25 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 25 b) b)

private lemma y26 (b : Bool) : ytest 26 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 26 b) b)

private lemma y27 (b : Bool) : ytest 27 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 27 b) b)

private lemma y28 (b : Bool) : ytest 28 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 28 b) b)

private lemma y29 (b : Bool) : ytest 29 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 29 b) b)

private lemma y30 (b : Bool) : ytest 30 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 30 b) b)

private lemma y31 (b : Bool) : ytest 31 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 31 b) b)

private lemma y32 (b : Bool) : ytest 32 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 32 b) b)

private lemma y33 (b : Bool) : ytest 33 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 33 b) b)

private lemma y34 (b : Bool) : ytest 34 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 34 b) b)

private lemma y35 (b : Bool) : ytest 35 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 35 b) b)

private lemma y36 (b : Bool) : ytest 36 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 36 b) b)

private lemma y37 (b : Bool) : ytest 37 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 37 b) b)

private lemma y38 (b : Bool) : ytest 38 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 38 b) b)

private lemma y39 (b : Bool) : ytest 39 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 39 b) b)

private lemma y40 (b : Bool) : ytest 40 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 40 b) b)

private lemma y41 (b : Bool) : ytest 41 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 41 b) b)

private lemma y42 (b : Bool) : ytest 42 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 42 b) b)

private lemma y43 (b : Bool) : ytest 43 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 43 b) b)

private lemma y44 (b : Bool) : ytest 44 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 44 b) b)

private lemma y45 (b : Bool) : ytest 45 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 45 b) b)

private lemma y46 (b : Bool) : ytest 46 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 46 b) b)

private lemma y47 (b : Bool) : ytest 47 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 47 b) b)

private lemma y48 (b : Bool) : ytest 48 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 48 b) b)

private lemma y49 (b : Bool) : ytest 49 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 49 b) b)

private lemma y50 (b : Bool) : ytest 50 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 50 b) b)

private lemma y51 (b : Bool) : ytest 51 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 51 b) b)

private lemma y52 (b : Bool) : ytest 52 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 52 b) b)

private lemma y53 (b : Bool) : ytest 53 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 53 b) b)

private lemma y54 (b : Bool) : ytest 54 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 54 b) b)

private lemma y55 (b : Bool) : ytest 55 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 55 b) b)

private lemma y56 (b : Bool) : ytest 56 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 56 b) b)

private lemma y57 (b : Bool) : ytest 57 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 57 b) b)

private lemma y58 (b : Bool) : ytest 58 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 58 b) b)

private lemma y59 (b : Bool) : ytest 59 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 59 b) b)

private lemma y60 (b : Bool) : ytest 60 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 60 b) b)

private lemma y61 (b : Bool) : ytest 61 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 61 b) b)

private lemma y62 (b : Bool) : ytest 62 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 62 b) b)

private lemma y63 (b : Bool) : ytest 63 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 63 b) b)

private lemma y64 (b : Bool) : ytest 64 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 64 b) b)

private lemma y65 (b : Bool) : ytest 65 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 65 b) b)

private lemma y66 (b : Bool) : ytest 66 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 66 b) b)

private lemma y67 (b : Bool) : ytest 67 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 67 b) b)

private lemma y68 (b : Bool) : ytest 68 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 68 b) b)

private lemma y69 (b : Bool) : ytest 69 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 69 b) b)

private lemma y70 (b : Bool) : ytest 70 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 70 b) b)

private lemma y71 (b : Bool) : ytest 71 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 71 b) b)

private lemma y72 (b : Bool) : ytest 72 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 72 b) b)

private lemma y73 (b : Bool) : ytest 73 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 73 b) b)

private lemma y74 (b : Bool) : ytest 74 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 74 b) b)

private lemma y75 (b : Bool) : ytest 75 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 75 b) b)

private lemma y76 (b : Bool) : ytest 76 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 76 b) b)

private lemma y77 (b : Bool) : ytest 77 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 77 b) b)

private lemma y78 (b : Bool) : ytest 78 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 78 b) b)

private lemma y79 (b : Bool) : ytest 79 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 79 b) b)

private lemma y80 (b : Bool) : ytest 80 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 80 b) b)

private lemma y81 (b : Bool) : ytest 81 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 81 b) b)

private lemma y82 (b : Bool) : ytest 82 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 82 b) b)

private lemma y83 (b : Bool) : ytest 83 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 83 b) b)

private lemma y84 (b : Bool) : ytest 84 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 84 b) b)

private lemma y85 (b : Bool) : ytest 85 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 85 b) b)

private lemma y86 (b : Bool) : ytest 86 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 86 b) b)

private lemma y87 (b : Bool) : ytest 87 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 87 b) b)

private lemma y88 (b : Bool) : ytest 88 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 88 b) b)

private lemma y89 (b : Bool) : ytest 89 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 89 b) b)

private lemma y90 (b : Bool) : ytest 90 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 90 b) b)

private lemma y91 (b : Bool) : ytest 91 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 91 b) b)

private lemma y92 (b : Bool) : ytest 92 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 92 b) b)

private lemma y93 (b : Bool) : ytest 93 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 93 b) b)

private lemma y94 (b : Bool) : ytest 94 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 94 b) b)

private lemma y95 (b : Bool) : ytest 95 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 95 b) b)

private lemma y96 (b : Bool) : ytest 96 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 96 b) b)

private lemma y97 (b : Bool) : ytest 97 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 97 b) b)

private lemma y98 (b : Bool) : ytest 98 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 98 b) b)

private lemma y99 (b : Bool) : ytest 99 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 99 b) b)

private lemma y100 (b : Bool) : ytest 100 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 100 b) b)

private lemma y101 (b : Bool) : ytest 101 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 101 b) b)

private lemma y102 (b : Bool) : ytest 102 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 102 b) b)

private lemma y103 (b : Bool) : ytest 103 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 103 b) b)

private lemma y104 (b : Bool) : ytest 104 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 104 b) b)

private lemma y105 (b : Bool) : ytest 105 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 105 b) b)

private lemma y106 (b : Bool) : ytest 106 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 106 b) b)

private lemma y107 (b : Bool) : ytest 107 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 107 b) b)

private lemma y108 (b : Bool) : ytest 108 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 108 b) b)

private lemma y109 (b : Bool) : ytest 109 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 109 b) b)

private lemma y110 (b : Bool) : ytest 110 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 110 b) b)

private lemma y111 (b : Bool) : ytest 111 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 111 b) b)

private lemma y112 (b : Bool) : ytest 112 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 112 b) b)

private lemma y113 (b : Bool) : ytest 113 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 113 b) b)

private lemma y114 (b : Bool) : ytest 114 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 114 b) b)

private lemma y115 (b : Bool) : ytest 115 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 115 b) b)

private lemma y116 (b : Bool) : ytest 116 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 116 b) b)

private lemma y117 (b : Bool) : ytest 117 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 117 b) b)

private lemma y118 (b : Bool) : ytest 118 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 118 b) b)

private lemma y119 (b : Bool) : ytest 119 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 119 b) b)

private lemma y120 (b : Bool) : ytest 120 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 120 b) b)

private lemma y121 (b : Bool) : ytest 121 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 121 b) b)

private lemma y122 (b : Bool) : ytest 122 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 122 b) b)

private lemma y123 (b : Bool) : ytest 123 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 123 b) b)

private lemma y124 (b : Bool) : ytest 124 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 124 b) b)

private lemma y125 (b : Bool) : ytest 125 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 125 b) b)

private lemma y126 (b : Bool) : ytest 126 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 126 b) b)

private lemma y127 (b : Bool) : ytest 127 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 127 b) b)

private lemma y128 (b : Bool) : ytest 128 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 128 b) b)

private lemma y129 (b : Bool) : ytest 129 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 129 b) b)

private lemma y130 (b : Bool) : ytest 130 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 130 b) b)

private lemma y131 (b : Bool) : ytest 131 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 131 b) b)

private lemma y132 (b : Bool) : ytest 132 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 132 b) b)

private lemma y133 (b : Bool) : ytest 133 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 133 b) b)

private lemma y134 (b : Bool) : ytest 134 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 134 b) b)

private lemma y135 (b : Bool) : ytest 135 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 135 b) b)

private lemma y136 (b : Bool) : ytest 136 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 136 b) b)

private lemma y137 (b : Bool) : ytest 137 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 137 b) b)

private lemma y138 (b : Bool) : ytest 138 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 138 b) b)

private lemma y139 (b : Bool) : ytest 139 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 139 b) b)

private lemma y140 (b : Bool) : ytest 140 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 140 b) b)

private lemma y141 (b : Bool) : ytest 141 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 141 b) b)

private lemma y142 (b : Bool) : ytest 142 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 142 b) b)

private lemma y143 (b : Bool) : ytest 143 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 143 b) b)

private lemma y144 (b : Bool) : ytest 144 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 144 b) b)

private lemma y145 (b : Bool) : ytest 145 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 145 b) b)

private lemma y146 (b : Bool) : ytest 146 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 146 b) b)

private lemma y147 (b : Bool) : ytest 147 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 147 b) b)

private lemma y148 (b : Bool) : ytest 148 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 148 b) b)

private lemma y149 (b : Bool) : ytest 149 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 149 b) b)

private lemma y150 (b : Bool) : ytest 150 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 150 b) b)

private lemma y151 (b : Bool) : ytest 151 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 151 b) b)

private lemma y152 (b : Bool) : ytest 152 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 152 b) b)

private lemma y153 (b : Bool) : ytest 153 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 153 b) b)

private lemma y154 (b : Bool) : ytest 154 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 154 b) b)

private lemma y155 (b : Bool) : ytest 155 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 155 b) b)

private lemma y156 (b : Bool) : ytest 156 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 156 b) b)

private lemma y157 (b : Bool) : ytest 157 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 157 b) b)

private lemma y158 (b : Bool) : ytest 158 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 158 b) b)

private lemma y159 (b : Bool) : ytest 159 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 159 b) b)

private lemma y160 (b : Bool) : ytest 160 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 160 b) b)

private lemma y161 (b : Bool) : ytest 161 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 161 b) b)

private lemma y162 (b : Bool) : ytest 162 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 162 b) b)

private lemma y163 (b : Bool) : ytest 163 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 163 b) b)

private lemma y164 (b : Bool) : ytest 164 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 164 b) b)

private lemma y165 (b : Bool) : ytest 165 b :=
  qToY _ _ ((by decide +kernel : ∀ b : Bool, quick 165 b) b)

private lemma yCert (i : I) : ∀ b : Bool, ytest i b := by
  fin_cases i
  · exact y0
  · exact y1
  · exact y2
  · exact y3
  · exact y4
  · exact y5
  · exact y6
  · exact y7
  · exact y8
  · exact y9
  · exact y10
  · exact y11
  · exact y12
  · exact y13
  · exact y14
  · exact y15
  · exact y16
  · exact y17
  · exact y18
  · exact y19
  · exact y20
  · exact y21
  · exact y22
  · exact y23
  · exact y24
  · exact y25
  · exact y26
  · exact y27
  · exact y28
  · exact y29
  · exact y30
  · exact y31
  · exact y32
  · exact y33
  · exact y34
  · exact y35
  · exact y36
  · exact y37
  · exact y38
  · exact y39
  · exact y40
  · exact y41
  · exact y42
  · exact y43
  · exact y44
  · exact y45
  · exact y46
  · exact y47
  · exact y48
  · exact y49
  · exact y50
  · exact y51
  · exact y52
  · exact y53
  · exact y54
  · exact y55
  · exact y56
  · exact y57
  · exact y58
  · exact y59
  · exact y60
  · exact y61
  · exact y62
  · exact y63
  · exact y64
  · exact y65
  · exact y66
  · exact y67
  · exact y68
  · exact y69
  · exact y70
  · exact y71
  · exact y72
  · exact y73
  · exact y74
  · exact y75
  · exact y76
  · exact y77
  · exact y78
  · exact y79
  · exact y80
  · exact y81
  · exact y82
  · exact y83
  · exact y84
  · exact y85
  · exact y86
  · exact y87
  · exact y88
  · exact y89
  · exact y90
  · exact y91
  · exact y92
  · exact y93
  · exact y94
  · exact y95
  · exact y96
  · exact y97
  · exact y98
  · exact y99
  · exact y100
  · exact y101
  · exact y102
  · exact y103
  · exact y104
  · exact y105
  · exact y106
  · exact y107
  · exact y108
  · exact y109
  · exact y110
  · exact y111
  · exact y112
  · exact y113
  · exact y114
  · exact y115
  · exact y116
  · exact y117
  · exact y118
  · exact y119
  · exact y120
  · exact y121
  · exact y122
  · exact y123
  · exact y124
  · exact y125
  · exact y126
  · exact y127
  · exact y128
  · exact y129
  · exact y130
  · exact y131
  · exact y132
  · exact y133
  · exact y134
  · exact y135
  · exact y136
  · exact y137
  · exact y138
  · exact y139
  · exact y140
  · exact y141
  · exact y142
  · exact y143
  · exact y144
  · exact y145
  · exact y146
  · exact y147
  · exact y148
  · exact y149
  · exact y150
  · exact y151
  · exact y152
  · exact y153
  · exact y154
  · exact y155
  · exact y156
  · exact y157
  · exact y158
  · exact y159
  · exact y160
  · exact y161
  · exact y162
  · exact y163
  · exact y164
  · exact y165

private def sm {R : Type*} [CommRing R] (c : R) (z : R × R) : R × R :=
  (c * z.1, c * z.2)

private def scaled {R : Type*} [CommRing R] (t : R) (z : R × R) : R × R :=
  (t * z.1, z.2)

private lemma mapScale {R : Type*} [CommRing R] (c t : R) (z : R × R) :
    ht t (sm c z) = sm (c ^ 4) (ht t z) := by
  apply Prod.ext <;> simp only [ht, sm] <;> ring

private lemma mapTwist {R : Type*} [CommRing R] (t : R) (z : R × R) :
    ht t (scaled t z) = sm (t ^ 3) (scaled t (ht 1 z)) := by
  apply Prod.ext <;> simp only [ht, scaled, sm] <;> ring

private lemma twistTest {R : Type*} [Field R] (t x : R) (h : t ≠ 0) :
    test t (t * x) ↔ test 1 x := by
  change
    (let z := ht t (ht t (scaled t (x, 1)));
      z.1 * z.1 + 12 * t * t * z.2 * z.2 = 0) ↔
      _
  rw [mapTwist, mapScale, mapTwist]; let z := ht 1 (ht 1 (x, 1))
  let c := ((t ^ 3) ^ 4 * t ^ 3)
  change
    (t ^ 3) ^ 4 * (t ^ 3 * (t * z.1)) * ((t ^ 3) ^ 4 * (t ^ 3 * (t * z.1))) +
          12 * t * t * ((t ^ 3) ^ 4 * (t ^ 3 * z.2)) * ((t ^ 3) ^ 4 * (t ^ 3 * z.2)) =
        0 ↔
      z.1 * z.1 + 12 * 1 * 1 * z.2 * z.2 = 0
  rw [show
      (t ^ 3) ^ 4 * (t ^ 3 * (t * z.1)) * ((t ^ 3) ^ 4 * (t ^ 3 * (t * z.1))) +
          12 * t * t * ((t ^ 3) ^ 4 * (t ^ 3 * z.2)) * ((t ^ 3) ^ 4 * (t ^ 3 * z.2)) =
        c ^ 2 * t ^ 2 * (z.1 * z.1 + 12 * 1 * 1 * z.2 * z.2)
      by dsimp [c]; ring,
    mul_eq_zero,
    or_iff_right
      (by
        dsimp [c]
        exact
          mul_ne_zero
            (pow_ne_zero _
              (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h)) (pow_ne_zero _ h)))
            (pow_ne_zero _ h))]

private lemma adds {R : Type*} [Field R] (t x y : R) :
    (curve t).Equation x y ↔ y ^ 2 = abc t x := by
  rw [equation_iff]; simp only [curve, abc, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

private lemma smooth {R : Type*} [Field R] (t : R) (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    (ht : t ≠ 0) : (curve t).Δ ≠ 0 := by
  have h : (curve t).Δ = (2 : R) ^ 14 * 3 ^ 3 * t ^ 6 := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve]
    ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) (pow_ne_zero _ ht)

private lemma torsN {R : Type*} [Field R] (t : R) (hs : (curve t).Δ ≠ 0) :
    (curve t).Nonsingular 0 0 := by
  apply (curve t).equation_iff_nonsingular_of_Δ_ne_zero hs |>.mp; rw [adds]; simp [abc]

private noncomputable def rp {R : Type*} [Field R] {t : R} (P : (curve t).Point) :
    R × R :=
  (P.xRep 0, P.xRep 1)

private lemma nzAt {R : Type*} [Field R] (t x : R) (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    (h : t ≠ 0) (zero : abc t x = 0) : x * x + 12 * t * t ≠ 0 := by
  have a : (12 : R) ≠ 0 := by
    rw [show (12 : R) = 2 ^ 2 * 3 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  have b : (16 : R) ≠ 0 := by rw [show (16 : R) = 2 ^ 4 by ring]; exact pow_ne_zero _ h2
  intro en; rcases mul_eq_zero.mp zero with rfl | e
  · exact (mul_ne_zero (mul_ne_zero a h) h) (by simpa using en)
  · have k : 12 * t * (x + 2 * t) = 0 := by linear_combination en - e
    have m := (mul_eq_zero.mp k).resolve_left (mul_ne_zero a h)
    have ex : x = -2 * t := by linear_combination m
    rw [ex] at en
    exact
      (mul_ne_zero (mul_ne_zero b h) h)
        (show (16 : R) * t * t = 0 by linear_combination en)

private lemma dup {R : Type*} [Field R] [DecidableEq R] (t : R) (h2 : (2 : R) ≠ 0)
    (h3 : (3 : R) ≠ 0) (h : t ≠ 0) (P : (curve t).Point) :
    ∃ c : R, c ≠ 0 ∧ ht t (rp P) = sm c (rp (2 • P)) := by
  cases P with
  | zero =>
    exact
      ⟨1, one_ne_zero, by
        change ht t (rp (0 : (curve t).Point)) = sm 1 (rp (2 • (0 : (curve t).Point)))
        simp [rp, ht, sm]⟩
  | some x y hy =>
    let Q := (WeierstrassCurve.Affine.Point.some x y hy); let W := curve t
    have eq : y ^ 2 = abc t x := (adds ..).mp hy.1; rw [two_nsmul]
    by_cases z : y = W.negY x y
    · have zp : y = 0 := by
        have e : y = -y := by simpa [W, curve, WeierstrassCurve.Affine.negY] using z
        exact
          (mul_eq_zero.mp (show (2 : R) * y = 0 by linear_combination e)).resolve_left h2
      have h0 : abc t x = 0 := by simpa [zp] using eq.symm
      refine ⟨(x * x + 12 * t * t) ^ 2, pow_ne_zero _ (nzAt t x h2 h3 h h0), ?_⟩
      have E := WeierstrassCurve.Affine.Point.xRep_add_self_of_Y_eq hy z
      simp only [rp, E, Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      apply Prod.ext
      · simp [ht, sm]
      · change 4 * x * 1 * (x * x - 12 * t * x * 1 - 12 * t * t * 1 * 1) = _ * 0
        rw [mul_zero]; unfold abc at h0; linear_combination 4 * h0
    · have yn : y ≠ 0 := fun yy =>
        z (by simp [yy, W, curve, WeierstrassCurve.Affine.negY])
      have u : (4 : R) * abc t x ≠ 0 := by
        rw [← eq, show (4 : R) = 2 ^ 2 by ring]
        exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ yn)
      refine ⟨4 * abc t x, u, ?_⟩; have E := Point.xRep_add_self_of_Y_ne hy z
      have d :
        4 * x ^ 3 + (curve t).b₂ * x ^ 2 + 2 * (curve t).b₄ * x + (curve t).b₆ =
          4 * abc t x := by
        simp [curve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, abc]
        ring
      rw [d] at E
      have num :
        x ^ 4 - (curve t).b₄ * x ^ 2 - 2 * (curve t).b₆ * x - (curve t).b₈ =
          (x * x + 12 * t * t) ^ 2 := by
        simp [curve, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      rw [num] at E
      simp only [rp, E, Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      apply Prod.ext
      · change
          (x * x + 12 * t * t * 1 * 1) ^ 2 =
            (4 * abc t x) * ((x * x + 12 * t * t) ^ 2 / (4 * abc t x))
        rw [mul_one, mul_one, mul_comm (4 * abc t x), div_mul_cancel₀ _ u]
      · change
          4 * x * 1 * (x * x - 12 * t * x * 1 - 12 * t * t * 1 * 1) = (4 * abc t x) * 1
        unfold abc; ring

private lemma eightTest {R : Type*} [Field R] [DecidableEq R] (t x y : R)
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) (h : t ≠ 0) (hz : (curve t).Nonsingular x y)
    (hT : (curve t).Nonsingular 0 0) :
    test t x ↔ 8 • (Point.some x y hz) = Point.some 0 0 hT := by
  let P := Point.some x y hz; let line := ht t; let Q := 8 • P
  obtain ⟨c, hc, e⟩ := dup t h2 h3 h P; obtain ⟨d, hd, k⟩ := dup t h2 h3 h (2 • P)
  obtain ⟨f, hf, l⟩ := dup t h2 h3 h (2 • (2 • P))
  have proj : (line (line (line (rp P)))).1 = 0 ↔ (rp Q).1 = 0 := by
    change (ht t (ht t (ht t (rp P)))).1 = 0 ↔ _
    rw [e, mapScale, k, mapScale, mapScale, l]
    simp only [sm, mul_eq_zero, pow_ne_zero _ (pow_ne_zero 4 hc), pow_ne_zero _ hd, hf,
      false_or, ← mul_nsmul]
    rfl
  have left : test t x ↔ (line (line (line (rp P)))).1 = 0 := by
    change _ = 0 ↔ _ ^ 2 = 0
    exact (sq_eq_zero_iff).symm
  refine left.trans (proj.trans ?_); change (rp Q).1 = 0 ↔ Q = Point.some 0 0 hT
  cases Q with
  | zero => change (1 : R) = 0 ↔ Point.zero = Point.some 0 0 hT; simp
  | some a b z =>
    change a = 0 ↔ Point.some a b z = Point.some 0 0 hT; constructor
    · intro e; subst a; have eq' := (adds ..).mp z.1
      have zz : b = 0 := sq_eq_zero_iff.mp (by simpa [abc] using eq'); subst b; rfl
    · rintro h'; cases h'; rfl

private def atPrime : Array ℕ :=
  #[0x500040000000300020000000100000000000000, 0x90000000000080007000000000006000000,
    0xe00000000000d00000000000c0000000b000a00, 0x1300000000001200110000001000000000000f00,
    0x160000000000000015000000000014000000, 0x1b0000001a001900000018001700,
    0x1f001e00000000001d0000001c00000000000000, 0x220000000000210020000000000000000000,
    0x2600000000002500000000002400000023000000,
    0x2b002a0000002900280000000000000000002700, 0x2c0000000000000000000000,
    0x310000000000300000002f002e0000002d000000, 0x340000000000330000000000000000003200,
    0x380000000000370036000000000035000000, 0x3b0000000000000000003a003900,
    0x3f0000003e003d0000003c00000000000000, 0x410000000000400000000000000000000000,
    0x4500000000004400000043004200000000000000,
    0x4800000000004700000000004600000000000000, 0x4b000000000000004a000000000049000000,
    0x4e0000000000000000004d000000000000004c00,
    0x5200000000005100500000000000000000004f00, 0x550000000000000054000000000053000000,
    0x5900000000000000000000005800000057005600,
    0x5c000000000000005b0000005a00000000000000, 0x5e00000000005d000000, 0x60005f00,
    0x630000000000000000006200000000006100, 0x670000000000660065000000000064000000,
    0x6a00000000006900000000006800000000000000,
    0x6f006e0000006d00000000006c00000000006b00, 0x700000000000000000000000,
    0x7500000000007400000000007300000072007100, 0x780000007700000000000000000000007600,
    0x7a0000000000000079000000, 0x7d0000000000000000007c000000000000007b00,
    0x8000000000007f00000000007e00000000000000, 0x830000000000820000000000000081000000,
    0x8600000085000000000000008400, 0x880000000000000000008700000000000000,
    0x8a0089000000000000000000, 0x8f0000000000000000008e008d0000008c008b00,
    0x9200910000009000000000000000000000000000, 0x940000000000000000000000000093000000,
    0x9700000096009500, 0x9a00000000000000990000009800000000000000,
    0x9c000000000000009b000000000000000000, 0x9f00000000009e00000000009d00,
    0xa20000000000a1000000a000000000000000, 0xa50000000000a400000000000000a3000000]

private def pick (n : ℕ) : I :=
  Fin.ofNat 166 (((atPrime.getD (n / 20) 0) >>> (8 * (n % 20))) % 256)

private def hit (n : ℕ) : Prop :=
  5 ≤ n → n.Prime → p (pick n) = n

private instance instDivisionPrimeSearch (n : ℕ) : Decidable (hit n) := by
  unfold hit
  infer_instance

private lemma found0 : ∀ j : Fin 20, hit (0 + j.val) := by decide +kernel

private lemma found1 : ∀ j : Fin 20, hit (20 + j.val) := by decide +kernel

private lemma found2 : ∀ j : Fin 20, hit (40 + j.val) := by decide +kernel

private lemma found3 : ∀ j : Fin 20, hit (60 + j.val) := by decide +kernel

private lemma found4 : ∀ j : Fin 20, hit (80 + j.val) := by decide +kernel

private lemma found5 : ∀ j : Fin 20, hit (100 + j.val) := by decide +kernel

private lemma found6 : ∀ j : Fin 20, hit (120 + j.val) := by decide +kernel

private lemma found7 : ∀ j : Fin 20, hit (140 + j.val) := by decide +kernel

private lemma found8 : ∀ j : Fin 20, hit (160 + j.val) := by decide +kernel

private lemma found9 : ∀ j : Fin 20, hit (180 + j.val) := by decide +kernel

private lemma found10 : ∀ j : Fin 20, hit (200 + j.val) := by decide +kernel

private lemma found11 : ∀ j : Fin 20, hit (220 + j.val) := by decide +kernel

private lemma found12 : ∀ j : Fin 20, hit (240 + j.val) := by decide +kernel

private lemma found13 : ∀ j : Fin 20, hit (260 + j.val) := by decide +kernel

private lemma found14 : ∀ j : Fin 20, hit (280 + j.val) := by decide +kernel

private lemma found15 : ∀ j : Fin 20, hit (300 + j.val) := by decide +kernel

private lemma found16 : ∀ j : Fin 20, hit (320 + j.val) := by decide +kernel

private lemma found17 : ∀ j : Fin 20, hit (340 + j.val) := by decide +kernel

private lemma found18 : ∀ j : Fin 20, hit (360 + j.val) := by decide +kernel

private lemma found19 : ∀ j : Fin 20, hit (380 + j.val) := by decide +kernel

private lemma found20 : ∀ j : Fin 20, hit (400 + j.val) := by decide +kernel

private lemma found21 : ∀ j : Fin 20, hit (420 + j.val) := by decide +kernel

private lemma found22 : ∀ j : Fin 20, hit (440 + j.val) := by decide +kernel

private lemma found23 : ∀ j : Fin 20, hit (460 + j.val) := by decide +kernel

private lemma found24 : ∀ j : Fin 20, hit (480 + j.val) := by decide +kernel

private lemma found25 : ∀ j : Fin 20, hit (500 + j.val) := by decide +kernel

private lemma found26 : ∀ j : Fin 20, hit (520 + j.val) := by decide +kernel

private lemma found27 : ∀ j : Fin 20, hit (540 + j.val) := by decide +kernel

private lemma found28 : ∀ j : Fin 20, hit (560 + j.val) := by decide +kernel

private lemma found29 : ∀ j : Fin 20, hit (580 + j.val) := by decide +kernel

private lemma found30 : ∀ j : Fin 20, hit (600 + j.val) := by decide +kernel

private lemma found31 : ∀ j : Fin 20, hit (620 + j.val) := by decide +kernel

private lemma found32 : ∀ j : Fin 20, hit (640 + j.val) := by decide +kernel

private lemma found33 : ∀ j : Fin 20, hit (660 + j.val) := by decide +kernel

private lemma found34 : ∀ j : Fin 20, hit (680 + j.val) := by decide +kernel

private lemma found35 : ∀ j : Fin 20, hit (700 + j.val) := by decide +kernel

private lemma found36 : ∀ j : Fin 20, hit (720 + j.val) := by decide +kernel

private lemma found37 : ∀ j : Fin 20, hit (740 + j.val) := by decide +kernel

private lemma found38 : ∀ j : Fin 20, hit (760 + j.val) := by decide +kernel

private lemma found39 : ∀ j : Fin 20, hit (780 + j.val) := by decide +kernel

private lemma found40 : ∀ j : Fin 20, hit (800 + j.val) := by decide +kernel

private lemma found41 : ∀ j : Fin 20, hit (820 + j.val) := by decide +kernel

private lemma found42 : ∀ j : Fin 20, hit (840 + j.val) := by decide +kernel

private lemma found43 : ∀ j : Fin 20, hit (860 + j.val) := by decide +kernel

private lemma found44 : ∀ j : Fin 20, hit (880 + j.val) := by decide +kernel

private lemma found45 : ∀ j : Fin 20, hit (900 + j.val) := by decide +kernel

private lemma found46 : ∀ j : Fin 20, hit (920 + j.val) := by decide +kernel

private lemma found47 : ∀ j : Fin 20, hit (940 + j.val) := by decide +kernel

private lemma found48 : ∀ j : Fin 20, hit (960 + j.val) := by decide +kernel

private lemma found49 : ∀ j : Fin 20, hit (980 + j.val) := by decide +kernel

private lemma residuePrime (n : ℕ) (hn : n.Prime) (hl : 5 ≤ n) (hh : n < 1000) :
    ∃ i : I, p i = n := by
  have r (b : Fin 50) (a : Fin 20) : hit (20 * b.val + a.val) := by
    fin_cases b
    · exact found0 a
    · exact found1 a
    · exact found2 a
    · exact found3 a
    · exact found4 a
    · exact found5 a
    · exact found6 a
    · exact found7 a
    · exact found8 a
    · exact found9 a
    · exact found10 a
    · exact found11 a
    · exact found12 a
    · exact found13 a
    · exact found14 a
    · exact found15 a
    · exact found16 a
    · exact found17 a
    · exact found18 a
    · exact found19 a
    · exact found20 a
    · exact found21 a
    · exact found22 a
    · exact found23 a
    · exact found24 a
    · exact found25 a
    · exact found26 a
    · exact found27 a
    · exact found28 a
    · exact found29 a
    · exact found30 a
    · exact found31 a
    · exact found32 a
    · exact found33 a
    · exact found34 a
    · exact found35 a
    · exact found36 a
    · exact found37 a
    · exact found38 a
    · exact found39 a
    · exact found40 a
    · exact found41 a
    · exact found42 a
    · exact found43 a
    · exact found44 a
    · exact found45 a
    · exact found46 a
    · exact found47 a
    · exact found48 a
    · exact found49 a
  have h := r ⟨n / 20, by omega⟩ ⟨n % 20, by omega⟩
  change hit (20 * (n / 20) + n % 20) at h
  rw [show 20 * (n / 20) + n % 20 = n by omega] at h; exact ⟨_, h hl hn⟩

private def pairs (i : I) (b : Bool) : Finset (K i × K i) :=
  (data i b).image (fun z => ((z.1 : K i), (z.2 : K i)))

private lemma pairMem (i : I) (b : Bool) (x y : K i) :
    (x, y) ∈ pairs i b ↔ (x.val, y.val) ∈ data i b := by
  have h := yCert i b; constructor
  · intro e; obtain ⟨⟨a, c⟩, hd, eq⟩ := mem_image.mp e; cases eq
    have t := h.2.1 (a, c) hd; change ((a : K i).val, (c : K i).val) ∈ _
    rw [ZMod.val_natCast_of_lt t.1, ZMod.val_natCast_of_lt t.2.1]; exact hd
  · intro e; exact mem_image.mpr ⟨(x.val, y.val), e, by simp only [ZMod.natCast_zmod_val]⟩

private lemma pairSize (i : I) (b : Bool) :
    (pairs i b).card = if p i = 601 then 32 else if p i = 769 then 64 else 0 := by
  rw [pairs, card_image_of_injOn]
  · exact (yCert i b).2.2
  · intro a ha c hc e; have a' := (yCert i b).2.1 a ha; have c' := (yCert i b).2.1 c hc
    apply Prod.ext
    · have h := congrArg (fun z : K i × K i => z.1.val) e
      simpa only [ZMod.val_natCast_of_lt a'.1, ZMod.val_natCast_of_lt c'.1] using h
    · have h := congrArg (fun z : K i × K i => z.2.val) e
      simpa only [ZMod.val_natCast_of_lt a'.2.1, ZMod.val_natCast_of_lt c'.2.1] using h

private lemma fieldInfo (i : I) : (2 : K i) ≠ 0 ∧ (3 : K i) ≠ 0 := by
  have lo : ∀ i : I, 5 ≤ p i := by decide +kernel
  have ne (n : ℕ) (hn : n = 2 ∨ n = 3) : (n : K i) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    apply Nat.not_dvd_of_pos_of_lt <;> have h := lo i <;> omega
  exact ⟨ne 2 (Or.inl rfl), ne 3 (Or.inr rfl)⟩

private lemma pairTest (i : I) (b : Bool) (x y : K i) :
    let t : K i := (mult b : ℕ)
    (x, y) ∈ pairs i b ↔ y ^ 2 = abc t x ∧ test t x := by
  let t : K i := (mult b : ℕ)
  have h : t ≠ 0 := by
    cases b
    · exact one_ne_zero
    · exact (fieldInfo i).1
  have sc (a : ℕ) : ((scaleX i b a : ℕ) : K i) = t * (a : K i) := by
    rw [scaleX, ZMod.natCast_mod, Nat.cast_mul, mul_comm]
  have q := yCert i b; rw [pairMem]; constructor
  · intro e; obtain ⟨_, _, a, ha, ex⟩ := q.2.1 _ e; change x.val = scaleX i b a at ex
    have hc := q.1 a ha
    have eq : x = t * (a : K i) := by rw [← sc, ← ex, ZMod.natCast_zmod_val]
    refine ⟨?_, by rw [eq, twistTest _ _ h]; exact (xCert i ⟨a, hc.1⟩).mpr ha⟩
    have zz := (hc.2 ⟨y.val, y.val_lt⟩).mpr (by rw [← ex]; exact e)
    change (y.val : K i) ^ 2 = abc t (scaleX i b a : K i) at zz
    simpa only [ZMod.natCast_zmod_val, sc, ← eq] using zz
  · rintro ⟨hy, ht⟩; let u := x / t; have eq : t * u = x := by dsimp [u]; field_simp
    have ux := u.val_lt; have z := (twistTest t u h).mp (eq ▸ ht)
    have hx : u.val ∈ Xs i :=
      (xCert i ⟨u.val, ux⟩).mp (by simpa only [ZMod.natCast_zmod_val] using z)
    have ex : scaleX i b u.val = x.val := by
      have f := congrArg ZMod.val ((sc u.val).trans (by rw [ZMod.natCast_zmod_val, eq]))
      have hb : scaleX i b u.val < p i := Nat.mod_lt _ (primes i).pos
      rwa [ZMod.val_natCast_of_lt hb] at f
    have ytest := (q.1 _ hx).2 ⟨y.val, y.val_lt⟩; rw [← ex]; apply ytest.mp
    change ((y.val : ℕ) : K i) ^ 2 = abc t ((scaleX i b u.val : ℕ) : K i)
    rw [ex, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hy

private lemma main (i : I) (b : Bool) :
    let t : K i := (mult b : ℕ)
    let W := curve t
    let T := (0 : K i)
    ∃ hT : W.Nonsingular T T,
      ∃ S : Finset (K i × K i),
        S.card = (if p i = 601 then 32 else if p i = 769 then 64 else 0) ∧
          ∀ x y : K i,
            (x, y) ∈ S ↔
              ∃ h : W.Nonsingular x y, 8 • Point.some x y h = Point.some T T hT := by
  let t : K i := (mult b : ℕ)
  have ht : t ≠ 0 := by
    cases b
    · exact one_ne_zero
    · exact (fieldInfo i).1
  have delta := smooth t (fieldInfo i).1 (fieldInfo i).2 ht; let hT := torsN t delta
  refine ⟨hT, pairs i b, pairSize i b, ?_⟩; intro x y; refine (pairTest i b x y).trans ?_
  constructor
  · rintro ⟨eq, h⟩
    have ns :=
      (curve t).equation_iff_nonsingular_of_Δ_ne_zero delta |>.mp ((adds t x y).mpr eq)
    exact ⟨ns, (eightTest t x y (fieldInfo i).1 (fieldInfo i).2 ht ns hT).mp h⟩
  · rintro ⟨ns, eq⟩
    exact
      ⟨(adds t x y).mp ns.1,
        (eightTest t x y (fieldInfo i).1 (fieldInfo i).2 ht ns hT).mpr eq⟩

/-- **Eighth-preimages of the distinguished point on two descent curves.**
Take $Y^2=(X-1)(X^2-14X+1)$ and $Y^2=(X-2)(X^2-28X+4)$, with respective
points $(1,0)$ and $(2,0)$. For every prime $5\le p<1000$, the number of
$\mathbf F_p$-points whose eighth multiple is the distinguished point is the
same on both curves: 32 at 601, 64 at 769 and zero otherwise. The two signs
of the ordinate are counted separately, not as a single point of the projective line.

For $t=1,2$ translate $X=u+t$. The equation becomes $Y^2=u(u^2-12tu-12t^2)$.
Doubling the abscissa has numerator $(u^2+12t^2)^2$ and denominator
$4u(u^2-12tu-12t^2)$. Three doublings give a degree-32 abscissa condition.
Testing the ordinate is essential: the abscissa condition can have roots
without any rational eighth-preimage. The claim concerns only the stated reductions.

Source: Henri Cohen,
[Explicit Methods for Solving Diophantine Equations](https://swc-math.github.io/aws/2006/06CohenNotes.pdf#page=34),
§5.4, proof of Proposition 5.6, pp. 33–34. The descent gives the two curves;
the prime-field division counts are derived here without a rational rank assumption. -/
public theorem eight_division_of_the_distinguished_two_torsion_point_on_two_descent_curves
    (n : ℕ) [Fact n.Prime] (hn : 5 ≤ n) (hN : n < 1000) (b : Bool) :
    let t : ZMod n := if b then 2 else 1
    let W : WeierstrassCurve.Affine (ZMod n) := ⟨0, -12 * t, 0, -12 * t ^ 2, 0⟩
    ∃ hT : W.Nonsingular 0 0,
      ∃ S : Finset (ZMod n × ZMod n),
        S.card = (if n = 601 then 32 else if n = 769 then 64 else 0) ∧
          ∀ x y : ZMod n,
            (x, y) ∈ S ↔
              ∃ h : W.Nonsingular x y, 8 • Point.some x y h = Point.some 0 0 hT := by
  obtain ⟨i, hi⟩ := residuePrime n Fact.out hn hN; subst n; cases b
  · exact main i false
  · exact main i true


end DescentCurveEightDivision
