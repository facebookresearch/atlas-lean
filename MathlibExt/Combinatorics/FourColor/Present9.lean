/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present9.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present9Part1
public import MathlibExt.Combinatorics.FourColor.Present9Part2
public import MathlibExt.Combinatorics.FourColor.Present9Part3
public import MathlibExt.Combinatorics.FourColor.Present9Part4
public import MathlibExt.Combinatorics.FourColor.Present9Part5
public import MathlibExt.Combinatorics.FourColor.Present9Part6
public import MathlibExt.Combinatorics.FourColor.Present9Part7
public import MathlibExt.Combinatorics.FourColor.Present9Part8
public import MathlibExt.Combinatorics.FourColor.Present9Part9
public import MathlibExt.Combinatorics.FourColor.Present9Part10
public import MathlibExt.Combinatorics.FourColor.Present9Part11
public import MathlibExt.Combinatorics.FourColor.Present9Part12
public import MathlibExt.Combinatorics.FourColor.Present9Part13

/-!
# Presentation for hub size 9

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): the skeleton of the presentation script for hub size 9; its holes are
checked in the `Present9Part` modules.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- Part of a presentation script. -/
def skeleton_0 : Script :=
  (.split .hat 2 6 false false (.hole 15) (.split .hat 3 6 false false (.hole 16) (.split .hat 5 6
    true false (.hole 17) (.hole 18))))

/-- Part of a presentation script. -/
def skeleton_1 : Script :=
  (.split .spoke 3 7 false false (.hole 72) (.split .hat 7 6 true false (.hole 73) (.split .hat 8 5
    false false (.hole 74) (.split .hat 0 5 true false (.hole 75) (.split .spoke 0 6 false false
    (.hole 76) (.hole 77))))))

/-- Part of a presentation script. -/
def skeleton_2 : Script :=
  (.split .spoke 5 7 false false (.hole 82) (.split .spoke 5 6 false false (.hole 83) (.hole 84)))

/-- Part of a presentation script. -/
def skeleton_3 : Script :=
  (.split .hat 8 6 true false (.hole 91) (.split .hat 5 5 false false (.hole 92) (.split .spoke 0 7
    false false (.hole 93) (.hole 94))))

/-- Part of a presentation script. -/
def skeleton_4 : Script :=
  (.split .hat 0 5 true false (.hole 96) (.hole 97))

/-- Part of a presentation script. -/
def skeleton_5 : Script :=
  (.split .spoke 2 6 false false (.hole 106) (.split .hat 1 6 false false (.hole 107) (.split .hat
    2 6 false false (.hole 108) (.split .hat 0 6 false false (.hole 109) (.split .fan1 0 5 true
    false (.hole 110) (.split .hat 0 5 false false (.hole 111) (.hole 112)))))))

/-- Part of a presentation script. -/
def skeleton_6 : Script :=
  (.split .spoke 2 6 false false (.hole 114) (.split .hat 1 6 false false (.hole 115) (.split .hat
    2 6 false false (.hole 116) (.split .hat 3 5 false false (.hole 117) (.split .hat 4 5 false
    false (.hole 118) (.hole 119))))))

/-- Part of a presentation script. -/
def skeleton_7 : Script :=
  (.split .spoke 1 6 false false (.hole 121) (.split .spoke 2 6 false false (.hole 122) (.split
    .hat 1 6 false false (.hole 123) (.split .hat 2 6 false false (.hole 124) (.split .hat 3 6
    false false (.hole 125) (.split .hat 5 5 false false (.hole 126) (.hole 127)))))))

/-- Part of a presentation script. -/
def skeleton_8 : Script :=
  (.split .hat 6 6 false false (.hole 137) (.split .hat 0 6 false false (.hole 138) (.hole 139)))

/-- Part of a presentation script. -/
def skeleton_9 : Script :=
  (.split .hat 4 6 false false (.hole 158) (.split .hat 5 6 false false (.hole 159) (.split .hat 7
    5 false true (.split .spoke 2 6 false false (.hole 160) (.split .hat 3 6 false false (.hole
    161) (.split .hat 6 6 false false (.hole 162) (.hole 163)))) (.hole 164))))

/-- Part of a presentation script. -/
def skeleton_10 : Script :=
  (.split .hat 2 5 false false (.hole 177) (.hole 178))

/-- Part of a presentation script. -/
def skeleton_11 : Script :=
  (.split .spoke 5 6 false false (.hole 190) (.hole 191))

/-- Part of a presentation script. -/
def skeleton_12 : Script :=
  (.split .spoke 0 6 false false (.hole 193) (.hole 194))

/-- Part of a presentation script. -/
def skeleton_13 : Script :=
  (.split .hat 8 5 false false (.hole 195) (.split .hat 5 5 true false (.hole 196) (.split .hat 7 5
    true false (.hole 197) (.split .spoke 5 6 false false (.hole 198) (.split .spoke 6 6 false
    false (.hole 199) (.hole 200))))))

/-- Part of a presentation script. -/
def skeleton_14 : Script :=
  (.split .spoke 0 7 false false (.hole 210) (.split .hat 1 5 true false (.hole 211) (.split .spoke
    3 7 false false (.hole 212) (.hole 213))))

/-- Part of a presentation script. -/
def skeleton_15 : Script :=
  (.split .hat 1 5 true false (.hole 224) (.split .spoke 3 8 false false (.hole 225) (.hole 226)))

/-- Part of a presentation script. -/
def skeleton_16 : Script :=
  (.split .hat 0 5 true false (.hole 249) (.split .hat 2 5 false false (.hole 250) (.hole 251)))

/-- Part of a presentation script. -/
def skeleton_17 : Script :=
  (.split .spoke 5 6 false false (.hole 255) (.hole 256))

/-- Part of a presentation script. -/
def skeleton_18 : Script :=
  (.split .spoke 6 6 false false (.split .spoke 0 6 false false (.hole 265) (.split .spoke 1 6
    false false (.hole 266) (.split .spoke 2 6 false false (.hole 267) (.hole 268)))) (.split
    .spoke 5 5 false false (.hole 269) (.split .spoke 2 6 false false (.hole 270) (.hole 271))))

/-- Part of a presentation script. -/
def skeleton_19 : Script :=
  (.split .spoke 6 7 false false (.hole 274) (.split .hat 2 6 false false (.hole 275) (.split .hat
    0 6 false true (.split .spoke 1 6 false false (.hole 276) (.split .spoke 2 6 false false (.hole
    277) (.split .spoke 3 6 false false (.hole 278) (.split .spoke 5 6 false false (.hole 279)
    (.split .spoke 6 6 false false (.hole 280) (.hole 281)))))) (.split .spoke 5 6 false false
    (.hole 282) (.split .spoke 6 6 false false (.hole 283) (.split .spoke 0 6 false false (.hole
    284) (.hole 285)))))))

/-- Part of a presentation script. -/
def skeleton_20 : Script :=
  (.split .spoke 3 6 false false (.hole 294) (.split .spoke 6 7 false false (.hole 295) (.split
    .hat 1 5 false false (.hole 296) (.split .fan1 0 5 true false (.hole 297) (.split .spoke 5 6
    false false (.hole 298) (.split .spoke 3 5 true false (.hole 299) (.hole 300)))))))

/-- Part of a presentation script. -/
def skeleton_21 : Script :=
  (.split .spoke 5 5 true false (.split .spoke 6 6 true false (.hole 306) (.split .spoke 2 7 false
    false (.hole 307) (.split .spoke 3 6 false false (.hole 308) (.split .spoke 4 6 false false
    (.hole 309) (.split .hat 3 6 false false (.hole 310) (.split .hat 4 6 false false (.hole 311)
    (.split .hat 5 5 false false (.hole 312) (.hole 313)))))))) (.split .spoke 2 7 false false
    (.hole 314) (.split .spoke 3 6 false false (.hole 315) (.split .spoke 6 7 false false (.hole
    316) (.split .spoke 4 6 false false (.hole 317) (.split .spoke 6 6 false false (.hole 318)
    (.split .hat 4 6 false false (.hole 319) (.split .hat 5 6 false false (.hole 320) (.split .fan1
    4 5 true false (.hole 321) (.split .hat 1 5 false false (.hole 322) (.hole 323)))))))))))

/-- Part of a presentation script. -/
def skeleton_22 : Script :=
  (.split .hat 7 6 false true (.split .spoke 0 8 false false (.hole 331) (.split .spoke 2 6 false
    false (.hole 332) (.hole 333))) (.split .spoke 0 8 false false (.hole 334) (.split .spoke 2 6
    false false (.hole 335) (.split .hat 3 6 false false (.hole 336) (.split .hat 4 6 false false
    (.hole 337) (.split .fan1 2 5 true false (.hole 338) (.split .hat 2 5 false false (.hole 339)
    (.split .spoke 5 5 false false (.hole 340) (.split .spoke 6 6 true false (.hole 341) (.split
    .hat 0 6 false false (.hole 342) (.split .spoke 3 6 false false (.hole 343) (.hole
    344))))))))))))

/-- Part of a presentation script. -/
def skeleton_23 : Script :=
  (.split .spoke 4 7 false false (.hole 348) (.split .spoke 6 8 false false (.hole 349) (.split
    .spoke 0 8 false false (.hole 350) (.split .spoke 5 6 false false (.hole 351) (.split .hat 1 5
    false true (.hole 352) (.split .spoke 6 7 false false (.hole 353) (.split .spoke 0 7 false
    false (.hole 354) (.hole 355))))))))

/-- Part of a presentation script. -/
def skeleton_24 : Script :=
  (.split .spoke 2 6 false true (.split .spoke 0 7 false false (.hole 359) (.hole 360)) (.split
    .spoke 0 8 false false (.hole 361) (.split .spoke 5 5 false false (.hole 362) (.hole 363))))

/-- Part of a presentation script. -/
def skeleton_25 : Script :=
  (.split .hat 3 5 false false (.hole 373) (.split .fan1 2 5 true false (.hole 374) (.split .hat 4
    5 false false (.hole 375) (.split .fan1 4 5 true false (.hole 376) (.split .hat 5 6 false false
    (.hole 377) (.hole 378))))))

/-- Part of a presentation script. -/
def skeleton_26 : Script :=
  (.split .spoke 4 6 false false (.split .spoke 0 6 false false (.hole 406) (.split .spoke 2 6
    false false (.hole 407) (.split .spoke 6 6 false false (.hole 408) (.hole 409)))) (.split
    .spoke 0 6 false false (.hole 410) (.split .spoke 2 6 false false (.hole 411) (.split .hat 1 6
    false false (.hole 412) (.split .hat 2 6 false false (.hole 413) (.split .hat 4 5 false false
    (.hole 414) (.split .fan1 4 5 true false (.hole 415) (.split .hat 8 5 false false (.hole 416)
    (.split .hat 3 6 false false (.hole 417) (.split .fan1 2 5 true false (.hole 418) (.split .hat
    3 5 false false (.hole 419) (.hole 420))))))))))))

/-- Part of a presentation script. -/
def skeleton_27 : Script :=
  (.split .fan1 0 6 true false (.split .spoke 2 7 false false (.hole 424) (.split .spoke 4 7 false
    false (.hole 425) (.split .hat 2 5 false false (.hole 426) (.split .hat 4 5 false false (.hole
    427) (.split .spoke 2 6 false false (.hole 428) (.hole 429)))))) (.split .spoke 2 7 false false
    (.hole 430) (.split .spoke 4 7 false false (.hole 431) (.split .hat 1 5 false true (.split .hat
    2 5 false false (.hole 432) (.split .hat 3 5 false false (.hole 433) (.hole 434))) (.split .hat
    4 5 false false (.hole 435) (.split .spoke 2 6 true false (.hole 436) (.split .spoke 4 6 false
    false (.hole 437) (.split .fan1 4 5 true false (.hole 438) (.split .fan1 4 6 true false (.hole
    439) (.hole 440))))))))))

/-- Part of a presentation script. -/
def skeleton_28 : Script :=
  (.split .hat 2 6 false false (.hole 461) (.split .fan1 0 5 true false (.hole 462) (.split .fan1 3
    5 true false (.hole 463) (.split .fan1 0 6 true false (.split .spoke 1 6 false false (.hole
    464) (.split .spoke 2 6 false false (.hole 465) (.split .spoke 5 7 false false (.hole 466)
    (.split .spoke 7 7 false false (.hole 467) (.split .hat 2 5 false false (.hole 468) (.split
    .hat 1 5 true false (.hole 469) (.split .hat 3 6 false false (.hole 470) (.split .hat 8 5 false
    false (.hole 471) (.split .hat 0 6 false false (.hole 472) (.split .hat 4 5 false false (.hole
    473) (.hole 474))))))))))) (.split .spoke 2 6 false false (.hole 475) (.split .spoke 1 6 false
    false (.hole 476) (.split .spoke 5 7 false false (.hole 477) (.split .spoke 7 7 false false
    (.hole 478) (.split .hat 3 6 false false (.hole 479) (.split .hat 4 5 false false (.hole 480)
    (.split .hat 0 5 false false (.hole 481) (.split .hat 1 5 false false (.hole 482) (.split .hat
    2 5 false false (.hole 483) (.hole 484))))))))))))))

/-- Part of a presentation script. -/
def skeleton_29 : Script :=
  (.split .hat 2 6 false false (.hole 494) (.split .hat 3 6 false false (.hole 495) (.hole 496)))

/-- Part of a presentation script. -/
def skeleton_30 : Script :=
  (.split .hat 2 6 false false (.hole 507) (.hole 508))

/-- The presentation script for hub size 9, with its subtrees as holes. -/
def skeleton : Script :=
  (.split .spoke 8 5 true true (.split .spoke 7 5 true true (.split .spoke 6 5 true true (.split
    .spoke 5 5 true true (.split .spoke 4 5 true true (.split .spoke 0 5 true false (.hole 0)
    (.split .spoke 3 5 true false (.hole 1) (.split .spoke 1 7 false false (.hole 2) (.split .spoke
    2 7 false false (.hole 3) (.split .spoke 1 5 true true (.split .spoke 0 6 true false (.hole 4)
    (.split .spoke 3 8 false false (.hole 5) (.split .spoke 3 6 false true (.split .spoke 0 8 false
    false (.hole 6) (.hole 7)) (.hole 8)))) (.split .spoke 2 5 true false (.hole 9) (.split .spoke
    3 7 false false (.hole 10) (.split .spoke 0 7 false false (.hole 11) (.split .hat 4 5 true true
    (.hole 12) (.split .hat 0 5 true false (.hole 13) (.split .hat 5 5 false true (.split .hat 1 6
    false false (.hole 14) skeleton_0) (.hole 19)))))))))))) (.split .spoke 0 5 true false (.hole
    20) (.split .spoke 3 5 true true (.split .spoke 4 6 true false (.hole 21) (.split .spoke 2 5
    true false (.hole 22) (.split .spoke 1 5 true false (.hole 23) (.split .spoke 0 7 false false
    (.hole 24) (.split .spoke 1 7 false false (.hole 25) (.split .spoke 2 7 false false (.hole 26)
    (.split .spoke 0 6 false false (.hole 27) (.split .spoke 4 8 false false (.hole 28) (.hole
    29))))))))) (.split .spoke 1 5 true false (.hole 30) (.split .spoke 2 5 true false (.split
    .spoke 0 7 false false (.hole 31) (.split .spoke 1 7 false false (.hole 32) (.split .spoke 3 7
    false false (.hole 33) (.split .spoke 4 7 false false (.hole 34) (.split .hat 1 5 true false
    (.hole 35) (.split .hat 2 5 false false (.hole 36) (.hole 37))))))) (.split .spoke 0 7 false
    false (.hole 38) (.split .spoke 1 7 false false (.hole 39) (.split .spoke 2 7 false false
    (.hole 40) (.split .spoke 3 7 false false (.hole 41) (.split .spoke 4 7 false false (.hole 42)
    (.split .spoke 2 6 false false (.hole 43) (.split .spoke 0 6 false true (.hole 44) (.hole
    45))))))))))))) (.split .spoke 0 5 true false (.hole 46) (.split .spoke 4 5 true true (.split
    .spoke 3 5 true true (.split .spoke 5 6 true false (.hole 47) (.split .spoke 2 5 true false
    (.hole 48) (.split .spoke 1 5 true false (.split .spoke 0 8 false false (.hole 49) (.split .hat
    4 5 true false (.hole 50) (.split .spoke 2 8 false false (.hole 51) (.split .spoke 0 7 false
    false (.hole 52) (.split .spoke 2 6 true false (.hole 53) (.split .spoke 5 8 false false (.hole
    54) (.split .spoke 0 6 false false (.hole 55) (.hole 56)))))))) (.split .spoke 0 7 false false
    (.hole 57) (.split .spoke 1 7 false false (.hole 58) (.split .spoke 2 7 false false (.hole 59)
    (.split .hat 1 6 false false (.hole 60) (.split .hat 4 5 true false (.hole 61) (.split .spoke 0
    6 false false (.hole 62) (.hole 63)))))))))) (.split .spoke 2 5 true false (.split .spoke 1 5
    true false (.hole 64) (.split .spoke 1 7 false false (.hole 65) (.split .spoke 3 8 false false
    (.hole 66) (.split .spoke 5 8 false false (.hole 67) (.split .hat 7 5 false false (.split
    .spoke 0 7 false false (.hole 68) (.split .spoke 5 7 false false (.hole 69) (.split .hat 1 5
    true false (.hole 70) (.split .hat 2 5 false false (.hole 71) skeleton_1)))) (.split .hat 6 5
    true false (.hole 78) (.split .hat 8 6 true false (.hole 79) (.split .spoke 0 7 false false
    (.hole 80) (.split .spoke 3 7 false false (.hole 81) skeleton_2))))))))) (.split .spoke 1 5
    true false (.split .spoke 0 6 false true (.split .spoke 2 7 false false (.hole 85) (.split
    .spoke 3 7 false false (.hole 86) (.split .spoke 5 8 false false (.hole 87) (.split .spoke 5 7
    false false (.hole 88) (.split .spoke 0 8 false false (.hole 89) (.split .hat 7 5 true true
    (.split .hat 6 5 true false (.hole 90) skeleton_3) (.split .hat 7 6 true false (.hole 95)
    skeleton_4))))))) (.hole 98)) (.split .spoke 0 7 false false (.hole 99) (.split .spoke 1 7
    false false (.hole 100) (.split .spoke 2 7 false false (.hole 101) (.split .spoke 3 7 false
    false (.hole 102) (.split .spoke 5 8 false false (.hole 103) (.split .spoke 5 6 false false
    (.split .spoke 0 6 false false (.hole 104) (.split .spoke 1 6 false false (.hole 105)
    skeleton_5)) (.split .spoke 3 6 false false (.split .spoke 1 6 false false (.hole 113)
    skeleton_6) (.split .hat 4 5 true false (.hole 120) skeleton_7))))))))))) (.split .spoke 1 5
    true false (.hole 128) (.split .spoke 3 5 true true (.split .spoke 2 5 true false (.split
    .spoke 0 7 false false (.hole 129) (.split .spoke 1 7 false false (.hole 130) (.split .spoke 4
    7 false false (.hole 131) (.split .spoke 5 7 false false (.hole 132) (.split .hat 1 5 true
    false (.hole 133) (.split .hat 2 6 false false (.hole 134) (.split .hat 4 6 false false (.hole
    135) (.split .hat 5 5 true false (.hole 136) skeleton_8)))))))) (.split .spoke 0 6 false false
    (.hole 140) (.split .spoke 1 7 false false (.hole 141) (.split .spoke 2 6 false false (.hole
    142) (.split .spoke 4 7 false false (.hole 143) (.split .spoke 5 7 false false (.hole 144)
    (.split .hat 1 6 false false (.hole 145) (.split .hat 2 6 false false (.hole 146) (.split .hat
    3 5 false false (.hole 147) (.hole 148)))))))))) (.split .spoke 2 5 true false (.hole 149)
    (.split .spoke 0 6 false false (.hole 150) (.split .spoke 1 6 false false (.hole 151) (.split
    .spoke 2 7 false false (.hole 152) (.split .spoke 3 7 false false (.hole 153) (.split .spoke 4
    6 false false (.hole 154) (.split .spoke 5 6 false false (.hole 155) (.split .hat 1 6 false
    false (.hole 156) (.split .hat 2 6 false false (.hole 157) skeleton_9)))))))))))))) (.split
    .spoke 0 5 true false (.hole 165) (.split .spoke 4 5 true true (.split .spoke 3 5 true false
    (.split .spoke 2 5 true false (.hole 166) (.split .spoke 5 5 true false (.hole 167) (.split
    .spoke 1 5 true false (.split .spoke 5 7 false false (.hole 168) (.split .spoke 6 7 false false
    (.hole 169) (.split .spoke 0 6 true true (.split .spoke 2 6 true false (.hole 170) (.split
    .spoke 2 8 false false (.hole 171) (.split .hat 1 5 false false (.split .spoke 2 7 false false
    (.hole 172) (.split .hat 2 5 false false (.hole 173) (.hole 174))) (.split .fan1 0 5 true false
    (.hole 175) (.split .spoke 2 7 true false (.hole 176) skeleton_10))))) (.split .spoke 2 6 true
    false (.hole 179) (.split .spoke 0 8 false false (.hole 180) (.split .spoke 2 8 false false
    (.hole 181) (.hole 182))))))) (.split .spoke 0 7 false false (.hole 183) (.split .spoke 1 7
    false false (.hole 184) (.split .spoke 2 7 false false (.hole 185) (.split .spoke 5 7 false
    false (.hole 186) (.split .spoke 6 7 false false (.hole 187) (.split .hat 3 5 true true (.split
    .hat 4 6 true false (.hole 188) (.split .spoke 0 6 false true (.hole 189) skeleton_11)) (.split
    .hat 0 5 true false (.hole 192) (.split .hat 4 5 false true skeleton_12 skeleton_13)))))))))))
    (.split .spoke 1 5 true true (.split .spoke 2 5 true true (.split .spoke 5 7 false false (.hole
    201) (.split .hat 5 5 false true (.split .spoke 0 6 true false (.hole 202) (.split .spoke 3 8
    false false (.hole 203) (.split .spoke 5 5 false false (.split .spoke 0 7 false false (.hole
    204) (.hole 205)) (.split .spoke 6 8 false false (.hole 206) (.split .spoke 6 6 true false
    (.hole 207) (.split .spoke 0 8 false false (.hole 208) (.split .spoke 3 6 true false (.hole
    209) skeleton_14))))))) (.split .spoke 6 6 false false (.split .spoke 5 6 false false (.hole
    214) (.split .hat 7 5 false false (.split .spoke 0 8 false false (.hole 215) (.hole 216))
    (.hole 217))) (.split .spoke 5 5 true false (.hole 218) (.split .spoke 5 6 false false (.hole
    219) (.split .spoke 0 6 true false (.hole 220) (.split .spoke 3 6 true false (.hole 221)
    (.split .fan1 5 5 true false (.hole 222) (.split .spoke 0 7 false false (.hole 223)
    skeleton_15))))))))) (.split .spoke 5 5 true false (.hole 227) (.split .spoke 0 8 false false
    (.hole 228) (.split .spoke 2 7 false false (.hole 229) (.split .spoke 5 7 false false (.hole
    230) (.split .spoke 6 7 false false (.hole 231) (.split .spoke 0 6 true false (.split .spoke 3
    7 false false (.hole 232) (.split .hat 1 5 false false (.hole 233) (.hole 234))) (.split .spoke
    3 7 false false (.hole 235) (.split .spoke 0 7 false false (.split .spoke 2 6 false false
    (.hole 236) (.hole 237)) (.split .spoke 3 6 false false (.hole 238) (.hole 239)))))))))))
    (.split .spoke 2 5 true false (.split .spoke 5 5 true false (.hole 240) (.split .spoke 0 7
    false false (.hole 241) (.split .spoke 1 7 false false (.hole 242) (.split .spoke 3 8 false
    false (.hole 243) (.split .spoke 5 7 false false (.hole 244) (.split .spoke 6 7 false false
    (.hole 245) (.split .spoke 3 6 true false (.split .hat 8 5 false false (.split .spoke 1 6 false
    false (.hole 246) (.hole 247)) (.split .hat 7 5 true false (.hole 248) skeleton_16)) (.split
    .spoke 3 7 false false (.split .spoke 0 6 false false (.hole 252) (.hole 253)) (.split .spoke 1
    6 false false (.hole 254) skeleton_17))))))))) (.split .spoke 0 7 false false (.hole 257)
    (.split .spoke 1 7 false false (.hole 258) (.split .spoke 2 7 false false (.hole 259) (.split
    .spoke 3 7 false false (.hole 260) (.split .spoke 5 7 false false (.hole 261) (.split .spoke 6
    8 false false (.hole 262) (.split .hat 8 5 false true (.split .spoke 5 6 false false (.hole
    263) (.split .spoke 6 7 false false (.hole 264) skeleton_18)) (.split .hat 7 5 true false
    (.hole 272) (.split .hat 0 5 true false (.hole 273) skeleton_19)))))))))))) (.split .spoke 2 5
    true false (.hole 286) (.split .spoke 1 5 true true (.split .spoke 5 7 false false (.hole 287)
    (.split .spoke 0 6 true true (.split .spoke 2 8 false false (.hole 288) (.split .spoke 3 7
    false false (.hole 289) (.split .spoke 4 7 false false (.hole 290) (.split .hat 8 5 false false
    (.split .spoke 4 6 false false (.hole 291) (.split .spoke 6 8 false false (.hole 292) (.split
    .spoke 5 5 false false (.split .spoke 2 7 false false (.hole 293) skeleton_20) (.hole 301))))
    (.split .hat 7 5 true false (.hole 302) (.split .hat 0 5 true false (.hole 303) (.split .spoke
    6 8 false false (.hole 304) (.split .fan1 0 5 true false (.hole 305) skeleton_21))))))))
    (.split .spoke 2 8 false false (.hole 324) (.split .spoke 3 7 false false (.hole 325) (.split
    .spoke 4 8 false false (.hole 326) (.split .spoke 3 5 false false (.split .spoke 2 7 false
    false (.hole 327) (.split .spoke 4 7 false false (.hole 328) (.split .spoke 5 6 false false
    (.hole 329) (.split .spoke 6 7 false false (.hole 330) skeleton_22)))) (.split .hat 8 5 true
    false (.split .hat 7 5 true false (.hole 345) (.split .hat 0 5 true false (.hole 346) (.split
    .spoke 2 7 false false (.hole 347) skeleton_23))) (.split .spoke 5 6 false false (.hole 356)
    (.split .spoke 6 7 false false (.hole 357) (.split .spoke 2 7 false false (.hole 358)
    skeleton_24)))))))))) (.split .spoke 5 5 true false (.hole 364) (.split .spoke 3 5 true false
    (.split .spoke 0 6 false false (.hole 365) (.split .spoke 1 7 false false (.hole 366) (.split
    .spoke 2 6 false false (.hole 367) (.split .spoke 4 6 false false (.hole 368) (.split .spoke 5
    7 false false (.hole 369) (.split .spoke 6 6 false false (.hole 370) (.split .hat 1 6 false
    false (.hole 371) (.split .hat 2 6 false false (.hole 372) skeleton_25)))))))) (.split .spoke 0
    6 false false (.hole 379) (.split .spoke 1 6 false false (.hole 380) (.split .spoke 2 6 false
    false (.hole 381) (.split .spoke 3 6 false false (.hole 382) (.hole 383)))))))))))) (.split
    .spoke 0 5 true false (.hole 384) (.split .spoke 5 5 true true (.split .spoke 4 5 true false
    (.hole 385) (.split .spoke 6 5 true false (.hole 386) (.split .spoke 2 5 true false (.split
    .spoke 1 5 true false (.hole 387) (.split .spoke 3 5 true false (.hole 388) (.split .spoke 0 7
    false false (.hole 389) (.split .spoke 1 7 false false (.hole 390) (.split .spoke 3 7 false
    false (.hole 391) (.split .spoke 4 7 false false (.hole 392) (.split .spoke 6 7 false false
    (.hole 393) (.split .spoke 7 7 false false (.hole 394) (.split .hat 2 6 false true (.split
    .spoke 0 6 false false (.hole 395) (.hole 396)) (.hole 397)))))))))) (.split .spoke 3 5 true
    true (.split .spoke 0 8 false false (.hole 398) (.split .spoke 1 7 false false (.hole 399)
    (.split .spoke 2 8 false false (.hole 400) (.split .spoke 4 8 false false (.hole 401) (.split
    .spoke 1 5 false false (.split .spoke 0 7 false false (.hole 402) (.split .spoke 2 7 false
    false (.hole 403) (.split .spoke 6 7 false false (.hole 404) (.split .spoke 7 7 false false
    (.hole 405) skeleton_26)))) (.split .spoke 6 7 false false (.hole 421) (.split .spoke 7 7 false
    false (.hole 422) (.split .spoke 0 6 true true (.split .fan1 0 5 true false (.hole 423)
    skeleton_27) (.hole 441))))))))) (.split .spoke 1 5 true false (.hole 442) (.split .spoke 0 6
    false false (.hole 443) (.split .spoke 1 6 false false (.hole 444) (.split .spoke 2 6 false
    false (.hole 445) (.split .spoke 3 6 false false (.hole 446) (.split .spoke 4 6 false false
    (.hole 447) (.split .spoke 6 6 false false (.hole 448) (.hole 449)))))))))))) (.split .spoke 2
    5 true false (.hole 450) (.split .spoke 6 5 true true (.split .spoke 3 5 true false (.hole 451)
    (.split .spoke 4 5 true true (.split .spoke 1 5 true false (.hole 452) (.split .spoke 0 7 false
    false (.hole 453) (.split .spoke 1 7 false false (.hole 454) (.split .spoke 2 7 false false
    (.hole 455) (.split .spoke 3 7 false false (.hole 456) (.split .spoke 5 8 false false (.hole
    457) (.split .spoke 7 8 false false (.hole 458) (.split .spoke 0 6 false true (.hole 459)
    (.split .spoke 3 6 false false (.hole 460) skeleton_28))))))))) (.split .spoke 1 5 true false
    (.hole 485) (.split .spoke 0 6 false false (.hole 486) (.split .spoke 1 6 false false (.hole
    487) (.split .spoke 2 6 false false (.hole 488) (.split .spoke 3 6 false false (.hole 489)
    (.split .spoke 4 6 false false (.hole 490) (.split .spoke 5 6 false false (.hole 491) (.split
    .spoke 7 6 false false (.hole 492) (.split .hat 1 6 false false (.hole 493)
    skeleton_29))))))))))) (.split .spoke 1 5 true false (.hole 497) (.split .spoke 3 5 true true
    (.split .spoke 4 5 true false (.hole 498) (.split .spoke 0 6 false false (.hole 499) (.split
    .spoke 1 7 false false (.hole 500) (.split .spoke 2 6 false false (.hole 501) (.split .spoke 4
    6 false false (.hole 502) (.split .spoke 5 6 false false (.hole 503) (.split .spoke 6 6 false
    false (.hole 504) (.split .spoke 7 6 false false (.hole 505) (.split .hat 1 6 false false
    (.hole 506) skeleton_30))))))))) (.hole 509)))))))) (.hole 510))

/-- The goals of the holes of `skeleton`. -/
def holes : List ScriptGoal :=
  part1Holes ++ part2Holes ++ part3Holes ++ part4Holes ++ part5Holes ++ part6Holes ++ part7Holes ++
    part8Holes ++ part9Holes ++ part10Holes ++ part11Holes ++ part12Holes ++ part13Holes

theorem holes_holds (h : CheckHyps theRedpart theDruleFork) : ∀ g ∈ holes, g.Holds := by
  unfold holes
  refine ScriptGoal.holds_append ?_ (part13Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part12Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part11Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part10Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part9Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part8Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part7Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part6Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part5Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part4Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part3Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part2Holes_holds h)
  exact part1Holes_holds h

theorem skeleton_ok :
    checkScript theRedpart theDruleFork holes c2holes [] (Part.pcons_ 9) (Part.pcons_ 9)
      skeleton = true := by
  decide +kernel

/-- **Hub arity 9 is excluded** (Gonthier's `exclude9`): under the hypotheses `CheckHyps`, no
valid hub has arity 9. -/
theorem arity_ne (h : CheckHyps theRedpart theDruleFork) (G : Hypermap) (x : G.Dart)
    (hx : ValidHub G x) : G.arity x ≠ 9 :=
  arity_ne_of_check h (holes_holds h) c2holes_ok skeleton_ok G x hx

end MetaMathlibExt.FourColor.Present9
