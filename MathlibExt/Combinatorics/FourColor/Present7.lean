/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present7.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present7Part1
public import MathlibExt.Combinatorics.FourColor.Present7Part2
public import MathlibExt.Combinatorics.FourColor.Present7Part3
public import MathlibExt.Combinatorics.FourColor.Present7Part4
public import MathlibExt.Combinatorics.FourColor.Present7Part5
public import MathlibExt.Combinatorics.FourColor.Present7Part6
public import MathlibExt.Combinatorics.FourColor.Present7Part7
public import MathlibExt.Combinatorics.FourColor.Present7Part8
public import MathlibExt.Combinatorics.FourColor.Present7Part9
public import MathlibExt.Combinatorics.FourColor.Present7Part10
public import MathlibExt.Combinatorics.FourColor.Present7Part11
public import MathlibExt.Combinatorics.FourColor.Present7Part12
public import MathlibExt.Combinatorics.FourColor.Present7Part13
public import MathlibExt.Combinatorics.FourColor.Present7Part14
public import MathlibExt.Combinatorics.FourColor.Present7Part15
public import MathlibExt.Combinatorics.FourColor.Present7Part16
public import MathlibExt.Combinatorics.FourColor.Present7Part17
public import MathlibExt.Combinatorics.FourColor.Present7Part18
public import MathlibExt.Combinatorics.FourColor.Present7Part19
public import MathlibExt.Combinatorics.FourColor.Present7Part20
public import MathlibExt.Combinatorics.FourColor.Present7Part21

/-!
# Presentation for hub size 7

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present7.v`): the skeleton of the presentation script for hub size 7; its holes are
checked in the `Present7Part` modules.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present7

/-- Part of a presentation script. -/
def skeleton_0 : Script :=
  (.split .hat 1 5 false false (.hole 28) (.hole 29))

/-- Part of a presentation script. -/
def skeleton_1 : Script :=
  (.split .hat 5 5 true false (.hole 62) (.split .hat 3 5 true true (.hole 63) (.split .hat 6 5
    true false (.hole 64) (.split .fan1 3 5 true false (.hole 65) (.hole 66)))))

/-- Part of a presentation script. -/
def skeleton_2 : Script :=
  (.split .spoke 3 7 false false (.hole 94) (.hole 95))

/-- Part of a presentation script. -/
def skeleton_3 : Script :=
  (.split .hat 0 6 false false (.hole 97) (.split .hat 0 5 false false (.hole 98) (.hole 99)))

/-- Part of a presentation script. -/
def skeleton_4 : Script :=
  (.split .spoke 4 6 false false (.hole 103) (.split .hat 4 6 false false (.hole 104) (.hole 105)))

/-- Part of a presentation script. -/
def skeleton_5 : Script :=
  (.split .spoke 4 6 false false (.hole 112) (.hole 113))

/-- Part of a presentation script. -/
def skeleton_6 : Script :=
  (.split .spoke 5 7 false true (.hole 130) (.split .spoke 6 7 false false (.hole 131) (.split .hat
    2 6 false false (.hole 132) (.split .hat 3 6 false false (.hole 133) (.split .hat 5 5 true
    false (.hole 134) (.hole 135))))))

/-- Part of a presentation script. -/
def skeleton_7 : Script :=
  (.split .hat 3 6 false false (.hole 137) (.hole 138))

/-- Part of a presentation script. -/
def skeleton_8 : Script :=
  (.split .spoke 5 7 false false (.hole 140) (.hole 141))

/-- Part of a presentation script. -/
def skeleton_9 : Script :=
  (.split .hat 0 6 false false (.hole 143) (.hole 144))

/-- Part of a presentation script. -/
def skeleton_10 : Script :=
  (.split .hat 1 6 false false (.hole 145) (.split .hat 4 5 true false (.hole 146) (.hole 147)))

/-- Part of a presentation script. -/
def skeleton_11 : Script :=
  (.split .hat 3 5 false false (.hole 148) (.hole 149))

/-- Part of a presentation script. -/
def skeleton_12 : Script :=
  (.split .hat 1 5 true false (.hole 153) (.hole 154))

/-- Part of a presentation script. -/
def skeleton_13 : Script :=
  (.split .hat 1 5 true false (.hole 160) (.hole 161))

/-- Part of a presentation script. -/
def skeleton_14 : Script :=
  (.split .spoke 3 7 false false (.hole 181) (.split .hat 2 5 true false (.hole 182) (.split .hat 2
    6 true false (.hole 183) (.hole 184))))

/-- Part of a presentation script. -/
def skeleton_15 : Script :=
  (.split .spoke 3 7 false false (.hole 201) (.split .hat 2 6 false false (.hole 202) (.split .hat
    6 6 false false (.hole 203) (.split .fan1 3 5 true false (.hole 204) (.hole 205)))))

/-- Part of a presentation script. -/
def skeleton_16 : Script :=
  (.split .spoke 6 6 false false (.hole 212) (.split .spoke 5 6 false false (.hole 213) (.hole
    214)))

/-- Part of a presentation script. -/
def skeleton_17 : Script :=
  (.split .fan1 1 6 true false (.hole 226) (.hole 227))

/-- Part of a presentation script. -/
def skeleton_18 : Script :=
  (.split .fan1 3 5 false false (.split .spoke 1 7 false false (.hole 235) (.hole 236)) (.split
    .fan2 3 5 true false (.hole 237) (.split .spoke 4 7 false false (.hole 238) (.split .spoke 5 7
    false false (.hole 239) (.hole 240)))))

/-- Part of a presentation script. -/
def skeleton_19 : Script :=
  (.split .hat 6 6 false false (.hole 245) (.split .hat 0 6 true false (.split .fan1 6 5 true false
    (.hole 246) (.split .spoke 5 7 false false (.hole 247) (.hole 248))) (.split .spoke 5 7 false
    false (.hole 249) (.split .hat 3 6 false false (.hole 250) (.split .fan2 5 6 false false (.hole
    251) (.split .fan1 3 5 false false (.hole 252) (.hole 253)))))))

/-- Part of a presentation script. -/
def skeleton_20 : Script :=
  (.split .spoke 1 7 false false (.hole 258) (.hole 259))

/-- Part of a presentation script. -/
def skeleton_21 : Script :=
  (.split .spoke 6 7 false false (.hole 262) (.split .hat 1 5 false false (.hole 263) (.split .hat
    3 6 false false (.hole 264) (.split .hat 5 5 true false (.hole 265) (.hole 266)))))

/-- Part of a presentation script. -/
def skeleton_22 : Script :=
  (.split .spoke 4 7 false false (.hole 268) (.split .hat 3 5 false false (.hole 269) (.hole 270)))

/-- Part of a presentation script. -/
def skeleton_23 : Script :=
  (.split .hat 0 6 false false (.hole 272) (.split .hat 2 5 false false (.split .spoke 3 7 false
    false (.hole 273) (.split .spoke 4 7 false false (.hole 274) (.split .hat 3 6 false false
    (.hole 275) (.split .hat 6 6 false false (.hole 276) (.hole 277))))) (.split .fan2 6 5 true
    false (.hole 278) (.split .spoke 3 7 false false (.hole 279) (.split .spoke 4 7 false false
    (.hole 280) (.split .hat 5 6 false false (.hole 281) (.hole 282)))))))

/-- Part of a presentation script. -/
def skeleton_24 : Script :=
  (.split .spoke 3 7 false false (.hole 288) (.split .hat 5 5 false false (.hole 289) (.hole 290)))

/-- Part of a presentation script. -/
def skeleton_25 : Script :=
  (.split .hat 0 6 false false (.hole 296) (.split .hat 0 5 true false (.hole 297) (.split .fan1 6
    5 true false (.hole 298) (.split .spoke 1 7 true false (.hole 299) (.hole 300)))))

/-- Part of a presentation script. -/
def skeleton_26 : Script :=
  (.split .hat 2 5 false false (.hole 303) (.hole 304))

/-- Part of a presentation script. -/
def skeleton_27 : Script :=
  (.split .hat 4 6 false false (.hole 310) (.split .hat 6 6 false false (.hole 311) (.split .hat 0
    5 false false (.hole 312) (.split .fan1 3 5 true false (.hole 313) (.split .fan1 4 6 false
    false (.hole 314) (.hole 315))))))

/-- Part of a presentation script. -/
def skeleton_28 : Script :=
  (.split .hat 2 5 true false (.hole 323) (.split .hat 1 6 true false (.hole 324) (.hole 325)))

/-- Part of a presentation script. -/
def skeleton_29 : Script :=
  (.split .spoke 1 8 false false (.hole 340) (.split .fan1 3 5 true false (.split .hat 3 5 true
    false (.hole 341) (.hole 342)) (.split .hat 2 5 false true (.hole 343) (.hole 344))))

/-- Part of a presentation script. -/
def skeleton_30 : Script :=
  (.split .hat 2 5 false false (.hole 372) (.hole 373))

/-- Part of a presentation script. -/
def skeleton_31 : Script :=
  (.split .spoke 4 6 false false (.hole 399) (.hole 400))

/-- Part of a presentation script. -/
def skeleton_32 : Script :=
  (.split .hat 4 6 false false (.hole 402) (.split .spoke 5 6 true false (.hole 403) (.hole 404)))

/-- Part of a presentation script. -/
def skeleton_33 : Script :=
  (.split .spoke 2 7 false false (.hole 413) (.split .hat 4 6 false false (.hole 414) (.hole 415)))

/-- Part of a presentation script. -/
def skeleton_34 : Script :=
  (.split .spoke 5 6 false false (.hole 427) (.split .hat 1 5 false false (.hole 428) (.hole 429)))

/-- Part of a presentation script. -/
def skeleton_35 : Script :=
  (.split .spoke 1 6 false false (.hole 435) (.hole 436))

/-- Part of a presentation script. -/
def skeleton_36 : Script :=
  (.split .hat 4 6 false false (.hole 452) (.split .hat 0 6 false false (.hole 453) (.split .spoke
    3 6 false false (.hole 454) (.hole 455))))

/-- Part of a presentation script. -/
def skeleton_37 : Script :=
  (.split .spoke 2 6 false false (.hole 459) (.split .spoke 3 6 false false (.hole 460) (.hole
    461)))

/-- Part of a presentation script. -/
def skeleton_38 : Script :=
  (.split .hat 1 5 false false (.hole 462) (.split .fan1 1 5 true false (.hole 463) (.split .spoke
    2 6 false false (.hole 464) (.hole 465))))

/-- Part of a presentation script. -/
def skeleton_39 : Script :=
  (.split .spoke 3 6 false false (.split .spoke 4 6 false false (.hole 466) (.split .hat 6 5 true
    false (.split .spoke 6 6 false false (.hole 467) (.hole 468)) (.split .spoke 5 6 false false
    (.hole 469) (.split .spoke 2 6 true false (.hole 470) (.hole 471))))) (.split .fan1 3 5 true
    false (.hole 472) (.split .fan1 3 6 true false (.split .hat 4 5 true false (.hole 473) (.split
    .spoke 2 6 false false (.hole 474) (.hole 475))) (.split .spoke 4 6 false false (.split .spoke
    2 6 false false (.hole 476) (.hole 477)) (.split .spoke 6 6 false false (.split .hat 1 6 false
    false (.hole 478) (.split .hat 5 6 false false (.hole 479) (.hole 480))) (.split .spoke 5 6
    true false (.hole 481) (.hole 482)))))))

/-- Part of a presentation script. -/
def skeleton_40 : Script :=
  (.split .spoke 2 6 false false (.split .spoke 6 6 false false (.split .hat 1 5 false false (.hole
    483) (.split .fan1 1 5 true false (.hole 484) (.split .hat 2 5 true false (.hole 485) (.split
    .spoke 4 6 false false (.hole 486) (.split .hat 5 6 false false (.hole 487) (.split .hat 6 5
    true false (.hole 488) (.hole 489))))))) (.split .spoke 5 6 true false (.hole 490) (.hole
    491))) (.split .spoke 3 6 false true (.split .fan1 3 5 true false (.hole 492) (.split .hat 2 6
    false false (.hole 493) (.split .hat 6 5 false false (.hole 494) (.hole 495)))) (.hole 496)))

/-- Part of a presentation script. -/
def skeleton_41 : Script :=
  (.split .spoke 2 7 false false (.hole 497) (.split .spoke 4 6 false false (.hole 498) (.split
    .spoke 5 6 false false (.hole 499) (.split .hat 5 5 true false (.hole 500) (.split .spoke 2 6
    false false (.hole 501) (.split .hat 1 5 false false (.hole 502) (.hole 503)))))))

/-- Part of a presentation script. -/
def skeleton_42 : Script :=
  (.split .fan1 6 5 true false (.hole 504) (.split .spoke 5 6 false false (.split .spoke 4 6 false
    false (.hole 505) (.hole 506)) (.hole 507)))

/-- Part of a presentation script. -/
def skeleton_43 : Script :=
  (.split .hat 4 5 true false (.hole 508) (.split .spoke 6 6 false false (.split .spoke 2 6 true
    false (.hole 509) (.split .spoke 4 6 false false (.hole 510) (.hole 511))) (.split .fan1 6 5
    true false (.hole 512) (.split .spoke 5 6 false false (.split .spoke 2 7 false false (.hole
    513) (.hole 514)) (.hole 515)))))

/-- Part of a presentation script. -/
def skeleton_44 : Script :=
  (.split .hat 5 5 true false (.hole 516) (.split .spoke 5 6 true false (.hole 517) (.split .spoke
    6 6 false false (.hole 518) (.hole 519))))

/-- Part of a presentation script. -/
def skeleton_45 : Script :=
  (.split .fan1 1 5 true false (.split .hat 1 6 true false (.hole 521) (.split .spoke 2 7 false
    false (.hole 522) (.split .hat 6 6 false false (.hole 523) (.split .spoke 2 6 false false
    (.split .hat 4 6 false false (.hole 524) (.split .spoke 5 6 true false (.split .spoke 3 6 true
    false (.hole 525) (.hole 526)) (.hole 527))) (.hole 528))))) (.split .spoke 2 7 false false
    (.hole 529) (.split .hat 2 5 true false (.hole 530) (.split .hat 6 6 false false (.hole 531)
    (.split .spoke 2 6 false false (.split .spoke 5 6 true false (.hole 532) (.hole 533)) (.hole
    534))))))

/-- Part of a presentation script. -/
def skeleton_46 : Script :=
  (.split .spoke 2 6 true true (.hole 536) (.split .spoke 6 6 false false (.hole 537) (.split .fan1
    6 5 true false (.hole 538) (.split .spoke 5 6 true false (.hole 539) (.split .spoke 2 7 false
    false (.hole 540) (.hole 541))))))

/-- Part of a presentation script. -/
def skeleton_47 : Script :=
  (.split .spoke 1 6 false false (.hole 550) (.split .spoke 2 7 false false (.hole 551) (.split
    .spoke 2 6 false false (.hole 552) (.hole 553))))

/-- Part of a presentation script. -/
def skeleton_48 : Script :=
  (.split .spoke 6 6 false false (.hole 558) (.hole 559))

/-- Part of a presentation script. -/
def skeleton_49 : Script :=
  (.split .spoke 1 6 false false (.split .spoke 2 6 false false (.hole 564) (.hole 565)) (.split
    .spoke 2 7 false false (.hole 566) (.split .spoke 3 6 true true (.split .spoke 5 7 false false
    (.hole 567) (.hole 568)) (.split .spoke 2 6 false false (.hole 569) (.hole 570)))))

/-- Part of a presentation script. -/
def skeleton_50 : Script :=
  (.split .spoke 5 6 true false (.hole 572) (.hole 573))

/-- Part of a presentation script. -/
def skeleton_51 : Script :=
  (.split .spoke 4 6 false false (.hole 574) (.split .spoke 5 7 false false (.hole 575) (.split
    .spoke 1 6 false false (.hole 576) (.split .hat 6 6 false false (.hole 577) (.hole 578)))))

/-- Part of a presentation script. -/
def skeleton_52 : Script :=
  (.split .spoke 5 7 false false (.hole 579) (.split .hat 6 5 false true (.split .spoke 4 6 false
    true (.split .hat 2 5 false false (.split .spoke 6 6 false false (.hole 580) (.hole 581))
    (.split .spoke 1 6 false false (.hole 582) (.hole 583))) (.split .spoke 3 6 false false (.split
    .spoke 1 6 false false (.hole 584) (.split .spoke 2 6 true false (.hole 585) (.hole 586)))
    (.split .fan1 4 5 false false (.split .spoke 6 6 false false (.hole 587) (.hole 588)) (.split
    .fan1 3 5 true false (.hole 589) (.split .hat 0 5 false false (.hole 590) (.hole 591))))))
    (.split .hat 2 5 true false (.split .spoke 2 6 true true (.split .spoke 1 6 false false (.split
    .spoke 3 6 false false (.hole 592) (.split .spoke 6 6 false false (.split .spoke 4 6 false
    false (.hole 593) (.split .hat 3 6 false false (.hole 594) (.hole 595))) (.hole 596))) (.hole
    597)) (.split .spoke 1 6 false false (.split .fan1 2 5 true false (.hole 598) (.split .spoke 3
    6 false false (.hole 599) (.hole 600))) (.split .spoke 3 6 false true (.hole 601) (.hole
    602)))) (.split .hat 0 5 false false (.hole 603) (.split .spoke 6 6 false false (.split .spoke
    3 6 false false (.hole 604) (.hole 605)) (.split .fan1 6 6 true false (.hole 606) (.split
    .spoke 5 6 true false (.hole 607) (.split .spoke 2 6 false false (.hole 608) (.split .hat 3 6
    false false (.hole 609) (.hole 610))))))))))

/-- Part of a presentation script. -/
def skeleton_53 : Script :=
  (.split .spoke 5 6 true false (.hole 617) (.hole 618))

/-- Part of a presentation script. -/
def skeleton_54 : Script :=
  (.split .spoke 6 6 false false (.hole 622) (.hole 623))

/-- Part of a presentation script. -/
def skeleton_55 : Script :=
  (.split .spoke 6 6 false false (.hole 625) (.split .fan1 6 5 true false (.hole 626) (.split
    .spoke 3 7 false false (.hole 627) (.hole 628))))

/-- Part of a presentation script. -/
def skeleton_56 : Script :=
  (.split .spoke 2 6 false true (.split .spoke 4 6 false false (.hole 632) (.split .spoke 5 7 false
    false (.hole 633) (.split .spoke 5 6 false false (.hole 634) (.hole 635)))) (.split .spoke 5 6
    false false (.hole 636) (.split .hat 4 5 false false (.hole 637) (.hole 638))))

/-- Part of a presentation script. -/
def skeleton_57 : Script :=
  (.split .hat 2 6 false false (.hole 652) (.split .hat 3 6 false false (.hole 653) (.hole 654)))

/-- Part of a presentation script. -/
def skeleton_58 : Script :=
  (.split .fan1 1 5 true false (.split .hat 1 5 true false (.hole 660) (.split .fan1 2 5 true false
    (.hole 661) (.split .spoke 3 7 false false (.hole 662) (.split .spoke 5 6 false false (.hole
    663) (.split .spoke 6 6 false false (.hole 664) (.split .spoke 4 6 false false (.hole 665)
    (.hole 666))))))) (.split .fan1 2 5 false false (.split .spoke 0 7 false false (.hole 667)
    (.split .spoke 3 7 false false (.hole 668) (.split .spoke 5 6 false false (.hole 669) (.split
    .fan1 1 6 true false (.hole 670) (.split .fan1 2 6 true false (.split .hat 3 5 true false
    (.hole 671) (.split .spoke 4 6 false false (.hole 672) (.split .spoke 6 6 false false (.hole
    673) (.hole 674)))) (.split .fan1 5 5 true false (.hole 675) (.split .spoke 4 6 false false
    (.hole 676) (.split .hat 6 5 false false (.hole 677) (.split .hat 3 6 false false (.hole 678)
    (.split .hat 3 5 true false (.hole 679) (.hole 680))))))))))) (.split .hat 3 5 true false
    (.hole 681) (.split .spoke 5 6 false false (.hole 682) (.split .spoke 0 7 false false (.hole
    683) (.split .spoke 4 6 false false (.hole 684) (.split .spoke 6 6 false false (.hole 685)
    (.hole 686))))))))

/-- Part of a presentation script. -/
def skeleton_59 : Script :=
  (.split .spoke 0 7 false true (.hole 691) (.split .spoke 3 7 false false (.hole 692) (.split
    .spoke 5 6 false false (.split .spoke 4 6 false false (.hole 693) (.split .spoke 6 6 false
    false (.hole 694) (.split .hat 1 6 false false (.hole 695) (.split .hat 3 6 false false (.hole
    696) (.split .fan1 4 5 true false (.split .hat 1 5 false false (.hole 697) (.hole 698)) (.split
    .fan1 6 5 true false (.split .hat 1 5 false false (.hole 699) (.split .hat 2 6 false false
    (.hole 700) (.hole 701))) (.split .hat 1 5 false true (.hole 702) (.split .hat 3 5 false false
    (.hole 703) (.split .fan1 3 5 false false (.hole 704) (.hole 705)))))))))) (.split .hat 5 5
    false true (.split .fan1 2 5 true false (.split .spoke 6 6 false false (.hole 706) (.split .hat
    0 6 false false (.hole 707) (.split .hat 2 6 false false (.hole 708) (.hole 709)))) (.split
    .hat 3 6 false false (.hole 710) (.split .spoke 4 6 false true (.hole 711) (.split .fan1 4 5
    true false (.hole 712) (.split .hat 1 6 false false (.hole 713) (.split .hat 6 5 false false
    (.hole 714) (.hole 715))))))) (.hole 716)))))

/-- Part of a presentation script. -/
def skeleton_60 : Script :=
  (.split .spoke 1 7 false false (.hole 723) (.split .spoke 6 6 false false (.hole 724) (.split
    .hat 6 5 true false (.hole 725) (.split .spoke 1 6 false false (.hole 726) (.split .hat 1 6
    false false (.hole 727) (.hole 728))))))

/-- Part of a presentation script. -/
def skeleton_61 : Script :=
  (.split .spoke 5 6 false false (.hole 731) (.split .spoke 0 7 false false (.hole 732) (.hole
    733)))

/-- Part of a presentation script. -/
def skeleton_62 : Script :=
  (.split .spoke 5 6 false false (.hole 734) (.split .hat 5 5 false true (.split .spoke 0 7 false
    false (.hole 735) (.split .hat 2 6 false false (.hole 736) (.hole 737))) (.hole 738)))

/-- Part of a presentation script. -/
def skeleton_63 : Script :=
  (.split .spoke 2 7 false false (.hole 744) (.split .hat 5 6 false false (.hole 745) (.split .hat
    5 5 true false (.hole 746) (.hole 747))))

/-- Part of a presentation script. -/
def skeleton_64 : Script :=
  (.split .spoke 1 7 false false (.hole 752) (.split .hat 2 6 false false (.hole 753) (.split .hat
    6 6 false false (.hole 754) (.hole 755))))

/-- Part of a presentation script. -/
def skeleton_65 : Script :=
  (.split .spoke 6 6 false false (.hole 759) (.split .hat 2 6 false false (.hole 760) (.split .hat
    6 6 false false (.hole 761) (.split .hat 2 5 false true (.hole 762) (.split .hat 6 5 false
    false (.hole 763) (.split .hat 1 5 true false (.hole 764) (.split .hat 3 6 false false (.hole
    765) (.split .hat 5 6 false false (.hole 766) (.hole 767)))))))))

/-- Part of a presentation script. -/
def skeleton_66 : Script :=
  (.split .hat 2 6 false false (.hole 776) (.split .hat 2 5 true false (.hole 777) (.hole 778)))

/-- The presentation script for hub size 7, with its subtrees as holes. -/
def skeleton : Script :=
  (.split .spoke 0 5 true true (.split .spoke 1 5 true true (.split .spoke 2 5 true true (.split
    .spoke 3 5 true false (.hole 0) (.split .spoke 6 5 true false (.hole 1) (.split .spoke 3 6
    false true (.split .spoke 6 6 false false (.split .hat 5 5 true false (.split .spoke 4 7 false
    true (.hole 2) (.split .spoke 5 7 false false (.hole 3) (.split .spoke 3 7 false true (.split
    .spoke 3 8 false true (.hole 4) (.hole 5)) (.split .spoke 6 7 false false (.hole 6) (.split
    .hat 4 5 true false (.hole 7) (.hole 8)))))) (.split .spoke 4 7 false true (.hole 9) (.split
    .spoke 5 7 false false (.hole 10) (.split .spoke 4 5 false true (.split .spoke 5 6 false false
    (.hole 11) (.split .spoke 5 5 false false (.split .spoke 4 6 false false (.hole 12) (.split
    .hat 5 6 false false (.hole 13) (.split .fan1 4 6 false false (.hole 14) (.hole 15)))) (.hole
    16))) (.hole 17))))) (.split .spoke 5 5 true false (.hole 18) (.split .hat 0 5 true false
    (.hole 19) (.split .spoke 4 5 true false (.hole 20) (.split .spoke 5 7 false false (.hole 21)
    (.split .hat 2 5 true false (.hole 22) (.split .hat 2 6 true false (.hole 23) (.split .hat 0 6
    true false (.hole 24) (.split .spoke 5 6 false false (.hole 25) (.split .hat 6 5 true false
    (.hole 26) (.split .spoke 4 6 true false (.hole 27) skeleton_0))))))))))) (.hole 30)))) (.split
    .spoke 6 5 true false (.hole 31) (.split .spoke 3 5 true true (.split .spoke 2 6 true false
    (.hole 32) (.split .spoke 4 5 false false (.split .spoke 6 6 true false (.split .spoke 5 5 true
    false (.hole 33) (.split .spoke 5 6 true false (.hole 34) (.split .spoke 4 7 false false (.hole
    35) (.hole 36)))) (.split .spoke 4 8 false false (.hole 37) (.split .spoke 5 5 true false
    (.split .spoke 4 7 false false (.hole 38) (.split .spoke 4 6 false false (.hole 39) (.hole
    40))) (.split .spoke 4 7 false false (.hole 41) (.split .hat 1 5 false false (.split .spoke 4 6
    false false (.hole 42) (.hole 43)) (.hole 44)))))) (.split .spoke 5 5 true false (.hole 45)
    (.split .spoke 5 6 false true (.split .spoke 6 6 true false (.hole 46) (.hole 47)) (.hole
    48))))) (.split .spoke 5 5 true false (.hole 49) (.split .spoke 4 5 true false (.split .spoke 2
    6 false true (.split .spoke 6 6 false false (.split .spoke 3 6 true true (.split .hat 1 5 true
    false (.hole 50) (.split .spoke 5 6 false false (.hole 51) (.hole 52))) (.split .spoke 5 6 true
    false (.hole 53) (.split .spoke 3 7 false true (.split .spoke 5 7 false false (.hole 54)
    (.split .spoke 2 7 false false (.hole 55) (.hole 56))) (.split .spoke 5 7 false false (.hole
    57) (.split .hat 1 5 false false (.hole 58) (.split .hat 2 5 true false (.hole 59) (.split .hat
    0 5 true false (.hole 60) (.split .hat 4 5 true true (.hole 61) skeleton_1)))))))) (.split
    .spoke 5 6 true false (.hole 67) (.split .spoke 3 6 false false (.hole 68) (.hole 69)))) (.hole
    70)) (.split .spoke 2 6 true true (.split .spoke 3 6 false true (.split .spoke 6 6 false false
    (.split .spoke 4 7 false false (.hole 71) (.split .spoke 5 7 false false (.hole 72) (.split
    .hat 5 6 false false (.hole 73) (.split .hat 1 5 false false (.split .spoke 3 7 false false
    (.hole 74) (.hole 75)) (.hole 76))))) (.split .spoke 5 6 false false (.hole 77) (.hole 78)))
    (.split .hat 3 5 true false (.hole 79) (.split .spoke 4 6 false false (.split .spoke 6 7 false
    false (.hole 80) (.split .spoke 4 7 false false (.split .spoke 6 6 false false (.hole 81)
    (.hole 82)) (.split .hat 4 5 false true (.hole 83) (.hole 84)))) (.hole 85)))) (.split .spoke 6
    6 true false (.hole 86) (.split .spoke 4 7 false false (.hole 87) (.split .hat 1 5 false false
    (.split .spoke 2 7 false true (.split .spoke 3 6 false false (.hole 88) (.split .spoke 4 6
    false false (.hole 89) (.hole 90))) (.split .spoke 6 7 false false (.hole 91) (.split .hat 2 5
    true true (.split .hat 1 6 true false (.hole 92) (.split .hat 3 5 true true (.split .spoke 3 6
    true false (.hole 93) skeleton_2) (.split .hat 6 5 true false (.hole 96) skeleton_3))) (.split
    .hat 0 5 true false (.hole 100) (.split .spoke 3 7 false false (.hole 101) (.split .spoke 5 7
    false false (.hole 102) skeleton_4)))))) (.split .hat 2 5 true false (.hole 106) (.split .hat 0
    5 true false (.hole 107) (.split .spoke 3 6 false true (.hole 108) (.split .spoke 5 6 false
    false (.hole 109) (.split .hat 3 5 true true (.hole 110) (.split .hat 6 5 true false (.hole
    111) skeleton_5))))))))))))))) (.split .spoke 6 5 true false (.hole 114) (.split .spoke 2 5
    true true (.split .spoke 3 5 true false (.hole 115) (.split .spoke 4 5 true true (.split .spoke
    5 5 true false (.hole 116) (.split .spoke 5 6 false true (.split .spoke 6 6 false false (.split
    .spoke 1 6 true true (.split .spoke 3 6 true false (.hole 117) (.split .hat 1 5 false false
    (.hole 118) (.split .fan1 1 5 true false (.hole 119) (.split .hat 2 5 false false (.hole 120)
    (.split .fan1 1 6 true false (.hole 121) (.split .spoke 3 7 false false (.split .spoke 3 8
    false false (.hole 122) (.hole 123)) (.hole 124))))))) (.split .spoke 3 6 true false (.hole
    125) (.split .spoke 1 7 false true (.split .spoke 3 8 false false (.hole 126) (.split .spoke 3
    7 false false (.split .spoke 1 8 false false (.hole 127) (.split .hat 1 6 false false (.hole
    128) (.split .hat 4 6 false false (.hole 129) skeleton_6))) (.split .spoke 1 8 false false
    (.split .fan1 3 5 true false (.split .spoke 6 7 false false (.hole 136) skeleton_7) (.split
    .hat 4 6 false false (.hole 139) skeleton_8)) (.split .spoke 5 7 false false (.split .spoke 6 7
    false false (.hole 142) skeleton_9) (.split .hat 5 5 true false skeleton_10 skeleton_11)))))
    (.split .spoke 3 7 false false (.hole 150) (.split .spoke 5 7 false true (.split .spoke 6 7
    false false (.hole 151) (.split .hat 0 6 false false (.hole 152) (.split .hat 0 5 false false
    skeleton_12 (.hole 155)))) (.split .spoke 6 7 false false (.hole 156) (.split .hat 5 5 true
    true (.split .hat 1 5 true false (.hole 157) (.hole 158)) (.split .hat 0 5 true false (.hole
    159) skeleton_13)))))))) (.split .spoke 1 7 false false (.split .spoke 3 8 false false (.hole
    162) (.split .spoke 3 6 true false (.hole 163) (.split .hat 0 5 true false (.hole 164) (.split
    .spoke 3 7 false false (.hole 165) (.split .spoke 5 7 false false (.hole 166) (.split .hat 6 5
    true false (.hole 167) (.split .hat 1 5 false false (.hole 168) (.hole 169)))))))) (.split .hat
    0 5 true false (.split .spoke 1 6 true false (.hole 170) (.split .spoke 3 6 true false (.hole
    171) (.split .hat 1 6 true false (.hole 172) (.split .hat 2 5 true false (.hole 173) (.split
    .fan1 6 5 true false (.hole 174) (.hole 175)))))) (.split .spoke 3 6 true false (.hole 176)
    (.split .spoke 1 6 false false (.split .spoke 3 8 false false (.hole 177) (.split .spoke 5 7
    false false (.hole 178) (.split .hat 6 5 true false (.hole 179) (.split .hat 1 5 true false
    (.hole 180) skeleton_14)))) (.hole 185)))))) (.split .spoke 6 6 false false (.hole 186) (.split
    .spoke 1 6 true false (.hole 187) (.split .spoke 3 6 true false (.hole 188) (.split .hat 5 5
    true false (.hole 189) (.split .hat 6 5 true false (.hole 190) (.split .hat 0 5 true false
    (.hole 191) (.hole 192))))))))) (.split .spoke 5 5 true false (.hole 193) (.split .spoke 1 6
    true false (.split .spoke 3 6 false true (.split .hat 1 5 false true (.split .spoke 5 8 false
    false (.hole 194) (.split .spoke 6 7 false false (.hole 195) (.split .fan1 1 5 true false
    (.hole 196) (.split .hat 6 5 true false (.hole 197) (.split .spoke 5 7 false false (.hole 198)
    (.split .hat 0 5 true false (.hole 199) (.split .spoke 6 6 false false (.hole 200)
    skeleton_15))))))) (.split .fan1 1 5 true false (.hole 206) (.split .spoke 4 6 false true
    (.split .fan1 1 6 true false (.hole 207) (.split .spoke 6 7 false false (.hole 208) (.split
    .hat 2 6 false false (.hole 209) (.split .hat 0 5 true false (.hole 210) (.split .hat 0 6 true
    false (.hole 211) skeleton_16))))) (.split .fan1 1 6 true false (.hole 215) (.split .spoke 5 6
    true false (.split .hat 5 5 true false (.hole 216) (.split .spoke 6 6 false false (.hole 217)
    (.hole 218))) (.hole 219)))))) (.split .spoke 6 6 false false (.hole 220) (.split .hat 3 5 true
    false (.hole 221) (.split .hat 0 5 true false (.hole 222) (.split .spoke 4 6 false true (.split
    .spoke 5 6 false false (.split .fan1 1 5 true false (.hole 223) (.split .hat 3 6 true true
    (.hole 224) (.split .hat 0 6 true false (.hole 225) skeleton_17))) (.hole 228)) (.hole
    229)))))) (.split .spoke 4 6 false true (.split .spoke 3 6 false true (.split .spoke 5 6 false
    false (.split .spoke 6 7 false false (.hole 230) (.split .spoke 6 6 false false (.split .spoke
    1 8 false false (.hole 231) (.split .spoke 3 7 false false (.hole 232) (.split .hat 3 6 false
    false (.hole 233) (.split .hat 0 6 false false (.hole 234) skeleton_18)))) (.split .hat 0 5
    true false (.hole 241) (.split .spoke 1 8 false false (.hole 242) (.split .spoke 3 7 false
    false (.hole 243) (.split .spoke 5 8 false false (.hole 244) skeleton_19)))))) (.split .spoke 6
    6 false false (.split .spoke 1 8 false false (.hole 254) (.split .hat 6 5 true false (.split
    .spoke 3 7 false false (.hole 255) (.split .spoke 4 7 false false (.hole 256) (.split .hat 3 6
    false false (.hole 257) skeleton_20))) (.split .spoke 1 7 false false (.split .spoke 3 7 false
    false (.hole 260) (.split .spoke 4 7 false false (.hole 261) skeleton_21)) (.split .hat 1 5
    true false (.split .spoke 3 7 false false (.hole 267) skeleton_22) (.split .spoke 6 7 false
    false (.hole 271) skeleton_23))))) (.split .hat 0 5 true false (.hole 283) (.split .spoke 1 8
    false false (.hole 284) (.split .hat 6 6 false false (.hole 285) (.split .hat 6 5 true false
    (.hole 286) (.split .spoke 1 7 false false (.hole 287) skeleton_24))))))) (.split .hat 3 5 true
    true (.split .fan1 3 5 true false (.hole 291) (.split .spoke 6 7 false false (.hole 292)
    (.split .spoke 5 6 false false (.split .spoke 6 6 false false (.hole 293) (.split .spoke 4 8
    false false (.hole 294) (.split .hat 4 6 false false (.hole 295) skeleton_25))) (.split .spoke
    6 6 false false (.split .spoke 1 7 true false (.hole 301) (.split .spoke 4 7 false false (.hole
    302) skeleton_26)) (.hole 305))))) (.split .spoke 6 7 false false (.hole 306) (.split .spoke 1
    7 false false (.split .spoke 6 6 false false (.split .spoke 5 6 false false (.hole 307) (.split
    .spoke 4 7 false false (.hole 308) (.split .hat 2 5 false false (.hole 309) skeleton_27)))
    (.split .spoke 5 8 false false (.hole 316) (.split .spoke 5 6 true false (.split .spoke 4 7
    false false (.hole 317) (.hole 318)) (.hole 319)))) (.split .spoke 5 6 false false (.hole 320)
    (.split .spoke 6 6 false false (.split .spoke 4 7 false false (.hole 321) (.split .hat 1 5 true
    false (.hole 322) skeleton_28)) (.split .hat 1 5 true false (.hole 326) (.hole 327))))))))
    (.split .spoke 5 6 false false (.hole 328) (.split .hat 5 5 true false (.split .spoke 1 8 false
    false (.hole 329) (.split .spoke 3 7 false false (.hole 330) (.hole 331))) (.split .hat 4 5
    false true (.split .spoke 3 6 true true (.split .spoke 6 6 true false (.hole 332) (.split
    .spoke 1 7 false false (.hole 333) (.hole 334))) (.split .spoke 6 7 false true (.hole 335)
    (.split .hat 6 5 true false (.split .spoke 3 7 false false (.hole 336) (.hole 337)) (.split
    .spoke 3 7 false false (.hole 338) (.split .spoke 6 6 true false (.hole 339) skeleton_29)))))
    (.split .hat 6 5 false false (.hole 345) (.split .spoke 3 6 true false (.hole 346) (.split
    .spoke 6 7 false false (.hole 347) (.hole 348)))))))))))) (.split .spoke 5 5 true false (.hole
    349) (.split .spoke 3 5 true true (.split .spoke 4 5 true false (.hole 350) (.split .spoke 4 6
    false true (.split .spoke 6 6 false false (.split .hat 2 5 true false (.split .spoke 1 6 false
    true (.split .spoke 1 7 true false (.hole 351) (.split .spoke 2 6 false false (.hole 352)
    (.split .spoke 6 7 false false (.hole 353) (.split .hat 3 5 false false (.hole 354) (.hole
    355))))) (.hole 356)) (.split .spoke 1 7 false true (.split .spoke 2 6 false false (.hole 357)
    (.split .spoke 6 7 false false (.hole 358) (.split .hat 3 5 false false (.hole 359) (.hole
    360)))) (.split .spoke 2 7 false false (.hole 361) (.split .hat 1 5 false true (.split .hat 3 5
    false false (.hole 362) (.split .spoke 1 6 true false (.hole 363) (.split .spoke 2 6 false
    false (.hole 364) (.hole 365)))) (.hole 366))))) (.split .spoke 5 6 true false (.split .spoke 2
    6 false false (.split .spoke 1 6 false false (.split .spoke 2 7 false false (.hole 367) (.split
    .hat 3 5 true false (.hole 368) (.split .spoke 1 7 false false (.hole 369) (.split .hat 1 6
    false false (.hole 370) (.split .hat 1 5 true false (.hole 371) skeleton_30))))) (.hole 374))
    (.hole 375)) (.split .spoke 2 6 false false (.split .spoke 1 6 false false (.split .hat 0 5
    false false (.hole 376) (.split .fan1 6 5 true false (.hole 377) (.split .hat 1 5 false false
    (.hole 378) (.hole 379)))) (.hole 380)) (.split .spoke 1 6 true false (.hole 381) (.split .hat
    3 6 false false (.hole 382) (.split .fan1 2 5 true false (.hole 383) (.split .hat 3 5 false
    false (.hole 384) (.hole 385)))))))) (.split .spoke 6 6 false false (.hole 386) (.split .spoke
    5 6 true false (.hole 387) (.split .hat 4 5 false true (.split .spoke 1 7 false true (.hole
    388) (.split .hat 0 6 false false (.hole 389) (.hole 390))) (.hole 391)))))) (.split .spoke 4 5
    true false (.hole 392) (.split .hat 3 5 true true (.split .spoke 1 7 false true (.split .spoke
    3 7 false false (.hole 393) (.split .spoke 6 7 false false (.hole 394) (.split .spoke 2 6 true
    false (.split .spoke 4 7 false false (.hole 395) (.split .spoke 5 8 false false (.hole 396)
    (.split .hat 6 6 false false (.hole 397) (.split .spoke 3 6 false false (.split .spoke 5 7
    false false (.hole 398) skeleton_31) (.split .spoke 4 6 false false (.hole 401)
    skeleton_32))))) (.split .spoke 4 7 false false (.hole 405) (.split .spoke 6 6 false false
    (.split .spoke 2 7 false false (.hole 406) (.split .spoke 3 6 false false (.hole 407) (.split
    .spoke 4 6 false false (.hole 408) (.hole 409)))) (.split .spoke 5 8 false false (.hole 410)
    (.split .spoke 3 6 false false (.hole 411) (.split .spoke 5 6 true false (.hole 412)
    skeleton_33)))))))) (.split .spoke 6 7 false false (.split .hat 5 5 true false (.hole 416)
    (.split .spoke 3 7 false false (.hole 417) (.split .spoke 4 7 false false (.hole 418) (.split
    .spoke 3 6 false false (.hole 419) (.split .spoke 2 6 true false (.hole 420) (.hole 421))))))
    (.split .spoke 3 7 false true (.split .spoke 6 6 false false (.split .spoke 1 6 false false
    (.hole 422) (.split .spoke 2 7 false false (.hole 423) (.split .spoke 5 7 false false (.hole
    424) (.split .spoke 2 6 false false (.hole 425) (.split .spoke 4 7 false false (.hole 426)
    skeleton_34))))) (.split .spoke 5 7 false false (.hole 430) (.split .spoke 5 6 false false
    (.hole 431) (.split .fan1 6 5 true false (.hole 432) (.split .hat 6 5 true false (.hole 433)
    (.split .spoke 4 6 false false (.hole 434) skeleton_35)))))) (.split .spoke 4 7 false false
    (.split .hat 5 5 true false (.hole 437) (.split .spoke 6 6 false false (.split .spoke 2 7 false
    false (.hole 438) (.split .spoke 3 6 true false (.hole 439) (.hole 440))) (.split .spoke 5 6
    false false (.split .hat 1 5 false false (.hole 441) (.hole 442)) (.split .spoke 2 7 false
    false (.hole 443) (.split .spoke 1 6 false false (.hole 444) (.hole 445)))))) (.split .spoke 5
    7 false true (.split .spoke 2 7 false false (.hole 446) (.split .spoke 6 6 false false (.split
    .spoke 3 6 false false (.split .spoke 1 6 false false (.hole 447) (.hole 448)) (.hole 449))
    (.split .fan1 6 5 true false (.hole 450) (.split .hat 2 5 true false (.hole 451)
    skeleton_36)))) (.split .hat 0 5 false true (.split .spoke 2 7 false false (.split .hat 5 5
    true false (.hole 456) (.split .spoke 4 6 false false (.hole 457) (.hole 458))) (.split .hat 4
    6 false false (.split .spoke 1 6 false false skeleton_37 skeleton_38) (.split .spoke 1 6 false
    true skeleton_39 skeleton_40))) (.split .spoke 1 6 false true (.split .spoke 3 6 false false
    (.split .spoke 6 6 false false skeleton_41 skeleton_42) (.split .hat 1 5 true false skeleton_43
    skeleton_44)) (.split .hat 1 5 false false (.split .hat 5 5 true false (.hole 520) skeleton_45)
    (.split .fan1 1 5 true false (.hole 535) skeleton_46))))))))) (.split .hat 5 5 true false
    (.hole 542) (.split .hat 1 5 false true (.split .spoke 6 7 false true (.split .spoke 1 7 false
    false (.hole 543) (.hole 544)) (.split .spoke 3 7 false true (.split .spoke 1 7 false false
    (.hole 545) (.split .spoke 2 8 false false (.hole 546) (.split .spoke 5 7 false false (.hole
    547) (.split .hat 2 6 false false (.hole 548) (.split .hat 6 6 false false (.hole 549)
    skeleton_47))))) (.split .spoke 4 7 false false (.split .hat 0 5 false false (.hole 554)
    (.split .spoke 1 7 false false (.hole 555) (.split .spoke 2 7 false false (.hole 556) (.split
    .spoke 5 8 false false (.hole 557) skeleton_48)))) (.split .spoke 5 8 false false (.split
    .spoke 2 7 false false (.hole 560) (.hole 561)) (.split .hat 4 6 false false (.split .spoke 1 7
    false false (.hole 562) (.split .spoke 2 8 false false (.hole 563) skeleton_49)) (.split .spoke
    1 7 false false (.split .hat 0 5 false false (.hole 571) skeleton_50) (.split .spoke 2 7 false
    true skeleton_51 skeleton_52))))))) (.split .hat 0 5 false false (.hole 611) (.split .spoke 1 7
    false true (.split .spoke 3 7 false false (.hole 612) (.split .spoke 4 7 false false (.hole
    613) (.split .spoke 6 7 false false (.hole 614) (.split .spoke 3 6 false false (.hole 615)
    (.split .hat 4 6 false false (.hole 616) skeleton_53))))) (.split .spoke 6 7 false false (.hole
    619) (.split .spoke 1 6 true true (.split .fan1 1 5 true false (.hole 620) (.split .spoke 2 6
    true true (.split .spoke 3 7 false false (.hole 621) skeleton_54) (.split .spoke 5 6 true false
    (.hole 624) skeleton_55))) (.split .spoke 6 6 true false (.hole 629) (.split .spoke 3 7 false
    false (.hole 630) (.split .spoke 4 7 false false (.hole 631) skeleton_56))))))))))))))))
    (.split .spoke 1 5 true false (.hole 639) (.split .spoke 2 5 true false (.hole 640) (.split
    .spoke 3 5 true false (.hole 641) (.split .spoke 4 5 true false (.hole 642) (.split .spoke 5 5
    true false (.hole 643) (.split .spoke 6 5 true false (.hole 644) (.split .spoke 0 6 false true
    (.split .spoke 3 6 false true (.split .spoke 5 7 false false (.hole 645) (.split .spoke 1 6
    false true (.split .spoke 2 6 false false (.hole 646) (.split .spoke 3 7 false false (.hole
    647) (.split .spoke 4 6 false false (.hole 648) (.split .spoke 5 6 false false (.hole 649)
    (.split .spoke 6 6 false false (.hole 650) (.split .spoke 1 7 false false (.hole 651)
    skeleton_57)))))) (.split .spoke 2 6 false false (.hole 655) (.split .hat 2 5 true true (.split
    .spoke 4 7 false false (.hole 656) (.split .spoke 6 7 false false (.hole 657) (.split .hat 5 6
    false false (.hole 658) (.split .hat 6 6 false false (.hole 659) skeleton_58)))) (.split .spoke
    4 7 false true (.hole 687) (.split .spoke 6 7 false false (.hole 688) (.split .hat 5 6 false
    true (.hole 689) (.split .hat 6 6 false false (.hole 690) skeleton_59)))))))) (.split .spoke 4
    6 false false (.hole 717) (.split .hat 4 5 true true (.split .spoke 2 7 false false (.hole 718)
    (.split .spoke 5 7 false false (.hole 719) (.split .fan1 3 5 true false (.split .hat 3 5 true
    false (.hole 720) (.split .fan1 4 5 true false (.hole 721) (.split .spoke 0 7 false false
    (.hole 722) skeleton_60))) (.split .spoke 6 6 false true (.hole 729) (.split .spoke 1 6 false
    false (.hole 730) (.split .spoke 2 6 false true skeleton_61 skeleton_62)))))) (.split .spoke 2
    6 false true (.split .spoke 5 6 false false (.hole 739) (.split .spoke 6 6 false false (.hole
    740) (.split .hat 6 5 true false (.hole 741) (.split .spoke 0 7 false false (.hole 742) (.split
    .spoke 1 6 false false (.hole 743) skeleton_63))))) (.split .spoke 5 6 false false (.hole 748)
    (.split .hat 3 5 true true (.split .spoke 6 6 false false (.hole 749) (.split .hat 6 5 true
    false (.hole 750) (.split .spoke 0 7 false false (.hole 751) skeleton_64))) (.split .hat 5 5
    true false (.hole 756) (.split .spoke 0 7 false false (.hole 757) (.split .spoke 1 6 false
    false (.hole 758) skeleton_65))))))))) (.split .spoke 1 6 false false (.hole 768) (.split
    .spoke 2 6 false false (.hole 769) (.split .spoke 3 6 false false (.hole 770) (.split .spoke 4
    6 false false (.hole 771) (.split .spoke 5 6 false false (.hole 772) (.split .spoke 6 6 false
    false (.hole 773) (.split .hat 1 5 true true (.split .hat 4 5 true false (.hole 774) (.split
    .hat 5 5 true false (.hole 775) skeleton_66)) (.hole 779))))))))))))))))

/-- The goals of the holes of `skeleton`. -/
def holes : List ScriptGoal :=
  part1Holes ++ part2Holes ++ part3Holes ++ part4Holes ++ part5Holes ++ part6Holes ++ part7Holes ++
    part8Holes ++ part9Holes ++ part10Holes ++ part11Holes ++ part12Holes ++ part13Holes ++
    part14Holes ++ part15Holes ++ part16Holes ++ part17Holes ++ part18Holes ++ part19Holes ++
    part20Holes ++ part21Holes

theorem holes_holds (h : CheckHyps theRedpart theDruleFork) : ∀ g ∈ holes, g.Holds := by
  unfold holes
  refine ScriptGoal.holds_append ?_ (part21Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part20Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part19Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part18Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part17Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part16Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part15Holes_holds h)
  refine ScriptGoal.holds_append ?_ (part14Holes_holds h)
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
    checkScript theRedpart theDruleFork holes c2holes [] (Part.pcons_ 7) (Part.pcons_ 7)
      skeleton = true := by
  decide +kernel

/-- **Hub arity 7 is excluded** (Gonthier's `exclude7`): under the hypotheses `CheckHyps`, no
valid hub has arity 7. -/
theorem arity_ne (h : CheckHyps theRedpart theDruleFork) (G : Hypermap) (x : G.Dart)
    (hx : ValidHub G x) : G.arity x ≠ 7 :=
  arity_ne_of_check h (holes_holds h) c2holes_ok skeleton_ok G x hx

end MetaMathlibExt.FourColor.Present7
