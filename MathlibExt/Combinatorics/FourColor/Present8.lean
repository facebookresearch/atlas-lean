/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present8.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present8Part1
public import MathlibExt.Combinatorics.FourColor.Present8Part2
public import MathlibExt.Combinatorics.FourColor.Present8Part3
public import MathlibExt.Combinatorics.FourColor.Present8Part4
public import MathlibExt.Combinatorics.FourColor.Present8Part5
public import MathlibExt.Combinatorics.FourColor.Present8Part6
public import MathlibExt.Combinatorics.FourColor.Present8Part7
public import MathlibExt.Combinatorics.FourColor.Present8Part8
public import MathlibExt.Combinatorics.FourColor.Present8Part9
public import MathlibExt.Combinatorics.FourColor.Present8Part10
public import MathlibExt.Combinatorics.FourColor.Present8Part11
public import MathlibExt.Combinatorics.FourColor.Present8Part12
public import MathlibExt.Combinatorics.FourColor.Present8Part13
public import MathlibExt.Combinatorics.FourColor.Present8Part14
public import MathlibExt.Combinatorics.FourColor.Present8Part15
public import MathlibExt.Combinatorics.FourColor.Present8Part16
public import MathlibExt.Combinatorics.FourColor.Present8Part17
public import MathlibExt.Combinatorics.FourColor.Present8Part18
public import MathlibExt.Combinatorics.FourColor.Present8Part19
public import MathlibExt.Combinatorics.FourColor.Present8Part20

/-!
# Presentation for hub size 8

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): the skeleton of the presentation script for hub size 8; its holes are
checked in the `Present8Part` modules.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- Part of a presentation script. -/
def skeleton_0 : Script :=
  (.split .spoke 3 6 false false (.hole 56) (.split .spoke 2 6 false false (.hole 57) (.hole 58)))

/-- Part of a presentation script. -/
def skeleton_1 : Script :=
  (.split .hat 7 6 false false (.hole 85) (.split .hat 4 5 false true (.hole 86) (.hole 87)))

/-- Part of a presentation script. -/
def skeleton_2 : Script :=
  (.split .hat 5 6 false false (.hole 122) (.split .hat 6 6 false false (.hole 123) (.hole 124)))

/-- Part of a presentation script. -/
def skeleton_3 : Script :=
  (.split .hat 4 5 false false (.split .hat 5 5 false false (.hole 126) (.hole 127)) (.hole 128))

/-- Part of a presentation script. -/
def skeleton_4 : Script :=
  (.split .hat 0 6 false false (.hole 137) (.hole 138))

/-- Part of a presentation script. -/
def skeleton_5 : Script :=
  (.split .hat 1 6 false false (.hole 145) (.hole 146))

/-- Part of a presentation script. -/
def skeleton_6 : Script :=
  (.split .hat 1 6 false false (.hole 151) (.split .hat 3 5 false false (.split .spoke 1 6 false
    false (.hole 152) (.split .spoke 4 7 false false (.hole 153) (.hole 154))) (.split .spoke 0 6
    false false (.hole 155) (.hole 156))))

/-- Part of a presentation script. -/
def skeleton_7 : Script :=
  (.split .hat 3 5 false false (.hole 164) (.split .spoke 2 6 true false (.hole 165) (.hole 166)))

/-- Part of a presentation script. -/
def skeleton_8 : Script :=
  (.split .hat 1 6 false false (.hole 169) (.split .hat 2 6 false false (.hole 170) (.split .hat 7
    6 true false (.hole 171) (.split .hat 5 6 false false (.hole 172) (.split .hat 0 5 false false
    (.hole 173) (.hole 174))))))

/-- Part of a presentation script. -/
def skeleton_9 : Script :=
  (.split .spoke 2 6 false false (.hole 194) (.split .spoke 3 6 false false (.hole 195) (.split
    .hat 1 6 false false (.hole 196) (.split .hat 2 5 false false (.hole 197) (.split .fan1 2 5
    true false (.hole 198) (.split .hat 3 6 false false (.hole 199) (.split .hat 4 6 false false
    (.hole 200) (.hole 201))))))))

/-- Part of a presentation script. -/
def skeleton_10 : Script :=
  (.split .spoke 2 6 false false (.hole 202) (.split .hat 2 5 false false (.hole 203) (.hole 204)))

/-- Part of a presentation script. -/
def skeleton_11 : Script :=
  (.split .spoke 5 6 false false (.split .spoke 2 6 false false (.hole 208) (.split .spoke 3 6
    false false (.hole 209) (.hole 210))) (.split .spoke 2 6 false false (.hole 211) (.split .hat 3
    6 false false (.hole 212) (.split .hat 5 5 false false (.hole 213) (.hole 214)))))

/-- Part of a presentation script. -/
def skeleton_12 : Script :=
  (.split .spoke 5 7 false false (.hole 220) (.split .spoke 5 6 true false (.hole 221) (.split .hat
    3 6 false false (.hole 222) (.hole 223))))

/-- Part of a presentation script. -/
def skeleton_13 : Script :=
  (.split .hat 6 5 true false (.hole 226) (.split .spoke 4 6 false false (.hole 227) (.split .hat 7
    5 false false (.hole 228) (.split .hat 3 6 false false (.hole 229) (.split .hat 5 6 false false
    (.hole 230) (.split .hat 2 5 true false (.hole 231) (.split .hat 0 6 false false (.hole 232)
    (.hole 233))))))))

/-- Part of a presentation script. -/
def skeleton_14 : Script :=
  (.split .hat 6 5 true false (.split .hat 7 6 true false (.hole 234) (.split .spoke 2 6 false
    false (.hole 235) (.split .spoke 4 6 false false (.hole 236) (.split .spoke 5 6 true false
    (.hole 237) (.hole 238))))) (.split .hat 7 6 false false (.hole 239) (.split .fan2 0 5 true
    false (.split .hat 3 6 false false (.hole 240) (.split .hat 7 5 false false (.hole 241) (.split
    .spoke 5 6 false false (.hole 242) (.split .spoke 2 6 false false (.hole 243) (.hole 244)))))
    (.split .spoke 4 6 false false (.hole 245) (.split .fan1 4 5 true false (.split .spoke 5 6
    false false (.split .spoke 2 6 false false (.hole 246) (.hole 247)) (.split .spoke 2 6 false
    false (.hole 248) (.hole 249))) (.split .spoke 2 6 false false (.hole 250) (.split .hat 2 5
    false false (.split .hat 3 6 false false (.hole 251) (.split .hat 4 6 false false (.hole 252)
    (.split .hat 5 6 false false (.hole 253) (.split .hat 7 5 false false (.hole 254) (.hole
    255))))) (.split .fan1 2 5 true false (.hole 256) (.split .hat 3 6 false false (.hole 257)
    (.split .hat 5 6 false false (.hole 258) (.hole 259)))))))))))

/-- Part of a presentation script. -/
def skeleton_15 : Script :=
  (.split .hat 4 6 false false (.hole 268) (.split .hat 7 5 false false (.hole 269) (.hole 270)))

/-- Part of a presentation script. -/
def skeleton_16 : Script :=
  (.split .spoke 2 6 true false (.hole 271) (.split .hat 6 5 true false (.hole 272) (.split .hat 7
    6 false false (.hole 273) (.split .hat 0 5 true false (.hole 274) (.split .spoke 4 6 false
    false (.hole 275) (.hole 276))))))

/-- Part of a presentation script. -/
def skeleton_17 : Script :=
  (.split .spoke 5 6 true false (.hole 287) (.split .spoke 0 8 false false (.hole 288) (.hole
    289)))

/-- Part of a presentation script. -/
def skeleton_18 : Script :=
  (.split .spoke 0 7 false false (.hole 291) (.split .hat 2 6 false false (.hole 292) (.split .hat
    4 6 false false (.hole 293) (.hole 294))))

/-- Part of a presentation script. -/
def skeleton_19 : Script :=
  (.split .spoke 5 7 false false (.hole 304) (.hole 305))

/-- Part of a presentation script. -/
def skeleton_20 : Script :=
  (.split .spoke 5 7 false false (.hole 312) (.hole 313))

/-- Part of a presentation script. -/
def skeleton_21 : Script :=
  (.split .hat 3 6 false false (.hole 320) (.split .hat 3 5 true false (.hole 321) (.hole 322)))

/-- Part of a presentation script. -/
def skeleton_22 : Script :=
  (.split .spoke 0 7 false false (.hole 325) (.split .spoke 5 8 false false (.hole 326) (.split
    .hat 1 5 false false (.hole 327) (.hole 328))))

/-- Part of a presentation script. -/
def skeleton_23 : Script :=
  (.split .hat 6 5 true false (.hole 340) (.split .hat 7 5 false false (.hole 341) (.split .hat 0 5
    true false (.hole 342) (.split .spoke 0 6 false false (.hole 343) (.split .fan1 0 5 true false
    (.hole 344) (.split .spoke 4 6 false false (.hole 345) (.split .spoke 3 6 false false (.hole
    346) (.hole 347))))))))

/-- Part of a presentation script. -/
def skeleton_24 : Script :=
  (.split .spoke 0 6 false false (.hole 349) (.split .hat 1 6 false false (.hole 350) (.split .hat
    3 6 false false (.hole 351) (.split .fan1 0 5 true false (.split .hat 0 6 true false (.hole
    352) (.split .fan1 1 5 true false (.hole 353) (.split .hat 1 5 false false (.hole 354) (.hole
    355)))) (.split .fan1 0 6 true false (.split .hat 4 6 false false (.hole 356) (.split .hat 5 6
    false false (.hole 357) (.split .hat 6 6 false false (.hole 358) (.split .spoke 3 6 false false
    (.hole 359) (.split .hat 3 5 false false (.hole 360) (.split .spoke 2 6 false false (.hole 361)
    (.hole 362))))))) (.split .hat 1 5 false false (.hole 363) (.split .hat 4 6 false false (.hole
    364) (.split .fan1 4 5 true false (.hole 365) (.hole 366)))))))))

/-- Part of a presentation script. -/
def skeleton_25 : Script :=
  (.split .hat 4 6 false false (.hole 367) (.split .fan1 1 5 true false (.split .spoke 2 6 true
    false (.split .spoke 0 6 true false (.hole 368) (.split .hat 1 5 true false (.hole 369) (.split
    .fan1 2 5 true false (.hole 370) (.split .spoke 3 6 true false (.hole 371) (.hole 372)))))
    (.split .spoke 5 6 false false (.hole 373) (.split .spoke 0 6 false false (.hole 374) (.hole
    375)))) (.split .spoke 5 6 false true (.split .hat 4 5 true false (.split .spoke 3 6 false
    false (.hole 376) (.split .hat 3 6 false false (.hole 377) (.split .fan1 3 5 true false (.hole
    378) (.split .fan1 3 6 true false (.hole 379) (.hole 380))))) (.split .spoke 3 6 false false
    (.hole 381) (.split .hat 3 6 false false (.hole 382) (.split .hat 5 6 false false (.hole 383)
    (.hole 384))))) (.split .spoke 0 6 false false (.hole 385) (.split .hat 3 6 false false (.hole
    386) (.split .fan1 4 5 true false (.split .spoke 3 6 true false (.hole 387) (.split .spoke 2 6
    false false (.hole 388) (.split .hat 1 6 false false (.hole 389) (.hole 390)))) (.split .hat 6
    5 true true (.hole 391) (.split .hat 0 5 true false (.hole 392) (.split .hat 7 6 false false
    (.hole 393) (.split .hat 7 5 false false (.hole 394) (.split .hat 1 6 false false (.hole 395)
    (.hole 396))))))))))))

/-- Part of a presentation script. -/
def skeleton_26 : Script :=
  (.split .hat 6 6 false false (.hole 410) (.hole 411))

/-- Part of a presentation script. -/
def skeleton_27 : Script :=
  (.split .hat 1 6 false false (.hole 413) (.hole 414))

/-- Part of a presentation script. -/
def skeleton_28 : Script :=
  (.split .spoke 3 7 false false (.hole 420) (.split .spoke 5 6 false false (.hole 421) (.hole
    422)))

/-- Part of a presentation script. -/
def skeleton_29 : Script :=
  (.split .spoke 1 6 false false (.hole 438) (.split .spoke 5 6 false false (.hole 439) (.split
    .hat 1 6 false false (.hole 440) (.hole 441))))

/-- Part of a presentation script. -/
def skeleton_30 : Script :=
  (.split .hat 3 5 true true (.hole 442) (.hole 443))

/-- Part of a presentation script. -/
def skeleton_31 : Script :=
  (.split .spoke 6 7 false false (.hole 451) (.hole 452))

/-- Part of a presentation script. -/
def skeleton_32 : Script :=
  (.split .spoke 1 6 false false (.hole 453) (.hole 454))

/-- Part of a presentation script. -/
def skeleton_33 : Script :=
  (.split .spoke 3 6 false false (.hole 455) (.split .hat 4 5 false true (.hole 456) (.split .hat 0
    5 false false (.hole 457) (.split .fan1 0 5 true false (.hole 458) (.split .fan1 3 5 true false
    (.hole 459) (.split .spoke 1 6 false false (.hole 460) (.hole 461)))))))

/-- Part of a presentation script. -/
def skeleton_34 : Script :=
  (.split .hat 3 6 false false (.hole 465) (.split .spoke 1 6 false false (.hole 466) (.split .hat
    4 5 false false (.hole 467) (.hole 468))))

/-- Part of a presentation script. -/
def skeleton_35 : Script :=
  (.split .spoke 0 6 false false (.hole 470) (.hole 471))

/-- Part of a presentation script. -/
def skeleton_36 : Script :=
  (.split .spoke 3 6 false false (.hole 472) (.split .hat 1 6 false false (.hole 473) (.split .hat
    2 6 false false (.hole 474) (.split .hat 3 6 false false (.hole 475) (.split .spoke 1 6 false
    false (.hole 476) (.split .hat 4 5 false false (.hole 477) (.hole 478)))))))

/-- Part of a presentation script. -/
def skeleton_37 : Script :=
  (.split .spoke 2 6 false false (.hole 480) (.split .spoke 0 6 false false (.split .hat 1 6 false
    false (.hole 481) (.split .hat 2 6 false false (.hole 482) (.split .hat 3 6 false false (.hole
    483) (.split .hat 7 5 false false (.hole 484) (.split .fan1 6 5 true false (.hole 485) (.split
    .hat 3 5 false false (.hole 486) (.hole 487))))))) (.hole 488)))

/-- Part of a presentation script. -/
def skeleton_38 : Script :=
  (.split .spoke 2 6 false false (.hole 495) (.split .hat 2 6 false false (.hole 496) (.split .hat
    5 5 false false (.hole 497) (.split .fan1 5 5 true false (.hole 498) (.split .hat 6 6 false
    false (.hole 499) (.split .hat 7 5 false false (.hole 500) (.hole 501)))))))

/-- Part of a presentation script. -/
def skeleton_39 : Script :=
  (.split .spoke 1 6 false false (.hole 504) (.split .hat 2 6 false false (.hole 505) (.split .hat
    5 5 false false (.hole 506) (.split .fan1 5 5 true false (.hole 507) (.split .hat 3 6 false
    false (.hole 508) (.split .hat 6 6 false false (.hole 509) (.hole 510)))))))

/-- Part of a presentation script. -/
def skeleton_40 : Script :=
  (.split .hat 6 6 false false (.hole 515) (.hole 516))

/-- Part of a presentation script. -/
def skeleton_41 : Script :=
  (.split .fan1 4 6 true false (.hole 530) (.split .hat 0 5 false false (.hole 531) (.hole 532)))

/-- Part of a presentation script. -/
def skeleton_42 : Script :=
  (.split .hat 2 5 false false (.split .spoke 1 6 true false (.hole 538) (.split .spoke 2 6 false
    false (.hole 539) (.split .hat 3 5 false false (.hole 540) (.split .fan1 2 5 true false (.hole
    541) (.split .spoke 4 7 false false (.hole 542) (.split .hat 1 6 false false (.hole 543) (.hole
    544))))))) (.split .hat 1 6 false false (.hole 545) (.split .fan1 0 5 true false (.hole 546)
    (.split .spoke 1 6 false false (.split .spoke 2 6 false false (.hole 547) (.split .hat 0 5 true
    false (.hole 548) (.split .hat 3 5 false false (.hole 549) (.hole 550)))) (.split .spoke 2 6
    true false (.hole 551) (.split .spoke 4 7 false false (.hole 552) (.split .spoke 6 7 false
    false (.hole 553) (.split .hat 3 5 true false (.hole 554) (.hole 555)))))))))

/-- Part of a presentation script. -/
def skeleton_43 : Script :=
  (.split .spoke 0 6 false false (.hole 564) (.split .fan1 0 5 true false (.hole 565) (.split
    .spoke 1 6 false false (.hole 566) (.split .hat 2 6 false false (.hole 567) (.hole 568)))))

/-- Part of a presentation script. -/
def skeleton_44 : Script :=
  (.split .spoke 0 6 false true (.split .spoke 1 6 false false (.hole 571) (.split .hat 2 6 false
    false (.hole 572) (.split .hat 1 5 true true (.hole 573) (.hole 574)))) (.split .spoke 4 6
    false false (.hole 575) (.split .fan1 0 5 true false (.hole 576) (.split .fan1 4 5 true false
    (.hole 577) (.hole 578)))))

/-- Part of a presentation script. -/
def skeleton_45 : Script :=
  (.split .hat 1 5 true false (.hole 584) (.split .spoke 4 6 false false (.split .spoke 3 6 false
    false (.hole 585) (.split .hat 2 6 false false (.hole 586) (.split .hat 3 6 false false (.hole
    587) (.split .hat 4 6 false false (.hole 588) (.split .hat 5 5 false false (.hole 589) (.split
    .hat 6 6 true false (.hole 590) (.hole 591))))))) (.split .hat 2 6 false false (.hole 592)
    (.split .hat 3 6 false false (.hole 593) (.hole 594)))))

/-- Part of a presentation script. -/
def skeleton_46 : Script :=
  (.split .spoke 1 7 false false (.hole 600) (.split .hat 1 5 true true (.split .spoke 1 6 true
    false (.hole 601) (.split .spoke 3 6 false false (.hole 602) (.split .hat 4 5 true false (.hole
    603) (.split .hat 3 6 false false (.hole 604) (.split .hat 5 6 false false (.hole 605) (.hole
    606)))))) (.split .hat 4 5 true false (.hole 607) (.split .spoke 0 6 true true (.hole 608)
    (.hole 609)))))

/-- Part of a presentation script. -/
def skeleton_47 : Script :=
  (.split .spoke 1 6 false false (.hole 616) (.split .spoke 2 6 false false (.hole 617) (.split
    .spoke 3 6 false false (.hole 618) (.split .spoke 6 8 false false (.hole 619) (.split .spoke 4
    6 false false (.hole 620) (.hole 621))))))

/-- Part of a presentation script. -/
def skeleton_48 : Script :=
  (.split .spoke 0 6 false true (.hole 623) (.split .spoke 4 6 false false (.hole 624) (.split
    .fan1 0 5 true false (.hole 625) (.split .fan1 4 5 true false (.hole 626) (.split .spoke 2 6
    false false (.hole 627) (.split .spoke 1 6 false true (.hole 628) (.hole 629)))))))

/-- Part of a presentation script. -/
def skeleton_49 : Script :=
  (.split .hat 1 6 false false (.hole 632) (.split .hat 4 6 false false (.hole 633) (.split .hat 6
    6 true true (.split .hat 2 6 false false (.hole 634) (.split .hat 3 6 false false (.hole 635)
    (.split .spoke 0 6 false false (.hole 636) (.split .spoke 2 6 false false (.hole 637) (.split
    .hat 0 5 false false (.hole 638) (.hole 639)))))) (.split .hat 7 6 true false (.hole 640)
    (.split .spoke 3 6 false false (.hole 641) (.split .spoke 4 6 false false (.hole 642) (.split
    .spoke 0 6 false false (.hole 643) (.split .spoke 1 6 false false (.hole 644) (.split .spoke 2
    6 false false (.hole 645) (.hole 646))))))))))

/-- Part of a presentation script. -/
def skeleton_50 : Script :=
  (.split .hat 3 6 false false (.hole 647) (.split .hat 4 6 false false (.hole 648) (.split .spoke
    2 6 false false (.hole 649) (.split .spoke 0 6 false false (.hole 650) (.split .hat 0 5 false
    false (.split .spoke 1 6 true false (.hole 651) (.hole 652)) (.split .fan1 0 5 true false
    (.hole 653) (.split .spoke 3 6 false false (.hole 654) (.hole 655))))))))

/-- Part of a presentation script. -/
def skeleton_51 : Script :=
  (.split .spoke 2 6 false false (.split .hat 1 6 false false (.hole 657) (.split .hat 4 6 false
    false (.hole 658) (.split .hat 5 6 false false (.hole 659) (.split .hat 0 6 false false (.hole
    660) (.split .fan1 6 5 true false (.hole 661) (.hole 662)))))) (.split .fan1 2 5 true false
    (.split .spoke 0 6 false false (.hole 663) (.split .spoke 1 6 true false (.hole 664) (.hole
    665))) (.split .fan1 6 5 true false (.hole 666) (.split .fan2 6 5 true false (.hole 667)
    (.split .spoke 0 6 false true (.hole 668) (.hole 669))))))

/-- Part of a presentation script. -/
def skeleton_52 : Script :=
  (.split .hat 1 6 false false (.hole 678) (.split .spoke 1 6 true false (.split .spoke 4 6 false
    false (.hole 679) (.split .fan1 4 5 true false (.hole 680) (.split .spoke 6 6 false false
    (.hole 681) (.hole 682)))) (.hole 683)))

/-- Part of a presentation script. -/
def skeleton_53 : Script :=
  (.split .hat 5 6 false false (.hole 687) (.split .hat 0 5 false false (.hole 688) (.split .hat 1
    6 false false (.hole 689) (.split .hat 4 5 false false (.hole 690) (.split .spoke 6 6 true
    false (.hole 691) (.hole 692))))))

/-- Part of a presentation script. -/
def skeleton_54 : Script :=
  (.split .spoke 5 6 true false (.hole 701) (.hole 702))

/-- Part of a presentation script. -/
def skeleton_55 : Script :=
  (.split .spoke 1 6 false false (.hole 710) (.split .spoke 3 6 false false (.hole 711) (.split
    .spoke 4 6 false false (.hole 712) (.split .spoke 5 6 false false (.hole 713) (.split .spoke 6
    6 false false (.hole 714) (.split .hat 1 6 false false (.hole 715) (.hole 716)))))))

/-- Part of a presentation script. -/
def skeleton_56 : Script :=
  (.split .spoke 3 6 false false (.hole 717) (.split .hat 1 6 false false (.hole 718) (.split .hat
    3 6 false false (.hole 719) (.split .hat 4 6 false false (.hole 720) (.split .spoke 5 6 false
    false (.hole 721) (.split .spoke 1 6 false false (.hole 722) (.split .hat 2 5 false false
    (.hole 723) (.split .hat 5 6 false false (.hole 724) (.split .hat 6 6 false false (.hole 725)
    (.split .hat 7 5 false false (.hole 726) (.split .spoke 4 6 false false (.hole 727) (.hole
    728))))))))))))

/-- Part of a presentation script. -/
def skeleton_57 : Script :=
  (.split .spoke 3 7 false false (.hole 732) (.split .hat 5 6 false false (.hole 733) (.split .hat
    2 5 false false (.split .spoke 5 6 false false (.hole 734) (.split .spoke 6 6 false false
    (.hole 735) (.split .hat 3 6 false false (.hole 736) (.split .hat 6 6 false false (.hole 737)
    (.split .hat 7 6 false false (.hole 738) (.split .fan1 6 5 true false (.hole 739) (.split .hat
    4 6 false false (.hole 740) (.split .spoke 3 6 false false (.hole 741) (.split .spoke 1 6 false
    false (.hole 742) (.split .hat 1 6 false false (.hole 743) (.split .hat 2 6 false false (.hole
    744) (.hole 745)))))))))))) (.split .spoke 5 6 false false (.hole 746) (.split .spoke 6 6 false
    false (.hole 747) (.split .hat 3 6 false false (.hole 748) (.split .hat 6 6 false false (.hole
    749) (.split .hat 7 6 false false (.hole 750) (.split .fan1 6 5 true false (.hole 751) (.split
    .hat 4 6 false false (.hole 752) (.split .spoke 3 6 false false (.hole 753) (.hole
    754))))))))))))

/-- Part of a presentation script. -/
def skeleton_58 : Script :=
  (.split .spoke 6 6 false false (.hole 755) (.split .spoke 3 7 false false (.hole 756) (.split
    .fan1 2 5 true false (.split .spoke 3 6 false false (.hole 757) (.split .hat 3 6 false false
    (.hole 758) (.split .fan1 3 5 true false (.hole 759) (.split .spoke 1 6 true false (.hole 760)
    (.hole 761))))) (.split .spoke 3 6 false false (.split .hat 2 6 false false (.hole 762) (.split
    .hat 5 6 false false (.hole 763) (.split .hat 7 5 false true (.hole 764) (.hole 765)))) (.split
    .spoke 1 6 false true (.split .hat 3 6 false false (.hole 766) (.split .hat 4 6 false false
    (.hole 767) (.split .fan1 0 5 true false (.hole 768) (.split .fan1 4 5 false false (.hole 769)
    (.hole 770))))) (.split .spoke 5 6 false false (.hole 771) (.split .hat 3 6 false false (.hole
    772) (.split .hat 4 6 false false (.hole 773) (.split .hat 1 6 false false (.hole 774) (.split
    .hat 1 5 true false (.hole 775) (.split .hat 2 6 false false (.hole 776) (.hole 777))))))))))))

/-- Part of a presentation script. -/
def skeleton_60 : Script :=
  (.split .fan1 2 5 true false (.hole 817) (.hole 818))

/-- Part of a presentation script. -/
def skeleton_59 : Script :=
  (.split .hat 2 6 false false (.hole 794) (.split .hat 3 6 false false (.hole 795) (.split .hat 4
    6 false false (.hole 796) (.split .hat 5 6 false false (.hole 797) (.split .hat 6 6 false false
    (.hole 798) (.split .hat 7 6 false false (.hole 799) (.split .hat 0 6 false false (.hole 800)
    (.split .spoke 0 6 false true (.split .spoke 1 6 false false (.hole 801) (.split .spoke 2 6
    false false (.hole 802) (.split .spoke 3 6 false false (.hole 803) (.split .spoke 4 6 false
    false (.hole 804) (.split .spoke 5 6 false false (.hole 805) (.split .spoke 6 6 false false
    (.hole 806) (.hole 807))))))) (.split .spoke 1 6 false false (.hole 808) (.split .spoke 2 6
    false false (.hole 809) (.split .spoke 3 6 false false (.hole 810) (.split .spoke 4 6 false
    false (.hole 811) (.split .spoke 5 6 false false (.hole 812) (.split .spoke 6 6 false false
    (.hole 813) (.split .spoke 7 6 false false (.hole 814) (.split .fan1 0 5 true false (.hole 815)
    (.split .fan1 1 5 true false (.hole 816) skeleton_60)))))))))))))))))

/-- The presentation script for hub size 8, with its subtrees as holes. -/
def skeleton : Script :=
  (.split .spoke 7 5 true true (.split .spoke 6 5 true true (.split .spoke 5 5 true true (.split
    .spoke 4 5 true true (.split .spoke 0 5 true false (.hole 0) (.split .spoke 3 5 true false
    (.hole 1) (.split .hat 4 5 true true (.split .spoke 3 6 true false (.hole 2) (.split .hat 5 6
    true false (.hole 3) (.split .spoke 1 7 false false (.hole 4) (.split .spoke 2 7 false false
    (.hole 5) (.split .spoke 0 6 true false (.hole 6) (.split .hat 2 5 true false (.hole 7) (.split
    .spoke 3 7 true false (.hole 8) (.hole 9)))))))) (.split .hat 0 5 true false (.hole 10) (.split
    .hat 6 5 true false (.split .hat 5 6 true false (.hole 11) (.split .hat 7 6 true false (.hole
    12) (.split .spoke 0 6 true false (.hole 13) (.hole 14)))) (.split .hat 6 6 true false (.hole
    15) (.split .spoke 0 6 true true (.split .spoke 1 5 true false (.hole 16) (.split .spoke 1 6
    true true (.hole 17) (.split .hat 5 6 false false (.hole 18) (.split .hat 7 6 false false
    (.hole 19) (.split .spoke 2 5 true false (.hole 20) (.hole 21)))))) (.hole 22)))))))) (.split
    .spoke 0 5 true false (.hole 23) (.split .spoke 3 5 true true (.split .spoke 4 6 true false
    (.hole 24) (.split .spoke 2 5 true false (.hole 25) (.split .spoke 1 5 true false (.hole 26)
    (.split .spoke 0 7 false false (.hole 27) (.split .spoke 2 7 false false (.hole 28) (.split
    .spoke 0 6 true false (.hole 29) (.hole 30))))))) (.split .spoke 1 5 true false (.hole 31)
    (.split .spoke 2 5 true false (.split .hat 6 5 true true (.split .hat 5 5 true false (.hole 32)
    (.split .hat 7 6 true false (.hole 33) (.split .spoke 1 7 false false (.hole 34) (.split .spoke
    0 6 true false (.hole 35) (.split .spoke 3 6 true false (.hole 36) (.hole 37)))))) (.split .hat
    7 5 true false (.hole 38) (.split .spoke 0 7 false false (.hole 39) (.split .spoke 1 7 false
    false (.hole 40) (.split .spoke 3 7 false false (.hole 41) (.split .spoke 3 6 true false (.hole
    42) (.hole 43))))))) (.split .spoke 2 7 false false (.hole 44) (.split .spoke 0 7 false true
    (.hole 45) (.split .spoke 4 7 false false (.hole 46) (.split .hat 1 5 true true (.split .spoke
    1 6 true false (.hole 47) (.split .spoke 3 7 false false (.hole 48) (.split .hat 0 6 false
    false (.hole 49) (.split .hat 6 5 false true (.hole 50) (.hole 51))))) (.split .hat 4 5 true
    false (.hole 52) (.split .hat 6 5 true true (.split .hat 5 5 true false (.hole 53) (.split .hat
    7 6 true false (.hole 54) (.split .spoke 1 7 false false (.hole 55) skeleton_0))) (.hole
    59)))))))))))) (.split .spoke 0 5 true false (.hole 60) (.split .spoke 3 5 true true (.split
    .spoke 4 5 true false (.split .spoke 2 5 true false (.hole 61) (.split .spoke 5 6 true false
    (.hole 62) (.split .spoke 1 5 true false (.split .spoke 0 6 true true (.hole 63) (.split .spoke
    2 6 true false (.hole 64) (.split .hat 4 5 false true (.split .spoke 0 7 false false (.hole 65)
    (.split .spoke 2 8 false false (.hole 66) (.split .hat 6 5 true false (.hole 67) (.split .hat 7
    5 false false (.hole 68) (.hole 69))))) (.hole 70)))) (.split .hat 3 5 true true (.split .hat 4
    6 true false (.hole 71) (.split .spoke 0 7 false false (.hole 72) (.split .spoke 1 7 false
    false (.hole 73) (.split .spoke 2 7 false false (.hole 74) (.split .spoke 2 6 false false
    (.split .spoke 0 6 false false (.hole 75) (.hole 76)) (.hole 77)))))) (.split .hat 0 5 true
    false (.hole 78) (.split .hat 5 5 true true (.hole 79) (.split .hat 6 5 true false (.hole 80)
    (.split .spoke 0 7 false true (.hole 81) (.split .spoke 2 7 false false (.hole 82) (.split
    .spoke 1 7 false false (.hole 83) (.split .hat 4 6 false true (.hole 84) skeleton_1)))))))))))
    (.split .spoke 2 5 true false (.split .spoke 1 5 true false (.hole 88) (.split .hat 3 5 true
    true (.split .hat 2 5 true false (.hole 89) (.split .hat 4 5 true false (.hole 90) (.split
    .spoke 0 6 false true (.split .hat 6 5 true false (.hole 91) (.hole 92)) (.hole 93)))) (.split
    .hat 7 5 true false (.hole 94) (.split .spoke 0 7 false false (.hole 95) (.split .spoke 1 7
    false false (.hole 96) (.split .spoke 4 7 false false (.hole 97) (.split .spoke 5 7 false false
    (.hole 98) (.split .hat 1 5 true true (.split .hat 4 5 true false (.hole 99) (.split .spoke 4 6
    true false (.hole 100) (.hole 101))) (.hole 102))))))))) (.split .spoke 1 5 true false (.split
    .spoke 2 6 true false (.split .spoke 0 6 true false (.hole 103) (.split .spoke 5 6 true false
    (.hole 104) (.split .hat 3 5 false false (.hole 105) (.split .fan1 2 5 true false (.hole 106)
    (.split .hat 2 5 false false (.hole 107) (.hole 108)))))) (.split .hat 7 5 true false (.split
    .hat 6 5 true false (.hole 109) (.split .hat 0 5 true false (.hole 110) (.split .spoke 0 7
    false false (.hole 111) (.split .spoke 0 6 true false (.hole 112) (.split .spoke 2 8 false
    false (.hole 113) (.split .hat 1 5 true false (.hole 114) (.hole 115))))))) (.split .spoke 0 8
    false false (.hole 116) (.split .spoke 4 7 false false (.hole 117) (.split .spoke 5 7 false
    false (.hole 118) (.split .spoke 0 6 true false (.hole 119) (.split .spoke 2 8 false false
    (.hole 120) (.split .spoke 5 6 true false (.split .hat 4 5 true false (.hole 121) skeleton_2)
    (.split .spoke 4 6 false false (.hole 125) skeleton_3))))))))) (.split .hat 7 5 true false
    (.split .hat 6 5 true false (.hole 129) (.split .hat 0 5 true false (.hole 130) (.split .spoke
    0 7 false false (.hole 131) (.split .spoke 1 7 false false (.hole 132) (.split .spoke 2 7 false
    false (.hole 133) (.split .spoke 0 6 false false (.split .spoke 2 6 false false (.hole 134)
    (.hole 135)) (.split .spoke 1 6 false false (.split .hat 3 6 false false (.hole 136)
    skeleton_4) (.hole 139)))))))) (.split .spoke 0 7 false false (.hole 140) (.split .spoke 2 7
    false false (.hole 141) (.split .spoke 5 6 true false (.split .spoke 1 7 false false (.hole
    142) (.split .hat 6 5 false false (.split .spoke 4 7 false false (.hole 143) (.split .spoke 1 6
    false false (.hole 144) (.split .spoke 4 6 false false skeleton_5 (.hole 147)))) (.split .spoke
    4 6 true false (.hole 148) (.split .hat 7 6 true false (.hole 149) (.split .fan1 5 5 true false
    (.hole 150) skeleton_6))))) (.split .spoke 4 7 false false (.hole 157) (.split .spoke 1 6 false
    false (.split .hat 3 6 false false (.hole 158) (.split .hat 4 6 false false (.hole 159) (.split
    .spoke 2 6 false false (.hole 160) (.hole 161)))) (.split .hat 4 5 true false (.split .hat 1 6
    false false (.hole 162) (.split .hat 2 6 false false (.hole 163) skeleton_7)) (.split .spoke 5
    7 false false (.hole 167) (.split .spoke 4 6 false false (.hole 168) skeleton_8))))))))))))
    (.split .spoke 2 5 true false (.hole 175) (.split .spoke 1 5 true true (.split .spoke 4 5 false
    false (.split .spoke 0 6 true false (.split .spoke 3 7 false false (.hole 176) (.split .spoke 2
    6 true false (.split .hat 2 5 true false (.hole 177) (.split .spoke 4 7 false false (.hole 178)
    (.split .spoke 3 6 false false (.hole 179) (.split .spoke 5 7 false false (.hole 180) (.split
    .hat 1 5 true false (.hole 181) (.hole 182)))))) (.split .spoke 4 7 false false (.hole 183)
    (.split .spoke 3 6 false false (.hole 184) (.split .spoke 2 7 false false (.hole 185) (.split
    .hat 1 5 false false (.split .spoke 4 6 false false (.hole 186) (.hole 187)) (.hole 188)))))))
    (.split .spoke 0 7 false false (.split .spoke 2 7 false false (.hole 189) (.split .spoke 3 7
    false false (.hole 190) (.split .spoke 4 7 false false (.hole 191) (.split .hat 7 5 false false
    (.split .spoke 4 6 false false (.hole 192) (.split .spoke 5 7 false false (.hole 193) (.split
    .spoke 5 6 false false skeleton_9 skeleton_10))) (.split .hat 6 5 true false (.hole 205)
    (.split .hat 0 5 true false (.hole 206) (.split .spoke 5 7 false false (.hole 207)
    skeleton_11))))))) (.split .hat 1 5 false false (.split .spoke 2 7 false false (.hole 215)
    (.split .spoke 3 7 false false (.hole 216) (.split .hat 0 5 true false (.split .hat 7 6 true
    false (.hole 217) (.split .spoke 3 6 false false (.hole 218) (.split .spoke 4 6 false false
    (.hole 219) skeleton_12))) (.split .spoke 4 7 false false (.hole 224) (.split .spoke 5 7 false
    false (.hole 225) (.split .hat 1 6 true false skeleton_13 skeleton_14)))))) (.split .spoke 3 7
    false false (.hole 260) (.split .spoke 4 7 false false (.hole 261) (.split .spoke 3 6 false
    false (.split .spoke 2 7 false false (.hole 262) (.split .spoke 5 7 false false (.hole 263)
    (.split .hat 5 6 false false (.hole 264) (.hole 265)))) (.split .spoke 5 7 false false (.hole
    266) (.split .spoke 2 7 false false (.hole 267) (.split .spoke 5 6 false false skeleton_15
    skeleton_16))))))))) (.split .spoke 2 6 false true (.split .spoke 3 6 false false (.split .hat
    7 5 false false (.split .spoke 2 7 false false (.hole 277) (.split .spoke 3 7 false false
    (.hole 278) (.split .hat 3 5 true false (.hole 279) (.split .spoke 5 7 false false (.hole 280)
    (.hole 281))))) (.split .hat 6 5 true false (.hole 282) (.split .hat 0 5 true false (.hole 283)
    (.split .spoke 2 7 false false (.hole 284) (.split .spoke 3 7 false false (.hole 285) (.split
    .hat 3 5 true false (.split .spoke 0 6 true false (.hole 286) skeleton_17) (.split .spoke 5 7
    false false (.hole 290) skeleton_18))))))) (.split .spoke 5 6 true false (.split .spoke 0 6
    true false (.hole 295) (.split .hat 4 5 true false (.hole 296) (.split .spoke 0 8 false false
    (.hole 297) (.split .spoke 2 7 false false (.hole 298) (.hole 299))))) (.split .hat 4 6 false
    false (.split .spoke 0 8 false false (.hole 300) (.split .spoke 5 8 false false (.hole 301)
    (.split .hat 7 5 false false (.split .spoke 0 7 false false (.hole 302) (.split .spoke 2 7
    false false (.hole 303) skeleton_19)) (.hole 306)))) (.split .fan1 3 5 true false (.hole 307)
    (.split .spoke 0 8 false false (.hole 308) (.split .hat 7 5 true false (.hole 309) (.split
    .spoke 5 8 false false (.hole 310) (.split .spoke 0 7 false false (.hole 311)
    skeleton_20)))))))) (.split .spoke 3 6 false false (.hole 314) (.split .spoke 0 6 true false
    (.hole 315) (.split .spoke 5 6 true false (.hole 316) (.split .hat 2 5 false true (.split .hat
    0 5 true false (.hole 317) (.split .hat 4 6 false true (.split .spoke 0 8 false false (.hole
    318) (.split .spoke 5 8 false false (.hole 319) skeleton_21)) (.split .fan1 3 5 true false
    (.hole 323) (.split .spoke 0 8 false false (.hole 324) skeleton_22)))) (.hole 329)))))))
    (.split .spoke 4 5 true false (.hole 330) (.split .spoke 1 7 false false (.hole 331) (.split
    .spoke 2 7 false false (.hole 332) (.split .spoke 3 7 false false (.hole 333) (.split .spoke 4
    7 false false (.hole 334) (.split .spoke 0 7 false true (.split .spoke 1 6 false false (.hole
    335) (.hole 336)) (.split .spoke 5 7 false false (.hole 337) (.split .spoke 1 6 false true
    (.split .hat 3 6 false false (.hole 338) (.split .hat 0 6 false false (.hole 339) skeleton_23))
    (.split .spoke 4 6 false false (.hole 348) (.split .hat 2 6 false true skeleton_24
    skeleton_25))))))))))))))) (.split .spoke 0 5 true false (.hole 397) (.split .spoke 4 5 true
    true (.split .spoke 3 5 true false (.hole 398) (.split .spoke 5 5 true false (.hole 399)
    (.split .spoke 2 5 true true (.split .spoke 1 5 true false (.hole 400) (.split .spoke 0 6 true
    true (.split .spoke 1 6 true true (.split .spoke 3 6 true false (.hole 401) (.split .spoke 5 7
    false false (.hole 402) (.split .spoke 3 7 false false (.split .hat 2 6 false false (.hole 403)
    (.split .fan1 1 5 true false (.hole 404) (.split .hat 0 5 false false (.hole 405) (.hole
    406)))) (.split .hat 4 5 true false (.hole 407) (.split .spoke 6 7 false false (.hole 408)
    (.split .spoke 5 6 false false (.split .hat 1 6 false false (.hole 409) skeleton_26) (.split
    .spoke 6 6 true false (.hole 412) skeleton_27))))))) (.split .spoke 3 8 false false (.hole 415)
    (.split .spoke 3 6 false false (.split .spoke 5 7 false false (.hole 416) (.split .spoke 6 7
    false false (.hole 417) (.split .hat 0 5 true false (.split .fan1 0 5 true false (.hole 418)
    (.split .spoke 1 7 false false (.hole 419) skeleton_28)) (.split .spoke 1 7 false false (.hole
    423) (.split .spoke 5 6 false false (.hole 424) (.hole 425)))))) (.split .spoke 1 7 false false
    (.hole 426) (.split .hat 1 5 true false (.hole 427) (.split .hat 2 5 false false (.hole 428)
    (.hole 429))))))) (.split .spoke 6 6 true false (.hole 430) (.split .spoke 3 8 false false
    (.hole 431) (.split .spoke 3 7 false false (.hole 432) (.split .spoke 1 7 false true (.hole
    433) (.split .spoke 5 7 false false (.hole 434) (.split .spoke 0 7 false true (.split .spoke 3
    6 false false (.hole 435) (.hole 436)) (.split .spoke 6 7 false false (.hole 437) (.split
    .spoke 3 6 false false skeleton_29 skeleton_30)))))))))) (.split .spoke 1 5 true false (.hole
    444) (.split .spoke 5 6 false true (.split .spoke 1 7 false false (.hole 445) (.split .spoke 2
    7 false false (.hole 446) (.split .spoke 3 7 false false (.hole 447) (.split .spoke 6 6 false
    false (.split .spoke 0 7 false false (.hole 448) (.split .hat 2 6 false false (.hole 449)
    (.split .hat 2 5 false false (.split .spoke 5 7 false false (.hole 450) skeleton_31) (.split
    .spoke 0 6 false true skeleton_32 skeleton_33)))) (.split .spoke 5 7 false false (.split .spoke
    0 7 false false (.hole 462) (.split .spoke 3 6 false false (.hole 463) (.split .hat 2 6 false
    false (.hole 464) skeleton_34))) (.split .spoke 0 7 false false (.hole 469) (.split .hat 5 5
    false false (.split .hat 6 5 true false skeleton_35 skeleton_36) (.split .spoke 1 6 false false
    (.hole 479) skeleton_37)))))))) (.split .spoke 6 6 false false (.hole 489) (.split .spoke 1 7
    false false (.hole 490) (.split .spoke 2 7 false false (.hole 491) (.split .spoke 0 6 false
    true (.split .spoke 3 7 false false (.hole 492) (.split .spoke 3 6 false false (.split .spoke 0
    7 false false (.hole 493) (.split .spoke 1 6 false false (.hole 494) skeleton_38)) (.split .hat
    4 5 true false (.hole 502) (.split .spoke 0 7 false false (.hole 503) skeleton_39)))) (.split
    .spoke 3 6 false false (.hole 511) (.split .hat 4 5 true false (.hole 512) (.split .hat 0 5
    true false (.hole 513) (.split .hat 2 5 false false (.hole 514) skeleton_40)))))))))))))
    (.split .spoke 2 5 true false (.hole 517) (.split .spoke 5 5 true true (.split .spoke 3 5 true
    true (.split .spoke 1 5 true false (.split .spoke 0 8 false false (.hole 518) (.split .spoke 0
    6 true false (.hole 519) (.split .spoke 2 8 false false (.hole 520) (.hole 521)))) (.split
    .spoke 0 7 false false (.hole 522) (.split .spoke 2 7 false false (.hole 523) (.split .spoke 4
    6 true true (.split .spoke 6 6 true false (.hole 524) (.split .spoke 1 7 false false (.hole
    525) (.split .hat 4 5 false false (.hole 526) (.split .fan1 4 5 true false (.hole 527) (.split
    .hat 3 6 false false (.hole 528) (.split .hat 5 5 false false (.hole 529) skeleton_41))))))
    (.split .spoke 6 6 true false (.hole 533) (.split .spoke 1 7 false false (.hole 534) (.split
    .hat 1 5 false true (.split .spoke 0 6 false false (.hole 535) (.split .spoke 4 8 false false
    (.hole 536) (.split .spoke 6 8 false false (.hole 537) skeleton_42))) (.hole 556))))))))
    (.split .spoke 1 5 true false (.hole 557) (.split .spoke 6 6 true false (.split .spoke 2 7
    false false (.hole 558) (.split .spoke 2 6 false false (.split .spoke 0 7 false false (.hole
    559) (.split .spoke 4 7 false false (.hole 560) (.split .fan1 6 5 true false (.hole 561)
    (.split .fan1 6 6 true false (.split .spoke 1 7 false false (.hole 562) (.split .spoke 3 7
    false false (.hole 563) skeleton_43)) (.split .spoke 1 7 false true (.hole 569) (.split .spoke
    3 7 false false (.hole 570) skeleton_44)))))) (.split .hat 6 5 false true (.split .spoke 0 7
    false false (.hole 579) (.split .spoke 1 7 false false (.hole 580) (.split .spoke 3 7 false
    false (.hole 581) (.split .spoke 4 7 false false (.hole 582) (.split .spoke 1 6 false true
    (.hole 583) skeleton_45))))) (.split .hat 7 5 false false (.hole 595) (.split .fan1 6 6 true
    false (.hole 596) (.split .spoke 3 7 false false (.hole 597) (.split .spoke 4 7 false false
    (.hole 598) (.split .spoke 0 7 false false (.hole 599) skeleton_46)))))))) (.split .spoke 0 7
    false false (.hole 610) (.split .spoke 2 7 false false (.hole 611) (.split .spoke 4 7 false
    false (.hole 612) (.split .spoke 6 7 false false (.split .spoke 1 7 false false (.hole 613)
    (.split .spoke 3 7 false false (.hole 614) (.split .hat 5 5 false true (.split .spoke 0 6 false
    false (.hole 615) skeleton_47) (.split .hat 0 5 false false (.hole 622) skeleton_48)))) (.split
    .spoke 1 7 false false (.hole 630) (.split .spoke 3 7 false false (.hole 631) (.split .hat 6 5
    false true (.split .hat 7 5 false false skeleton_49 skeleton_50) (.split .hat 7 5 false false
    (.hole 656) skeleton_51))))))))))) (.split .spoke 1 5 true false (.hole 670) (.split .spoke 3 5
    true false (.split .hat 3 5 false true (.split .spoke 0 7 false false (.hole 671) (.split
    .spoke 4 7 false false (.hole 672) (.split .spoke 5 7 false false (.hole 673) (.split .spoke 6
    7 false false (.hole 674) (.split .spoke 5 6 false true (.split .spoke 1 7 false false (.hole
    675) (.split .spoke 2 7 false false (.hole 676) (.split .hat 4 5 false false (.hole 677)
    skeleton_52))) (.split .spoke 1 7 false false (.hole 684) (.split .spoke 2 7 false false (.hole
    685) (.split .spoke 1 6 false false (.hole 686) skeleton_53)))))))) (.split .hat 4 5 false
    false (.hole 693) (.split .hat 7 5 false false (.hole 694) (.split .hat 0 5 false false (.hole
    695) (.split .spoke 0 7 false false (.hole 696) (.split .spoke 2 7 false false (.hole 697)
    (.split .spoke 4 7 false false (.hole 698) (.split .spoke 6 7 false false (.hole 699) (.split
    .spoke 1 6 true false (.hole 700) skeleton_54))))))))) (.split .spoke 0 7 false false (.hole
    703) (.split .spoke 2 7 false false (.hole 704) (.split .spoke 4 7 false false (.hole 705)
    (.split .spoke 6 7 false false (.hole 706) (.split .spoke 2 6 false true (.split .spoke 1 7
    false false (.hole 707) (.split .spoke 3 7 false false (.hole 708) (.split .spoke 5 7 false
    false (.hole 709) (.split .spoke 0 6 false false skeleton_55 skeleton_56)))) (.split .spoke 4 6
    false false (.hole 729) (.split .spoke 1 7 false false (.hole 730) (.split .spoke 5 7 false
    false (.hole 731) (.split .spoke 0 6 false true skeleton_57 skeleton_58)))))))))))))))) (.split
    .spoke 0 5 true false (.hole 778) (.split .spoke 1 5 true false (.hole 779) (.split .spoke 2 5
    true false (.hole 780) (.split .spoke 3 5 true false (.hole 781) (.split .spoke 4 5 true false
    (.hole 782) (.split .spoke 5 5 true false (.hole 783) (.split .spoke 6 5 true false (.hole 784)
    (.split .spoke 0 7 false false (.hole 785) (.split .spoke 1 7 false false (.hole 786) (.split
    .spoke 2 7 false false (.hole 787) (.split .spoke 3 7 false false (.hole 788) (.split .spoke 4
    7 false false (.hole 789) (.split .spoke 5 7 false false (.hole 790) (.split .spoke 6 7 false
    false (.hole 791) (.split .spoke 7 7 false false (.hole 792) (.split .hat 1 6 false false
    (.hole 793) skeleton_59)))))))))))))))))

/-- The goals of the holes of `skeleton`. -/
def holes : List ScriptGoal :=
  part1Holes ++ part2Holes ++ part3Holes ++ part4Holes ++ part5Holes ++ part6Holes ++ part7Holes ++
    part8Holes ++ part9Holes ++ part10Holes ++ part11Holes ++ part12Holes ++ part13Holes ++
    part14Holes ++ part15Holes ++ part16Holes ++ part17Holes ++ part18Holes ++ part19Holes ++
    part20Holes

theorem holes_holds (h : CheckHyps theRedpart theDruleFork) : ∀ g ∈ holes, g.Holds := by
  unfold holes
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
    checkScript theRedpart theDruleFork holes c2holes [] (Part.pcons_ 8) (Part.pcons_ 8)
      skeleton = true := by
  decide +kernel

/-- **Hub arity 8 is excluded** (Gonthier's `exclude8`): under the hypotheses `CheckHyps`, no
valid hub has arity 8. -/
theorem arity_ne (h : CheckHyps theRedpart theDruleFork) (G : Hypermap) (x : G.Dart)
    (hx : ValidHub G x) : G.arity x ≠ 8 :=
  arity_ne_of_check h (holes_holds h) c2holes_ok skeleton_ok G x hx

end MetaMathlibExt.FourColor.Present8
