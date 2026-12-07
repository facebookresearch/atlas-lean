/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LGraphSuppressor.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The certificate for `ℓ_6`

The lumped absorption equations of the birth-death Moran process on the ℓ-graph `ℓ_6`
(`lGraph 2`), with mutant fitness `r` and resident fitness `1`, are solved at the 20
states `(k₀, b₀, k₁, b₁)` with `(k₀, b₀) ≤ (k₁, b₁)` lexicographically: the fixation probability
from such a state is `lGraphSixNum r k₀ b₀ k₁ b₁ / lGraphSixDen r`, a quotient of integer
polynomials of degree 17 in `r`. Each of the 19 equations is checked by `ring`, and
`lGraphSix_gap` is the polynomial identity behind the comparison with the well-mixed population.

The polynomials were computed by solving the lumped equations exactly over `ℤ[r]`, as described in
the implementation notes of `Domains.Biology.Ecology.LGraphSuppressor.Basic`; Lean checks them
independently of that computation. The definitions here are undocumented certificate data: the
numerator `lGraphSixNum_k₀_b₀_k₁_b₁` of each state, the table `lGraphSixTable` of these
numerators indexed by `k₀ + 8 (b₀ + 3 (k₁ + 8 b₁))`, the numerator function `lGraphSixNum` read
from it, the denominator `lGraphSixDen` and the gap polynomial `lGraphSixGap`. The equations
are checked by private lemmas, one per state; `lumpedCut_lGraphSix`, `lGraphSix_gap`,
`lGraphSixNum_zero` and `lGraphSixNum_full` are supporting public lemmas.
-/

@[expose] public section

open Domains.Biology.Ecology.BirthDeathMoranLumping

namespace Domains.Biology.Ecology.LGraphSuppressor

-- The numerator of the fixation probability from the state `(0, 0, 0, 1)`.
noncomputable def lGraphSixNum_0_0_0_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 3966463211090400 * r ^ (16 : ℕ) +
  16665756610658400 * r ^ (15 : ℕ) + 45116791999987392 * r ^ (14 : ℕ) +
  88106306078579604 * r ^ (13 : ℕ) + 131502745198625208 * r ^ (12 : ℕ) +
  154475982601706224 * r ^ (11 : ℕ) + 144064682492388496 * r ^ (10 : ℕ) +
  105593148784392692 * r ^ (9 : ℕ) + 59003088569156824 * r ^ (8 : ℕ) +
  23706313856526760 * r ^ (7 : ℕ) + 6114394118695200 * r ^ (6 : ℕ) + 762568671664800 * r ^ (5 : ℕ)

-- The numerator of the fixation probability from the state `(0, 0, 1, 0)`.
noncomputable def lGraphSixNum_0_0_1_0 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 3851918578706400 * r ^ (16 : ℕ) +
  15649435102861800 * r ^ (15 : ℕ) + 40742426827158192 * r ^ (14 : ℕ) +
  75985316933011956 * r ^ (13 : ℕ) + 107365018571274639 * r ^ (12 : ℕ) +
  118193125559504268 * r ^ (11 : ℕ) + 102238441360032462 * r ^ (10 : ℕ) +
  68876931454431276 * r ^ (9 : ℕ) + 35131158277927995 * r ^ (8 : ℕ) +
  12825121536154332 * r ^ (7 : ℕ) + 2997182264932080 * r ^ (6 : ℕ) + 338060546724600 * r ^ (5 : ℕ)

-- The numerator of the fixation probability from the state `(0, 0, 1, 1)`.
noncomputable def lGraphSixNum_0_0_1_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  19931089431452400 * r ^ (15 : ℕ) + 58649326492969692 * r ^ (14 : ℕ) +
  124169845767442914 * r ^ (13 : ℕ) + 200656948019219637 * r ^ (12 : ℕ) +
  255571777503390850 * r ^ (11 : ℕ) + 260193554180124376 * r ^ (10 : ℕ) +
  211501034833713278 * r ^ (9 : ℕ) + 135052671700366453 * r ^ (8 : ℕ) +
  65471063892326350 * r ^ (7 : ℕ) + 22669259037992850 * r ^ (6 : ℕ) +
  4991450534857800 * r ^ (5 : ℕ) + 524257689501000 * r ^ (4 : ℕ)

-- The numerator of the fixation probability from the state `(0, 0, 2, 0)`.
noncomputable def lGraphSixNum_0_0_2_0 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  19786099384796400 * r ^ (15 : ℕ) + 57380363256686292 * r ^ (14 : ℕ) +
  118785909854519514 * r ^ (13 : ℕ) + 186053284673344905 * r ^ (12 : ℕ) +
  227522502830507181 * r ^ (11 : ℕ) + 220338660608821272 * r ^ (10 : ℕ) +
  169012389618736800 * r ^ (9 : ℕ) + 101283147175670277 * r ^ (8 : ℕ) +
  45982165329160569 * r ^ (7 : ℕ) + 14936995734094710 * r ^ (6 : ℕ) +
  3105045373430880 * r ^ (5 : ℕ) + 311610062836800 * r ^ (4 : ℕ)

-- The numerator of the fixation probability from the state `(0, 0, 2, 1)`.
noncomputable def lGraphSixNum_0_0_2_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62110430948048292 * r ^ (14 : ℕ) +
  138425593507954914 * r ^ (13 : ℕ) + 238333665951118245 * r ^ (12 : ℕ) +
  327080768246919157 * r ^ (11 : ℕ) + 363467190344462752 * r ^ (10 : ℕ) +
  328433918611131224 * r ^ (9 : ℕ) + 239847650126356561 * r ^ (8 : ℕ) +
  139120148663284129 * r ^ (7 : ℕ) + 62063826980385606 * r ^ (6 : ℕ) +
  20121580963243920 * r ^ (5 : ℕ) + 4249441046984400 * r ^ (4 : ℕ) + 442768657968000 * r ^ (3 : ℕ)

-- The numerator of the fixation probability from the state `(0, 1, 0, 1)`.
noncomputable def lGraphSixNum_0_1_0_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20051248996796400 * r ^ (15 : ℕ) + 59716114540668792 * r ^ (14 : ℕ) +
  128771206700821464 * r ^ (13 : ℕ) + 213460104753885360 * r ^ (12 : ℕ) +
  281041255794899992 * r ^ (11 : ℕ) + 297996895621182296 * r ^ (10 : ℕ) +
  253939082916722760 * r ^ (9 : ℕ) + 170886794267719296 * r ^ (8 : ℕ) +
  87684535207819640 * r ^ (7 : ℕ) + 32270448921416800 * r ^ (6 : ℕ) +
  7590790242016800 * r ^ (5 : ℕ) + 857906300160000 * r ^ (4 : ℕ)

-- The numerator of the fixation probability from the state `(0, 1, 1, 0)`.
noncomputable def lGraphSixNum_0_1_1_0 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  19923977183036400 * r ^ (15 : ℕ) + 58598954541486792 * r ^ (14 : ℕ) +
  124008969899818314 * r ^ (13 : ℕ) + 200366224911197475 * r ^ (12 : ℕ) +
  255273274333743934 * r ^ (11 : ℕ) + 260084242941427054 * r ^ (10 : ℕ) +
  211656057116134190 * r ^ (9 : ℕ) + 135352556024206279 * r ^ (8 : ℕ) +
  65736114703536202 * r ^ (7 : ℕ) + 22812859386680760 * r ^ (6 : ℕ) +
  5037837565930200 * r ^ (5 : ℕ) + 531210476160000 * r ^ (4 : ℕ)

-- The numerator of the fixation probability from the state `(0, 1, 1, 1)`.
noncomputable def lGraphSixNum_0_1_1_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62255233830272292 * r ^ (14 : ℕ) +
  139720698606332514 * r ^ (13 : ℕ) + 243958780220566755 * r ^ (12 : ℕ) +
  342509275461345106 * r ^ (11 : ℕ) + 392920850516077622 * r ^ (10 : ℕ) +
  369388242763318110 * r ^ (9 : ℕ) + 282146244866966847 * r ^ (8 : ℕ) +
  171597314481741494 * r ^ (7 : ℕ) + 80254114934886460 * r ^ (6 : ℕ) +
  27207831344058000 * r ^ (5 : ℕ) + 5979072477924000 * r ^ (4 : ℕ) + 643429725120000 * r ^ (3 : ℕ)

-- The numerator of the fixation probability from the state `(0, 1, 2, 0)`.
noncomputable def lGraphSixNum_0_1_2_0 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62093606945216292 * r ^ (14 : ℕ) +
  138316174717890714 * r ^ (13 : ℕ) + 238013448579426405 * r ^ (12 : ℕ) +
  326538819977306233 * r ^ (11 : ℕ) + 362920071284361340 * r ^ (10 : ℕ) +
  328201126542323960 * r ^ (9 : ℕ) + 240080442195163825 * r ^ (8 : ℕ) +
  139667267723385541 * r ^ (7 : ℕ) + 62605775249998530 * r ^ (6 : ℕ) +
  20441798334935760 * r ^ (5 : ℕ) + 4358859837048600 * r ^ (4 : ℕ) + 459592660800000 * r ^ (3 : ℕ)

-- The numerator of the fixation probability from the state `(0, 1, 2, 1)`.
noncomputable def lGraphSixNum_0_1_2_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62553199606016292 * r ^ (14 : ℕ) +
  142363424492102514 * r ^ (13 : ℕ) + 255350201540931285 * r ^ (12 : ℕ) +
  374207599493210053 * r ^ (11 : ℕ) + 456605173678586312 * r ^ (10 : ℕ) +
  466998421561817508 * r ^ (9 : ℕ) + 399269179118750985 * r ^ (8 : ℕ) +
  282248678398925609 * r ^ (7 : ℕ) + 161622092396797582 * r ^ (6 : ℕ) +
  72401962241017260 * r ^ (5 : ℕ) + 23889124700419800 * r ^ (4 : ℕ) +
  5172836349330000 * r ^ (3 : ℕ) + 551511192960000 * r ^ (2 : ℕ)

-- The numerator of the fixation probability from the state `(1, 0, 1, 0)`.
noncomputable def lGraphSixNum_1_0_1_0 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  19786099384796400 * r ^ (15 : ℕ) + 57377118169022292 * r ^ (14 : ℕ) +
  118768014180552114 * r ^ (13 : ℕ) + 186009774151126245 * r ^ (12 : ℕ) +
  227463317856487905 * r ^ (11 : ℕ) + 220295880704518014 * r ^ (10 : ℕ) +
  169013773629374514 * r ^ (9 : ℕ) + 101327758602438723 * r ^ (8 : ℕ) +
  46041138063742527 * r ^ (7 : ℕ) + 14979000472154766 * r ^ (6 : ℕ) +
  3121768046657700 * r ^ (5 : ℕ) + 314530641734400 * r ^ (4 : ℕ)

-- The numerator of the fixation probability from the state `(1, 0, 1, 1)`.
noncomputable def lGraphSixNum_1_0_1_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62100695685056292 * r ^ (14 : ℕ) +
  138361089527172714 * r ^ (13 : ℕ) + 238143482137904265 * r ^ (12 : ℕ) +
  326758178250799129 * r ^ (11 : ℕ) + 363141567384822058 * r ^ (10 : ℕ) +
  328295470962033506 * r ^ (9 : ℕ) + 239986097775454279 * r ^ (8 : ℕ) +
  139445771622924823 * r ^ (7 : ℕ) + 62386416976505634 * r ^ (6 : ℕ) +
  20311764776457900 * r ^ (5 : ℕ) + 4313945027766600 * r ^ (4 : ℕ) + 452503920960000 * r ^ (3 : ℕ)

-- The numerator of the fixation probability from the state `(1, 0, 2, 0)`.
noncomputable def lGraphSixNum_1_0_2_0 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 61909769880896292 * r ^ (14 : ℕ) +
  136695962077015314 * r ^ (13 : ℕ) + 231247415570304165 * r ^ (12 : ℕ) +
  308890480292418303 * r ^ (11 : ℕ) + 330990024526005387 * r ^ (10 : ℕ) +
  286135323870520938 * r ^ (9 : ℕ) + 198893325974169675 * r ^ (8 : ℕ) +
  109666488491669259 * r ^ (7 : ℕ) + 46635319765959657 * r ^ (6 : ℕ) +
  14496466693795410 * r ^ (5 : ℕ) + 2954335948606800 * r ^ (4 : ℕ) + 297965775744000 * r ^ (3 : ℕ)

-- The numerator of the fixation probability from the state `(1, 0, 2, 1)`.
noncomputable def lGraphSixNum_1_0_2_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62553199606016292 * r ^ (14 : ℕ) +
  142150776865438314 * r ^ (13 : ℕ) + 253463796379504365 * r ^ (12 : ℕ) +
  366475336189311913 * r ^ (11 : ℕ) + 437116275115420531 * r ^ (10 : ℕ) +
  433228897037121332 * r ^ (9 : ℕ) + 356780533903774507 * r ^ (8 : ℕ) +
  242393784827622505 * r ^ (7 : ℕ) + 133572817723913913 * r ^ (6 : ℕ) +
  57798298895142528 * r ^ (5 : ℕ) + 18505188787496400 * r ^ (4 : ℕ) +
  3903873113046600 * r ^ (3 : ℕ) + 406521146304000 * r ^ (2 : ℕ)

-- The numerator of the fixation probability from the state `(1, 1, 1, 1)`.
noncomputable def lGraphSixNum_1_1_1_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62553199606016292 * r ^ (14 : ℕ) +
  142360503913204914 * r ^ (13 : ℕ) + 255333478867704465 * r ^ (12 : ℕ) +
  374165594755149997 * r ^ (11 : ℕ) + 456546200944004354 * r ^ (10 : ℕ) +
  466953810135049062 * r ^ (9 : ℕ) + 399267795108113271 * r ^ (8 : ℕ) +
  282291458303228867 * r ^ (7 : ℕ) + 161681277370816858 * r ^ (6 : ℕ) +
  72445472763235920 * r ^ (5 : ℕ) + 23907020374387200 * r ^ (4 : ℕ) +
  5176081436994000 * r ^ (3 : ℕ) + 551511192960000 * r ^ (2 : ℕ)

-- The numerator of the fixation probability from the state `(1, 1, 2, 0)`.
noncomputable def lGraphSixNum_1_1_2_0 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62553199606016292 * r ^ (14 : ℕ) +
  142143824078779314 * r ^ (13 : ℕ) + 253417409348431965 * r ^ (12 : ℕ) +
  366331735840624003 * r ^ (11 : ℕ) + 436851224304210679 * r ^ (10 : ℕ) +
  432929012713281506 * r ^ (9 : ℕ) + 356625511621353595 * r ^ (8 : ℕ) +
  242503096066319827 * r ^ (7 : ℕ) + 133871320893560829 * r ^ (6 : ℕ) +
  58089022003164690 * r ^ (5 : ℕ) + 18666064655121000 * r ^ (4 : ℕ) +
  3954245064529500 * r ^ (3 : ℕ) + 413633394720000 * r ^ (2 : ℕ)

-- The numerator of the fixation probability from the state `(1, 1, 2, 1)`.
noncomputable def lGraphSixNum_1_1_2_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62553199606016292 * r ^ (14 : ℕ) +
  142675034554939314 * r ^ (13 : ℕ) + 258117186367637565 * r ^ (12 : ℕ) +
  386147412962372683 * r ^ (11 : ℕ) + 489762217471592549 * r ^ (10 : ℕ) +
  533150410459559790 * r ^ (9 : ℕ) + 499404637283056509 * r ^ (8 : ℕ) +
  400348897647714419 * r ^ (7 : ℕ) + 270951469667800495 * r ^ (6 : ℕ) +
  151090228343087526 * r ^ (5 : ℕ) + 66689717621927358 * r ^ (4 : ℕ) +
  21810772778858100 * r ^ (3 : ℕ) + 4688175474894600 * r ^ (2 : ℕ) + 496360073664000 * r

-- The numerator of the fixation probability from the state `(2, 0, 2, 0)`.
noncomputable def lGraphSixNum_2_0_2_0 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62553199606016292 * r ^ (14 : ℕ) +
  141817128254779314 * r ^ (13 : ℕ) + 250864456672345365 * r ^ (12 : ℕ) +
  356874146305887963 * r ^ (11 : ℕ) + 414902803799927241 * r ^ (10 : ℕ) +
  397394774469768489 * r ^ (9 : ℕ) + 314342485820765025 * r ^ (8 : ℕ) +
  204590443386564585 * r ^ (7 : ℕ) + 108103339432404771 * r ^ (6 : ℕ) +
  44995142160476805 * r ^ (5 : ℕ) + 13903827854117850 * r ^ (4 : ℕ) +
  2837085065347500 * r ^ (3 : ℕ) + 286361580960000 * r ^ (2 : ℕ)

-- The numerator of the fixation probability from the state `(2, 0, 2, 1)`.
noncomputable def lGraphSixNum_2_0_2_1 (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62553199606016292 * r ^ (14 : ℕ) +
  142675034554939314 * r ^ (13 : ℕ) + 257692678242697365 * r ^ (12 : ℕ) +
  383030201108609563 * r ^ (11 : ℕ) + 478881025151220121 * r ^ (10 : ℕ) +
  509278480168330961 * r ^ (9 : ℕ) + 462688419953095093 * r ^ (8 : ℕ) +
  358522656515358385 * r ^ (7 : ℕ) + 234668612625598539 * r ^ (6 : ℕ) +
  126952501715736957 * r ^ (5 : ℕ) + 54568728476359710 * r ^ (4 : ℕ) +
  17436407606028900 * r ^ (3 : ℕ) + 3671853967098000 * r ^ (2 : ℕ) + 381815441280000 * r

-- The common denominator of the fixation probabilities.
noncomputable def lGraphSixDen (r : ℝ) : ℝ :=
  458178529536000 * r ^ (17 : ℕ) + 4348278652370400 * r ^ (16 : ℕ) +
  20337610577756400 * r ^ (15 : ℕ) + 62553199606016292 * r ^ (14 : ℕ) +
  142675034554939314 * r ^ (13 : ℕ) + 258455246914362165 * r ^ (12 : ℕ) +
  389144595227304763 * r ^ (11 : ℕ) + 502587339007746881 * r ^ (10 : ℕ) +
  568281568737487785 * r ^ (9 : ℕ) + 568281568737487785 * r ^ (8 : ℕ) +
  502587339007746881 * r ^ (7 : ℕ) + 389144595227304763 * r ^ (6 : ℕ) +
  258455246914362165 * r ^ (5 : ℕ) + 142675034554939314 * r ^ (4 : ℕ) +
  62553199606016292 * r ^ (3 : ℕ) + 20337610577756400 * r ^ (2 : ℕ) + 4348278652370400 * r +
  458178529536000

-- The numerator at the full state `(2, 1, 2, 1)` is the denominator.
noncomputable def lGraphSixNum_2_1_2_1 (r : ℝ) : ℝ := lGraphSixDen r

-- The numerators, indexed by `k₀ + 8 (b₀ + 3 (k₁ + 8 b₁))`; `0` elsewhere.
noncomputable def lGraphSixTable (r : ℝ) : ℕ → ℝ
  | 192 => lGraphSixNum_0_0_0_1 r
  | 24 => lGraphSixNum_0_0_1_0 r
  | 216 => lGraphSixNum_0_0_1_1 r
  | 48 => lGraphSixNum_0_0_2_0 r
  | 240 => lGraphSixNum_0_0_2_1 r
  | 200 => lGraphSixNum_0_1_0_1 r
  | 32 => lGraphSixNum_0_1_1_0 r
  | 224 => lGraphSixNum_0_1_1_1 r
  | 56 => lGraphSixNum_0_1_2_0 r
  | 248 => lGraphSixNum_0_1_2_1 r
  | 25 => lGraphSixNum_1_0_1_0 r
  | 217 => lGraphSixNum_1_0_1_1 r
  | 49 => lGraphSixNum_1_0_2_0 r
  | 241 => lGraphSixNum_1_0_2_1 r
  | 225 => lGraphSixNum_1_1_1_1 r
  | 57 => lGraphSixNum_1_1_2_0 r
  | 249 => lGraphSixNum_1_1_2_1 r
  | 50 => lGraphSixNum_2_0_2_0 r
  | 242 => lGraphSixNum_2_0_2_1 r
  | 250 => lGraphSixNum_2_1_2_1 r
  | _ => 0

-- The numerators of the fixation probabilities from the states with `(k₀, b₀) ≤ (k₁, b₁)`.
noncomputable def lGraphSixNum (r : ℝ) (k₀ b₀ k₁ b₁ : ℕ) : ℝ :=
  lGraphSixTable r (k₀ + 8 * (b₀ + 3 * (k₁ + 8 * b₁)))

private theorem lGraphSixNum_eq_0_0_0_1 (r : ℝ) :
    lGraphSixNum r 0 0 0 1 = lGraphSixNum_0_0_0_1 r := rfl

private theorem lGraphSixNum_eq_0_0_1_0 (r : ℝ) :
    lGraphSixNum r 0 0 1 0 = lGraphSixNum_0_0_1_0 r := rfl

private theorem lGraphSixNum_eq_0_0_1_1 (r : ℝ) :
    lGraphSixNum r 0 0 1 1 = lGraphSixNum_0_0_1_1 r := rfl

private theorem lGraphSixNum_eq_0_0_2_0 (r : ℝ) :
    lGraphSixNum r 0 0 2 0 = lGraphSixNum_0_0_2_0 r := rfl

private theorem lGraphSixNum_eq_0_0_2_1 (r : ℝ) :
    lGraphSixNum r 0 0 2 1 = lGraphSixNum_0_0_2_1 r := rfl

private theorem lGraphSixNum_eq_0_1_0_1 (r : ℝ) :
    lGraphSixNum r 0 1 0 1 = lGraphSixNum_0_1_0_1 r := rfl

private theorem lGraphSixNum_eq_0_1_1_0 (r : ℝ) :
    lGraphSixNum r 0 1 1 0 = lGraphSixNum_0_1_1_0 r := rfl

private theorem lGraphSixNum_eq_0_1_1_1 (r : ℝ) :
    lGraphSixNum r 0 1 1 1 = lGraphSixNum_0_1_1_1 r := rfl

private theorem lGraphSixNum_eq_0_1_2_0 (r : ℝ) :
    lGraphSixNum r 0 1 2 0 = lGraphSixNum_0_1_2_0 r := rfl

private theorem lGraphSixNum_eq_0_1_2_1 (r : ℝ) :
    lGraphSixNum r 0 1 2 1 = lGraphSixNum_0_1_2_1 r := rfl

private theorem lGraphSixNum_eq_1_0_1_0 (r : ℝ) :
    lGraphSixNum r 1 0 1 0 = lGraphSixNum_1_0_1_0 r := rfl

private theorem lGraphSixNum_eq_1_0_1_1 (r : ℝ) :
    lGraphSixNum r 1 0 1 1 = lGraphSixNum_1_0_1_1 r := rfl

private theorem lGraphSixNum_eq_1_0_2_0 (r : ℝ) :
    lGraphSixNum r 1 0 2 0 = lGraphSixNum_1_0_2_0 r := rfl

private theorem lGraphSixNum_eq_1_0_2_1 (r : ℝ) :
    lGraphSixNum r 1 0 2 1 = lGraphSixNum_1_0_2_1 r := rfl

private theorem lGraphSixNum_eq_1_1_1_1 (r : ℝ) :
    lGraphSixNum r 1 1 1 1 = lGraphSixNum_1_1_1_1 r := rfl

private theorem lGraphSixNum_eq_1_1_2_0 (r : ℝ) :
    lGraphSixNum r 1 1 2 0 = lGraphSixNum_1_1_2_0 r := rfl

private theorem lGraphSixNum_eq_1_1_2_1 (r : ℝ) :
    lGraphSixNum r 1 1 2 1 = lGraphSixNum_1_1_2_1 r := rfl

private theorem lGraphSixNum_eq_2_0_2_0 (r : ℝ) :
    lGraphSixNum r 2 0 2 0 = lGraphSixNum_2_0_2_0 r := rfl

private theorem lGraphSixNum_eq_2_0_2_1 (r : ℝ) :
    lGraphSixNum r 2 0 2 1 = lGraphSixNum_2_0_2_1 r := rfl

-- The gap polynomial, with positive coefficients.
noncomputable def lGraphSixGap (r : ℝ) : ℝ :=
  6737919552000 * r ^ (14 : ℕ) + 103718700055800 * r ^ (13 : ℕ) + 777829284890700 * r ^ (12 : ℕ) +
  3667649343913734 * r ^ (11 : ℕ) + 11718163016378836 * r ^ (10 : ℕ) +
  26682609683596206 * r ^ (9 : ℕ) + 45047664975512512 * r ^ (8 : ℕ) +
  58085201326010742 * r ^ (7 : ℕ) + 58398125329599732 * r ^ (6 : ℕ) +
  46302634035766266 * r ^ (5 : ℕ) + 28918140775478732 * r ^ (4 : ℕ) +
  13935503783560932 * r ^ (3 : ℕ) + 4915880484615488 * r ^ (2 : ℕ) + 1133533266136320 * r +
  128308353012000

set_option maxHeartbeats 4000000 in
-- `ring` normalises integer polynomials of degree about 23 in `r`.
theorem lGraphSix_gap (r : ℝ) :
    (2 * 2 * lGraphSixNum r 0 0 1 0 + 2 * lGraphSixNum r 0 0 0 1) * (r ^ 6 - 1) -
        6 * lGraphSixDen r * r ^ 5 * (r - 1) =
      -((r - 1) ^ 2 * (r ^ 5 * lGraphSixGap r)) := by
  rw [lGraphSixNum_eq_0_0_1_0, lGraphSixNum_eq_0_0_0_1]
  unfold lGraphSixNum_0_0_1_0 lGraphSixNum_0_0_0_1 lGraphSixDen lGraphSixGap
  ring

theorem lGraphSixNum_zero (r : ℝ) : lGraphSixNum r 0 0 0 0 = 0 := rfl

theorem lGraphSixNum_full (r : ℝ) : lGraphSixNum r 2 1 2 1 = lGraphSixDen r := rfl

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_0_0_0_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 0 0 0 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_0_1, lGraphSixNum_eq_0_0_1_1, lGraphSixNum_eq_0_1_0_1,
    lGraphSixNum_zero, lGraphSixNum_0_0_0_1, lGraphSixNum_0_0_1_1, lGraphSixNum_0_1_0_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_0_0_1_0 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 0 0 1 0) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_1_0, lGraphSixNum_eq_0_0_1_1, lGraphSixNum_eq_0_0_2_0,
    lGraphSixNum_eq_1_0_1_0, lGraphSixNum_zero, lGraphSixNum_0_0_1_0, lGraphSixNum_0_0_1_1,
    lGraphSixNum_0_0_2_0, lGraphSixNum_1_0_1_0]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_0_0_1_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 0 0 1 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_0_1, lGraphSixNum_eq_0_0_1_0, lGraphSixNum_eq_0_0_1_1,
    lGraphSixNum_eq_0_0_2_1, lGraphSixNum_eq_0_1_1_1, lGraphSixNum_eq_1_0_1_1, lGraphSixNum_0_0_0_1,
    lGraphSixNum_0_0_1_0, lGraphSixNum_0_0_1_1, lGraphSixNum_0_0_2_1, lGraphSixNum_0_1_1_1,
    lGraphSixNum_1_0_1_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_0_0_2_0 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 0 0 2 0) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero, sub_self,
    lGraphSixNum_eq_0_0_1_0, lGraphSixNum_eq_0_0_2_0, lGraphSixNum_eq_0_0_2_1,
    lGraphSixNum_eq_1_0_2_0, lGraphSixNum_0_0_1_0, lGraphSixNum_0_0_2_0, lGraphSixNum_0_0_2_1,
    lGraphSixNum_1_0_2_0]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_0_0_2_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 0 0 2 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_1_1, lGraphSixNum_eq_0_0_2_0, lGraphSixNum_eq_0_0_2_1,
    lGraphSixNum_eq_0_1_2_1, lGraphSixNum_eq_1_0_2_1, lGraphSixNum_0_0_1_1, lGraphSixNum_0_0_2_0,
    lGraphSixNum_0_0_2_1, lGraphSixNum_0_1_2_1, lGraphSixNum_1_0_2_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_0_1_0_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 0 1 0 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_0_1, lGraphSixNum_eq_0_1_0_1, lGraphSixNum_eq_0_1_1_1,
    lGraphSixNum_0_0_0_1, lGraphSixNum_0_1_0_1, lGraphSixNum_0_1_1_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_0_1_1_0 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 0 1 1 0) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_0_1, lGraphSixNum_eq_0_0_1_0, lGraphSixNum_eq_0_1_1_0,
    lGraphSixNum_eq_0_1_1_1, lGraphSixNum_eq_0_1_2_0, lGraphSixNum_eq_1_0_1_1, lGraphSixNum_0_0_0_1,
    lGraphSixNum_0_0_1_0, lGraphSixNum_0_1_1_0, lGraphSixNum_0_1_1_1, lGraphSixNum_0_1_2_0,
    lGraphSixNum_1_0_1_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_0_1_1_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 0 1 1 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_1_1, lGraphSixNum_eq_0_1_0_1, lGraphSixNum_eq_0_1_1_0,
    lGraphSixNum_eq_0_1_1_1, lGraphSixNum_eq_0_1_2_1, lGraphSixNum_eq_1_1_1_1, lGraphSixNum_0_0_1_1,
    lGraphSixNum_0_1_0_1, lGraphSixNum_0_1_1_0, lGraphSixNum_0_1_1_1, lGraphSixNum_0_1_2_1,
    lGraphSixNum_1_1_1_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_0_1_2_0 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 0 1 2 0) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_2_0, lGraphSixNum_eq_0_1_1_0, lGraphSixNum_eq_0_1_2_0,
    lGraphSixNum_eq_0_1_2_1, lGraphSixNum_eq_1_1_2_0, lGraphSixNum_0_0_2_0, lGraphSixNum_0_1_1_0,
    lGraphSixNum_0_1_2_0, lGraphSixNum_0_1_2_1, lGraphSixNum_1_1_2_0]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_0_1_2_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 0 1 2 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_2_1, lGraphSixNum_eq_0_1_1_1, lGraphSixNum_eq_0_1_2_1,
    lGraphSixNum_eq_1_1_2_1, lGraphSixNum_0_0_2_1, lGraphSixNum_0_1_1_1, lGraphSixNum_0_1_2_1,
    lGraphSixNum_1_1_2_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_1_0_1_0 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 1 0 1 0) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_1_0, lGraphSixNum_eq_1_0_1_0, lGraphSixNum_eq_1_0_1_1,
    lGraphSixNum_eq_1_0_2_0, lGraphSixNum_0_0_1_0, lGraphSixNum_1_0_1_0, lGraphSixNum_1_0_1_1,
    lGraphSixNum_1_0_2_0]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_1_0_1_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 1 0 1 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_1_1, lGraphSixNum_eq_0_1_1_0, lGraphSixNum_eq_1_0_1_0,
    lGraphSixNum_eq_1_0_1_1, lGraphSixNum_eq_1_0_2_1, lGraphSixNum_eq_1_1_1_1,
    lGraphSixNum_eq_1_1_2_0, lGraphSixNum_0_0_1_1, lGraphSixNum_0_1_1_0, lGraphSixNum_1_0_1_0,
    lGraphSixNum_1_0_1_1, lGraphSixNum_1_0_2_1, lGraphSixNum_1_1_1_1, lGraphSixNum_1_1_2_0]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_1_0_2_0 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 1 0 2 0) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_2_0, lGraphSixNum_eq_1_0_1_0, lGraphSixNum_eq_1_0_2_0,
    lGraphSixNum_eq_1_0_2_1, lGraphSixNum_eq_1_1_2_0, lGraphSixNum_eq_2_0_2_0, lGraphSixNum_0_0_2_0,
    lGraphSixNum_1_0_1_0, lGraphSixNum_1_0_2_0, lGraphSixNum_1_0_2_1, lGraphSixNum_1_1_2_0,
    lGraphSixNum_2_0_2_0]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_1_0_2_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 1 0 2 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_0_2_1, lGraphSixNum_eq_1_0_1_1, lGraphSixNum_eq_1_0_2_0,
    lGraphSixNum_eq_1_0_2_1, lGraphSixNum_eq_1_1_2_1, lGraphSixNum_eq_2_0_2_1, lGraphSixNum_0_0_2_1,
    lGraphSixNum_1_0_1_1, lGraphSixNum_1_0_2_0, lGraphSixNum_1_0_2_1, lGraphSixNum_1_1_2_1,
    lGraphSixNum_2_0_2_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_1_1_1_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 1 1 1 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_self, lGraphSixNum_eq_0_1_1_1,
    lGraphSixNum_eq_1_0_1_1, lGraphSixNum_eq_1_1_1_1, lGraphSixNum_eq_1_1_2_1, lGraphSixNum_0_1_1_1,
    lGraphSixNum_1_0_1_1, lGraphSixNum_1_1_1_1, lGraphSixNum_1_1_2_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_1_1_2_0 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 1 1 2 0) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_0_1_2_0, lGraphSixNum_eq_1_0_1_1, lGraphSixNum_eq_1_0_2_0,
    lGraphSixNum_eq_1_1_2_0, lGraphSixNum_eq_1_1_2_1, lGraphSixNum_eq_2_0_2_1, lGraphSixNum_0_1_2_0,
    lGraphSixNum_1_0_1_1, lGraphSixNum_1_0_2_0, lGraphSixNum_1_1_2_0, lGraphSixNum_1_1_2_1,
    lGraphSixNum_2_0_2_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_1_1_2_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 1 1 2 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_self, lGraphSixNum_eq_0_1_2_1,
    lGraphSixNum_eq_1_0_2_1, lGraphSixNum_eq_1_1_1_1, lGraphSixNum_eq_1_1_2_1, lGraphSixNum_full,
    lGraphSixNum_0_1_2_1, lGraphSixNum_1_0_2_1, lGraphSixNum_1_1_1_1, lGraphSixNum_1_1_2_1,
    lGraphSixDen]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_2_0_2_0 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 2 0 2 0) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero, sub_self,
    lGraphSixNum_eq_1_0_2_0, lGraphSixNum_eq_2_0_2_0, lGraphSixNum_eq_2_0_2_1, lGraphSixNum_1_0_2_0,
    lGraphSixNum_2_0_2_0, lGraphSixNum_2_0_2_1]
  ring

set_option maxHeartbeats 1000000 in
-- `ring` normalises integer polynomials of degree about 18 in `r`.
private theorem lumpedCut_lGraphSix_2_0_2_1 (r : ℝ) :
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r)
      (fun _ => 1) (lGraphPsi (lGraphSixNum r)) (lGraphState 2 0 2 1) = 0 := by
  rw [lumpedCut_lGraphState]
  simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    sub_self, lGraphSixNum_eq_1_0_2_1, lGraphSixNum_eq_2_0_2_0, lGraphSixNum_eq_2_0_2_1,
    lGraphSixNum_full, lGraphSixNum_1_0_2_1, lGraphSixNum_2_0_2_0, lGraphSixNum_2_0_2_1,
    lGraphSixDen]
  ring

theorem lumpedCut_lGraphSix (r : ℝ) : ∀ k₀ ≤ 2, ∀ b₀ ≤ 1, ∀ k₁ ≤ 2, ∀ b₁ ≤ 1,
    k₀ < k₁ ∨ (k₀ = k₁ ∧ b₀ ≤ b₁) → ¬(k₀ = 0 ∧ b₀ = 0 ∧ k₁ = 0 ∧ b₁ = 0) →
    ¬(k₀ = 2 ∧ b₀ = 1 ∧ k₁ = 2 ∧ b₁ = 1) →
    lumpedCut lGraphClassAdj (lGraphClassSize 2) (lGraphClassDegree 2) (fun _ => r) (fun _ => 1)
      (lGraphPsi (lGraphSixNum r)) (lGraphState k₀ b₀ k₁ b₁) = 0 := by
  intro k₀ hhi b₀ hb₀ k₁ hk₁ b₁ hb₁ hc h0 h1
  interval_cases k₀ <;> interval_cases b₀ <;> interval_cases k₁ <;> interval_cases b₁ <;>
    first
      | omega
      | with_reducible exact lumpedCut_lGraphSix_0_0_0_1 r |
      with_reducible exact lumpedCut_lGraphSix_0_0_1_0 r |
      with_reducible exact lumpedCut_lGraphSix_0_0_1_1 r |
      with_reducible exact lumpedCut_lGraphSix_0_0_2_0 r |
      with_reducible exact lumpedCut_lGraphSix_0_0_2_1 r |
      with_reducible exact lumpedCut_lGraphSix_0_1_0_1 r |
      with_reducible exact lumpedCut_lGraphSix_0_1_1_0 r |
      with_reducible exact lumpedCut_lGraphSix_0_1_1_1 r |
      with_reducible exact lumpedCut_lGraphSix_0_1_2_0 r |
      with_reducible exact lumpedCut_lGraphSix_0_1_2_1 r |
      with_reducible exact lumpedCut_lGraphSix_1_0_1_0 r |
      with_reducible exact lumpedCut_lGraphSix_1_0_1_1 r |
      with_reducible exact lumpedCut_lGraphSix_1_0_2_0 r |
      with_reducible exact lumpedCut_lGraphSix_1_0_2_1 r |
      with_reducible exact lumpedCut_lGraphSix_1_1_1_1 r |
      with_reducible exact lumpedCut_lGraphSix_1_1_2_0 r |
      with_reducible exact lumpedCut_lGraphSix_1_1_2_1 r |
      with_reducible exact lumpedCut_lGraphSix_2_0_2_0 r |
      with_reducible exact lumpedCut_lGraphSix_2_0_2_1 r

end Domains.Biology.Ecology.LGraphSuppressor
