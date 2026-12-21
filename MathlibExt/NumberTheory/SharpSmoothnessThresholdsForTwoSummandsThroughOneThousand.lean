/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Sharp smoothness thresholds for two summands through one thousand -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def dom : List ℕ :=
  List.range' 2 999

private def rep (n y : ℕ) : Prop :=
  ∃ a b : ℕ, a ∈ Nat.smoothNumbers (y + 1) ∧ b ∈ Nat.smoothNumbers (y + 1) ∧ a ≤ b ∧ a + b = n

private def cnt (n : ℕ) : ℕ :=
  (List.range' 1 (n / 2)).countP
    (fun a ↦ decide (a ∈ Nat.smoothNumbers 8 ∧ n - a ∈ Nat.smoothNumbers 8))

private def bandBlock : ℕ → ℕ
  | 0 => 305593875484862089294393618463984857617
  | 1 => 168676609020380501143181213429047459506
  | 2 => 317596368494942854504458672663956483026
  | 3 => 307544584558727866688120371135990052835
  | 4 => 317591622646002659252335900936781950434
  | 5 => 317015338544399633132478991763983229925
  | 6 => 317581298030790474017677537718414335715
  | 7 => 317560347173043477412631468038987640407
  | 8 => 316267647242493618790341195439679598306
  | 9 => 317594604083768500953669769882038628067
  | 10 => 287024631855160508204211062168544866021
  | 11 => 317596733771442832256515975118999973611
  | 12 => 317596875792701813748436919216761663155
  | 13 => 317596866681637209889165455268329811693
  | 14 => 317596875792874690306447179524760069607
  | 15 => 317596550719714222870070516752329731813
  | 16 => 317549171565488110448274085578477072098
  | 17 => 317591683461355043175736580226795105774
  | 18 => 317347644830612750710833045768126787299
  | 19 => 317513799040972944246899172813206122222
  | 20 => 317596875792872272455024121902036610789
  | 21 => 316231301719023211126333541043080617703
  | 22 => 168723326240652101246984072665892843243
  | 23 => 317596875792867436751097146185752702702
  | 24 => 317596875555191411560562464164741573603
  | 25 => 317596871989924022989931026636279312101
  | 26 => 317596855510466295577349274845553028845
  | 27 => 317595902237214890840396882014307806947
  | 28 => 317581298902300294749525317853290819303
  | 29 => 317596875792875897166447630676552249070
  | 30 => 313609191805512689131878225609017454309
  | 31 => 25483472622
  | _ => 0

private def band (n : ℕ) : ℕ :=
  bandBlock (n / 32) / 16 ^ (n % 32) % 16

private def cutBlock : ℕ → ℕ
  | 0 => 68056473314861836530912596692599709952
  | 1 => 68222626883699492787018779621764248098
  | 2 => 113260609834591902010529528660083487266
  | 3 => 110757965868705714613802947796735832882
  | 4 => 113416419315109360083525269535719567906
  | 5 => 155796557440516409356577305457924977490
  | 6 => 153293218624498004714565753526776181554
  | 7 => 70881123440049856265874094398165439283
  | 8 => 113437191028562567407208806151059812898
  | 9 => 155962102338957917531249789740227179314
  | 10 => 70881775022400578923542398280574129490
  | 11 => 116085871067099561667795425442412065619
  | 12 => 113426806444710484164630283061065626418
  | 13 => 116075524343786508703395487163073393491
  | 14 => 286237482062911562354354048192356766547
  | 15 => 110768999489667534350970604182641661267
  | 16 => 113416421850412979572070840302696542754
  | 17 => 113594260860128287608354730328418644818
  | 18 => 155962102320389118583137150930747863858
  | 19 => 158621207496380839663661743727283754323
  | 20 => 241199456011860059742221341461832881490
  | 21 => 153304295355403972276149687992582484819
  | 22 => 70714929396224799724844655080706889043
  | 23 => 155807629101516316724084020391460557621
  | 24 => 156128293848761119366751997097237754674
  | 25 => 113427453114334705466246477504094360883
  | 26 => 158621853998847633467242254316816520563
  | 27 => 113437191038466239446115012187851535155
  | 28 => 116086598707792526860654169910274127219
  | 29 => 166773765295764642484007535930246517587
  | 30 => 153293908236248109553658072871468356947
  | 31 => 22335936339
  | _ => 0

private def cut (n : ℕ) : ℕ :=
  cutBlock (n / 32) / 16 ^ (n % 32) % 16

private def witnessBlock : ℕ → ℕ
  | 0 => 3891036615194827071333618386795533510431332478546840332495885538792190333705370468352
  | 1 => 8757190864886932941520156066251861498616184004432820953424688851574280559197474521616
  | 2 => 4864305259942745577471506797995934035817725832578024121518979439502586205589417230880
  | 3 => 1976836011754945907799688959332542942657161124239738161889062600084219958840852480544
  | 4 => 8757305774061490147330823289896405585317099555951822768817600179936274655718228361792
  | 5 => 1961740370741548866854926811029739584478811320126672606697182495886879210564416438816
  | 6 => 6810742504055196759389302923090789513994897823409423691449404080100522043204858020416
  | 7 =>
    11663613085001602766935036695487301206179035793095430842488432794632530795534292619784
  | 8 =>
    121447215575081921770651351264137294075447235017449873849419608077164054456674409775744
  | 9 => 3919949545605059201343946209532661546146602376871123134276175373515533291255597892128
  | 10 =>
    26283036980492916778892819790366474620574901229307887445905902906049538306025890251328
  | 11 =>
    7778286387587364480463978622842132248887399448692840549942399312714598202362550616128
  | 12 =>
    9730448429439911951569409624285303895254323625327380861347664602826039136837941330560
  | 13 =>
    14579650683188811526976343317547064174053506557267626730006926354522656954585417521184
  | 14 =>
    10737899007118597727205693738255090494926270424518065033617924587943868095132468836880
  | 15 =>
    24328925861382703756715493827002843088351608886866736811991629003481075042517057536560
  | 16 =>
    2917801710052420816422782752776758536660290495296601494851824721721128623235515548416
  | 17 =>
    73324390319703566758872985006680835564722891258895927432733048928371184820453542201888
  | 18 =>
    6810742504394431395830231883545409769853466208743111470839285229279731069079937090112
  | 19 =>
    8757231840572358903665770270838395665429119424025623075777420787861753746554689688096
  | 20 =>
    10741670992349651810974778586745498430829998404430360073685307129350594718413259014784
  | 21 =>
    3016912117824767358939964435774255749739893252763177837218413563157544367120475238936
  | 22 =>
    5837507207754248814239384135732640798085357310154255574180834912907619639719440432256
  | 23 =>
    31113189927534814604303532258205440087713369072828473326890014803203878279839754752016
  | 24 =>
    14627395840807189239359505938849909389076600293777761197577371011990083380681390949120
  | 25 =>
    78716403552277056803592276071978592925146220602246801425175262224487823694696005799968
  | 26 =>
    61407939382812717621247849972490286989801265553172378622041168365312902205709488251456
  | 27 =>
    262317677819286204144031493587385820210616694916179591636328688564964001599687865401952
  | 28 =>
    26283036980491545422879134770297500014543993536503279999235708969321337139348713767456
  | 29 =>
    13623389903828356382124280804141351229631780778598107466250339367052523731209429815360
  | 30 =>
    248696229965888967421042399092584205794550349433528446359745166283892913006720663945824
  | 31 => 189152446238758018859648
  | _ => 0

private def witness (n : ℕ) : ℕ :=
  witnessBlock (n / 32) / 512 ^ (n % 32) % 512

private def nrBlock : ℕ → ℕ
  | 0 => 332872344335406354559230717293496153608061748224
  | 1 => 422793175457135109601734997092141990597098709256
  | 2 => 375689912637268912863207607204862283864926824746
  | 3 => 292910889899011107236491850914337404769094968523
  | 4 => 329935751283024145124410853196999328099572330827
  | 5 => 197506822430601455345067544410658142401204531500
  | 6 => 241489509391222485178762065932200974054978886861
  | 7 => 604063350853863389938195376993756461535973253550
  | 8 => 375911304351436554333460113781129646298226863308
  | 9 => 241395078055315156123081462566296804432312249519
  | 10 => 525467065438423982245424354207249009196276034830
  | 11 => 235825002791968304769486554504714418381887120524
  | 12 => 337243295761746521762371693303826032616897059278
  | 13 => 328682505025957829042898967455986553295431933130
  | 14 => 7461396139510275895163589708830797385663924400
  | 15 => 386972602091452809035930962384823947516175554737
  | 16 => 282755771035359721426451586423986234377451575660
  | 17 => 471226089880669841557502292763321810770136774892
  | 18 => 148754739064428720651517243611837627419043501137
  | 19 => 327343194159264709488020454892986904864719185227
  | 20 => 11649538723980571016751313978687040837209171087
  | 21 => 201447037542131735728274949454261753651125557395
  | 22 => 782278271119572251066774884778565144499042096396
  | 23 => 190501644236381061242087028878002022611017642126
  | 24 => 202767134448739730194086643856435378912767459471
  | 25 => 284217565893870648897680548338278767478554365201
  | 26 => 96039649686630865099798962600259178643191962826
  | 27 => 238493068571292649467289197199721222271148396754
  | 28 => 325836280881303733273816708573079552982252655825
  | 29 => 274263113846794858150686063923636757758770227306
  | 30 => 115749673039397857921710370567142681847374550131
  | 31 => 16771890486443
  | _ => 0

private def nr (n : ℕ) : ℕ :=
  nrBlock (n / 32) / 32 ^ (n % 32) % 32

private theorem lim (l : List ℕ) (y : ℕ) (hy : 1 ≤ y) : l.foldr max 1 ≤ y ↔ ∀ p ∈ l, p ≤ y := by
  induction l with
  | nil => simp [hy]
  | cons p l ih => simp [List.foldr, max_le_iff, ih]

private theorem bandOK :
    ∀ n : Fin 1001, band n = min 14 (n.val.primeFactorsList.foldr max 1) := by decide +kernel

private theorem sm {n y : ℕ} (hn : 0 < n) (h : n ≤ 1000) (lo : 0 < y) (hi : y ≤ 13) :
    n ∈ Nat.smoothNumbers (y + 1) ↔ band n ≤ y := by
  have e := bandOK ⟨n, by omega⟩; change band n = _ at e;
  rw [e, Nat.mem_smoothNumbers, min_le_iff]; simp only [Nat.lt_succ_iff]; rw [lim _ _ lo];
  constructor
  · exact fun q ↦ Or.inr q.2
  · rintro (q | q)
    · omega
    · exact ⟨hn.ne', q⟩

private theorem up {n x y : ℕ} (h : x ≤ y) : rep n x → rep n y := by
  rintro ⟨a, b, ha, hb, le, e⟩;
  have lift (k : ℕ) (hk : k ∈ Nat.smoothNumbers (x + 1)) : k ∈ Nat.smoothNumbers (y + 1) :=
    ⟨hk.1, fun p hp ↦ lt_of_lt_of_le (hk.2 p hp) (by
  omega)⟩
  exact ⟨a, b, lift _ ha, lift _ hb, le, e⟩

private def good (n : ℕ) : Bool :=
  let a := witness n;
  decide
        (1 ≤ a ∧
          a ≤ n / 2 ∧ 1 ≤ cut n ∧ cut n ≤ 13 ∧ band a ≤ cut n ∧ band (n - a) ≤ cut n) &&
      (List.range' 1 (n / 2)).all (fun b ↦ cut n ≤ max (band b) (band (n - b))) &&
    ((List.range' 1 (n / 2)).countP (fun b ↦ band b ≤ 7 ∧ band (n - b) ≤ 7) == nr n)

private theorem b0 : (List.range' 2 32).all good = true := by decide +kernel

private theorem b1 : (List.range' 34 32).all good = true := by decide +kernel

private theorem b2 : (List.range' 66 32).all good = true := by decide +kernel

private theorem b3 : (List.range' 98 32).all good = true := by decide +kernel

private theorem b4 : (List.range' 130 32).all good = true := by decide +kernel

private theorem b5 : (List.range' 162 32).all good = true := by decide +kernel

private theorem b6 : (List.range' 194 32).all good = true := by decide +kernel

private theorem b7 : (List.range' 226 32).all good = true := by decide +kernel

private theorem b8 : (List.range' 258 32).all good = true := by decide +kernel

private theorem b9 : (List.range' 290 32).all good = true := by decide +kernel

private theorem b10 : (List.range' 322 32).all good = true := by decide +kernel

private theorem b11 : (List.range' 354 32).all good = true := by decide +kernel

private theorem b12 : (List.range' 386 32).all good = true := by decide +kernel

private theorem b13 : (List.range' 418 32).all good = true := by decide +kernel

private theorem b14 : (List.range' 450 32).all good = true := by decide +kernel

private theorem b15 : (List.range' 482 32).all good = true := by decide +kernel

private theorem b16 : (List.range' 514 32).all good = true := by decide +kernel

private theorem b17 : (List.range' 546 32).all good = true := by decide +kernel

private theorem b18 : (List.range' 578 32).all good = true := by decide +kernel

private theorem b19 : (List.range' 610 32).all good = true := by decide +kernel

private theorem b20 : (List.range' 642 32).all good = true := by decide +kernel

private theorem b21 : (List.range' 674 32).all good = true := by decide +kernel

private theorem b22 : (List.range' 706 32).all good = true := by decide +kernel

private theorem b23 : (List.range' 738 32).all good = true := by decide +kernel

private theorem b24 : (List.range' 770 32).all good = true := by decide +kernel

private theorem b25 : (List.range' 802 32).all good = true := by decide +kernel

private theorem b26 : (List.range' 834 32).all good = true := by decide +kernel

private theorem b27 : (List.range' 866 32).all good = true := by decide +kernel

private theorem b28 : (List.range' 898 32).all good = true := by decide +kernel

private theorem b29 : (List.range' 930 32).all good = true := by decide +kernel

private theorem b30 : (List.range' 962 32).all good = true := by decide +kernel

private theorem b31 : (List.range' 994 7).all good = true := by decide +kernel

private theorem checked (n : ℕ) (l : 2 ≤ n) (u : n ≤ 1000) : good n = true := by
  let i : Fin 32 := ⟨(n - 2) / 32, by omega⟩;
  have B :
    ∀ j : Fin 32,
      (List.range' (2 + 32 * j.val) (min 32 (999 - 32 * j.val))).all good = true := by
    intro j; fin_cases j
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
    · exact b7
    · exact b8
    · exact b9
    · exact b10
    · exact b11
    · exact b12
    · exact b13
    · exact b14
    · exact b15
    · exact b16
    · exact b17
    · exact b18
    · exact b19
    · exact b20
    · exact b21
    · exact b22
    · exact b23
    · exact b24
    · exact b25
    · exact b26
    · exact b27
    · exact b28
    · exact b29
    · exact b30
    · exact b31
  exact
    List.all_eq_true.mp (B i) n (List.mem_range'_1.mpr (by dsimp [i]; constructor <;> omega))

private theorem unwrap {n : ℕ} (h : n ∈ dom) : 2 ≤ n ∧ n ≤ 1000 := by
  have q := List.mem_range'_1.mp h; omega

private theorem verifyOne (n : ℕ) (h : n ∈ dom) :
    (0 < cut n ∧ cut n ≤ 13 ∧ ∀ y : ℕ, 0 < y → (rep n y ↔ cut n ≤ y)) ∧ cnt n = nr n := by
  obtain ⟨lo, hi⟩ := unwrap h; have t := checked n lo hi; unfold good at t; dsimp only at t;
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at t
  obtain ⟨⟨⟨aw, ax, cp, cu, ba, bb⟩, every⟩, counted⟩ := t
  have exi : rep n (cut n) :=
    ⟨witness n, n - witness n, (sm aw (by omega) cp cu).mpr ba,
      (sm (by omega) (by omega) cp cu).mpr bb, by omega, by omega⟩
  refine ⟨⟨cp, cu, ?_⟩, ?_⟩
  · intro y yp; constructor
    · rintro ⟨a, b, ha, hb, ab, eq⟩; by_cases smally : y ≤ 13
      · have apos := ha.1; have bpos := hb.1;
        have e :=
          of_decide_eq_true
            (List.all_eq_true.mp every a (List.mem_range'_1.mpr ⟨by omega, by omega⟩));
        change cut n ≤ max (band a) (band (n - a)) at e; rw [show n - a = b by omega] at e;
        exact
          e.trans
            (max_le ((sm (by omega) (by omega) yp smally).mp ha)
              ((sm (by omega) (by omega) yp smally).mp hb))
      · omega
    · intro hy; exact up hy exi
  · unfold cnt; rw [← counted]; apply List.countP_congr; intro a ha;
    have z := List.mem_range'_1.mp ha; simp only [decide_eq_true_eq];
    rw [sm (by omega : 0 < a) (by omega) (by decide : 0 < 7) (by decide),
      sm (by omega : 0 < n - a) (by omega) (by decide : 0 < 7) (by decide)]

private theorem stats :
    dom.filter (fun n ↦ cnt n == 0) =
        [311, 479, 551, 619, 622, 671, 719, 839, 851, 933, 937, 958] ∧
      (Nat.smoothNumbersUpTo 1000 8).card = 141 ∧
        (dom.map cnt).sum = 8087 ∧ (∀ n ∈ dom, cnt n ≤ 23 ∧ (cnt n = 23 ↔ n = 840)) := by
  have eq (n : ℕ) (h : n ∈ dom) := (verifyOne n h).2
  have h : dom.filter (fun n ↦ cnt n == 0) = dom.filter (fun n ↦ nr n == 0) :=
    List.filter_congr (fun n hn ↦ by rw [eq _ hn])
  rw [h, List.map_congr_left eq];
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩; intro n hn;
  rw [eq n hn]; exact (by decide +kernel : ∀ n ∈ dom, nr n ≤ 23 ∧ (nr n = 23 ↔ n = 840)) _ hn

/-- **Sharp smoothness thresholds for two summands through one thousand**

For $2\le n\le1000$ let $b(n)$ be the least positive $y$ such that $n=a+b$ with
$1\le a\le b$ and no prime divisor of either summand exceeding $y$. At thresholds
$1,2,3,5,7,11,13$ the counts are $1,53,394,430,109,10,2$. Only $479,958$ need 13.
At seven the exceptions are $311,479,551,619,622,671,719,839,851,933,937,958$.
The 141 seven-smooth integers at most 1000 give 8087 unordered pairs of sum at most
1000, allowing equal summands. Sum 840 alone reaches 23 representations.

Source: Andrew Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=39),
MSRI Publications 44 (2008), §5.5, pp. 305–306, the smooth Goldbach problem.
The bounded thresholds and representation counts are derived here. -/
public theorem sharp_smoothness_thresholds_for_two_summands_through_one_thousand :
    let dom : List ℕ := List.range' 2 999
    let rep (n y : ℕ) : Prop :=
      ∃ a b : ℕ,
        a ∈ Nat.smoothNumbers (y + 1) ∧ b ∈ Nat.smoothNumbers (y + 1) ∧ a ≤ b ∧ a + b = n
    let cnt (n : ℕ) : ℕ :=
      (List.range' 1 (n / 2)).countP
        (fun a ↦ decide (a ∈ Nat.smoothNumbers 8 ∧ n - a ∈ Nat.smoothNumbers 8))
    (∃ b : ℕ → ℕ,
        (∀ n ∈ dom, 0 < b n ∧ b n ≤ 13 ∧ ∀ y : ℕ, 0 < y → (rep n y ↔ b n ≤ y)) ∧
          ([1, 2, 3, 5, 7, 11, 13] : List ℕ).map (fun y ↦ dom.countP (fun n ↦ b n == y)) =
              [1, 53, 394, 430, 109, 10, 2] ∧
            dom.filter (fun n ↦ b n == 13) = [479, 958]) ∧
      (dom.filter (fun n ↦ cnt n == 0) =
          [311, 479, 551, 619, 622, 671, 719, 839, 851, 933, 937, 958] ∧
        (Nat.smoothNumbersUpTo 1000 8).card = 141 ∧
          (dom.map cnt).sum = 8087 ∧ (∀ n ∈ dom, cnt n ≤ 23 ∧ (cnt n = 23 ↔ n = 840))) := by
  intro dom rep cnt
  exact ⟨⟨cut, fun n h ↦ (verifyOne n h).1, by decide +kernel, by decide +kernel⟩, stats⟩

end MetaMathlibExt
