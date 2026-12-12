/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticSurdQuotients
public import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Function GenContFract Pell Pell.Solution₁

private def stride (d a : ℤ) : ℕ → ℤ × ℤ → Option (ℤ × ℤ)
  | 0,s => some s
  | n+1,(m,q) => if 0 < q then
    let b := (m+a)/q*q-m
    stride d a n (b,(d-b*b)/q)
  else none

private lemma stride_ok (d a : ℤ) (hf : ⌊Real.sqrt d⌋ = a) (n : ℕ) (s t : ℤ × ℤ)
    (h : stride d a n s = some t) : (surdCFStep d)^[n] s=t := by
  induction n generalizing s with
  | zero => exact Option.some.inj h
  | succ n ih =>
    obtain ⟨m,q⟩ := s; rw [stride] at h; split_ifs at h with hq
    · rw [Function.iterate_succ_apply]; apply ih
      have eq : ⌊((m:ℝ)+Real.sqrt d)/q⌋=(m+a)/q := by
        lift q to ℕ using hq.le
        rw [Int.cast_natCast,Int.floor_div_natCast,Int.floor_intCast_add,hf]
      simpa only [surdCFStep,eq,pow_two] using h

private def frac (x : ℝ) := (Int.fract x)⁻¹
private lemma start {d a : ℤ} (sq : 0 ≤ (d : ℝ)) (fl : ⌊Real.sqrt d⌋ = a) (h : d ≠ a ^ 2) :
    frac (Real.sqrt d)=(a+Real.sqrt d)/(d-a^2) := by
  have hd : (d:ℝ)≠(a:ℝ)^2 := by exact_mod_cast h
  have nz : Real.sqrt d - a ≠ 0 := by
    intro e; have t := Real.sq_sqrt sq; rw [sub_eq_zero.mp e] at t; exact hd t.symm
  rw [frac,Int.fract,fl]; field_simp [sub_ne_zero.mpr hd,nz]
  nlinarith [Real.sq_sqrt sq]
private lemma periodCert (d a : ℤ) (L s t : ℕ) (M Q M' Q' : ℤ)
    (hd : 0 < d) (ns : ¬IsSquare d) (fl : ⌊Real.sqrt d⌋ = a) (hq : 0 < d - a ^ 2)
    (pr : 0 < L) (all : (surdCFStep d)^[L] (a, d - a ^ 2) = (a, d - a ^ 2))
    (left : (surdCFStep d)^[s] (a, d - a ^ 2) = (M, Q))
    (right : (surdCFStep d)^[t] (a, d - a ^ 2) = (M', Q'))
    (bad : (M + Real.sqrt d) / Q ≠ (a + Real.sqrt d) / (d - a ^ 2))
    (bad' : (M' + Real.sqrt d) / Q' ≠ (a + Real.sqrt d) / (d - a ^ 2))
    (classify : ∀ k ∈ L.divisors, k = L ∨ k ∣ s ∨ k ∣ t) :
    Function.minimalPeriod frac (frac (Real.sqrt d)) = L := by
  let st : ℤ × ℤ := (a,d-a^2)
  have forward (n : ℕ) (v : ℤ × ℤ) (hn : (surdCFStep d)^[n] st=v) :
      frac^[n] (frac (Real.sqrt d))=(v.1+Real.sqrt d)/v.2 := by
    have hh := (surdCFStep_iterate hd ns st hq.ne' (dvd_refl _) n).2.2
    rw [hn] at hh
    rw [start (by exact_mod_cast hd.le) fl (by omega)]; exact_mod_cast hh
  have closed : IsPeriodicPt frac L (frac (Real.sqrt d)) := by
    change frac^[L] _ = _; rw [forward _ _ all,start (by exact_mod_cast hd.le) fl (by omega)]
    norm_cast
  have small (j : ℕ) (v : ℤ × ℤ) (hv : (surdCFStep d)^[j] st=v)
      (no : (v.1+Real.sqrt d)/v.2≠(a+Real.sqrt d)/(d-a^2)) :
      ¬Function.minimalPeriod frac (frac (Real.sqrt d)) ∣ j := by
    intro e; have eq := (isPeriodicPt_iff_minimalPeriod_dvd.mpr e).eq
    rw [forward _ _ hv,start (by exact_mod_cast hd.le) fl (by omega)] at eq; exact no eq
  exact (classify _ (Nat.mem_divisors.mpr ⟨closed.minimalPeriod_dvd,pr.ne'⟩)).resolve_right
    (not_or.mpr ⟨small _ _ left bad,small _ _ right bad'⟩)

-- Arithmetic checkpoints keep each kernel reduction short.
private def verify (d a : ℤ) : List (ℕ × ℤ × ℤ) → ℤ × ℤ → Bool
  | [],_ => true
  | (n,b)::xs,v => stride d a n v == some b && verify d a xs b
private def steps : List (ℕ × ℤ × ℤ) → ℕ
  | [] => 0
  | (n,_)::xs => n + steps xs
private def finish : List (ℕ × ℤ × ℤ) → ℤ × ℤ → ℤ × ℤ
  | [],v => v
  | (_,w)::xs,_ => finish xs w
private lemma verify_ok (d a : ℤ) (hf : ⌊Real.sqrt d⌋ = a) (xs) (s : ℤ × ℤ)
    (ok : verify d a xs s = true) : (surdCFStep d)^[steps xs] s = finish xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons v xs ih =>
    rcases v with ⟨n,w⟩; simp only [verify,Bool.and_eq_true,beq_iff_eq] at ok
    simp only [steps,finish,Nat.add_comm n,Function.iterate_add_apply]
    rw [stride_ok _ _ hf _ _ _ ok.1]; exact ih _ ok.2

private def largeFirst : List (ℕ × ℤ × ℤ) :=
  [(320,6069737,20817095),(320,7132647,13915655),(320,16566884,31714184),
    (320,18072020,16423112),(320,17775782,14033876),(320,6688973,14323319),
    (320,3884073,22809335),(320,16485882,18693300),(320,14678372,30419087),
    (320,13290172,9580808),(320,18510330,21606164),(320,20039259,1688727),
    (320,10486218,17475575),(320,19150612,13455560),(320,15751842,22294740),
    (320,19760103,1048823),(320,15423984,7948632),(320,19099641,34106663),
    (320,14824530,13051892),(320,19231118,1280375),(320,19942285,516263),
    (320,11262730,22464767),(320,17145118,6060500),(320,17114728,29914799),
    (320,17034907,23994599),(320,11716250,31275188),(320,18909524,17381927),
    (320,15951957,6463695),(320,20172558,2363567),(320,15272772,5104776),
    (320,20025423,8120255),(320,10858307,21475775),(320,18237856,3063704),
    (320,19870488,23340504),(320,12841678,20910644),(320,4961768,18827255),
    (320,9221487,12969935),(320,20022480,11033112),(320,6343641,24416607),
    (320,11873899,11599271),(320,14157280,9676376),(320,13466478,7050711),
    (320,15961073,17825639),(320,8300150,20907092),(320,14449358,17268020),
    (320,19867683,699215),(320,15526795,10609079),(320,12178454,29332679),
    (320,17039778,20852135),(320,19161464,13527983),(320,5297862,23923380),
    (320,2324382,21130100),(320,16439698,20391668),(320,11375943,14073575),
    (320,5800407,20860815),(320,19607362,29083988),(320,15907166,22872212),
    (320,10777798,16625780),(320,18546297,2952815),(320,20207440,493919),
    (320,13793943,15979295),(320,9034580,15154376),(320,14815402,26453588),
    (320,5373886,22297439),(320,19103472,21642983),(320,10779191,14271479),
    (320,9566968,18202175),(320,6346043,19003127),(320,19697490,24283551),
    (320,11010872,20280728),(320,19563390,4644692),(320,15977900,6223304),
    (320,18686877,4354383),(320,11818002,14795255),(320,12029178,10356276),
    (320,18746520,10211736),(320,18016224,11937063),(320,16633804,29184671),
    (320,15572943,8753975),(320,13231086,14377044),(320,6261968,21617063),
    (320,17369784,3436824),(320,17803457,22387295),(320,14023328,21737624),
    (320,16130982,13962900),(320,19123479,5152199),(320,14335042,9659327),
    (320,18448908,13990280),(320,19545552,1276239),(320,17764827,3618215),
    (320,16606803,6644447),(320,18295371,7828383),(320,19308798,2283060),
    (320,20102749,1270631),(320,13399722,11521055),(320,12725878,16285940),
    (320,9949052,14262071),(320,8230872,13678040),(320,19991748,19603976),
    (320,18590608,8907863),(320,12407414,24532052),(320,18272772,13711535),
    (320,6716352,20774360),(320,16347276,18000968),(320,6707932,23700743),
    (320,4888989,15551879),(320,17645397,22380599),(320,18084870,4087487),
    (320,2074643,18279071),(320,20135028,637320),(320,12970800,10216967),
    (320,17681388,5491272),(320,13589616,25962767),(320,19559842,1497044),
    (320,5499712,19232111),(320,17798952,3176879),(320,15341898,7809780),
    (320,11955258,16573620),(320,18423676,13582439),(320,12978960,25386479),
    (320,8392692,15663560),(320,13371324,21111879),(320,19396853,15653447),
    (320,19112885,26672183),(320,19689750,754676),(320,18484884,2137736),
    (320,18994392,6687320),(320,16800812,24625160),(320,12224422,12166580),
    (320,17362538,16080116),(320,20098290,2722964),(320,16980720,3611879),
    (320,20066207,17099759),(320,19880352,40077791),(320,18243924,7322696),
    (320,15434850,14055663),(320,19668891,2660367),(320,11300450,29284727),
    (320,18701638,18915860),(320,18946367,21230495),(320,9168498,17256455),
    (320,20222964,200136),(320,18594730,1849991),(320,17411028,4902735),
    (320,18987668,5849480),(320,19789694,23124692),(320,16559963,18067343),
    (320,20148054,2165511),(320,18345693,7163175),(320,18329262,27650420),
    (320,20047328,4579055),(320,20047048,8641415),(320,19722918,26122575),
    (320,19038855,11071847),(320,14263641,8248863),(320,15382053,7553559),
    (320,1077877,21237215),(320,20014610,4197599),(320,16304681,29294471),
    (320,7397838,19976340),(320,17091381,34224791),(320,6614570,17503604),
    (320,18525342,14278260),(320,18796867,17860295),(320,19807527,837471),
    (320,7904072,14769095),(320,4611348,24191279),(320,19371297,1178735),
    (320,13730808,20746712),(320,12255898,11946479),(320,12658638,11793711),
    (320,14780894,33140852),(320,19491279,2116047),(320,9519018,14494548),
    (320,16538992,13606424),(320,5939022,16722228),(320,19719027,16205615),
    (320,14531843,11867567),(320,17055222,17653908),(320,13297532,10854359),
    (320,10224894,10922196),(320,19935570,3469044),(320,16134800,8546072),
    (320,19373343,19017935),(320,12183512,18802328),(320,15965805,22398087),
    (320,3587556,18800183),(320,16679033,8075063),(320,11783436,15979647),
    (320,6882022,20748983),(320,15726222,8822964),(320,7628559,13235591),
    (320,2775923,22292591),(320,19704471,4873503),(320,8668506,15915983),
    (320,14039494,13838039),(320,12272170,21551444),(320,16914282,14968436),
    (320,9904594,19279988),(320,6216768,20406872),(320,20005033,30064415),
    (320,18606118,8630375),(320,7604960,19693784),(320,14519676,13730639),
    (320,16060858,21761108),(320,12585348,8598215),(320,18337005,10656399),
    (320,17608122,7777343),(320,13813657,19620095),(320,12451670,26199263),
    (320,18657273,27382935),(320,11794888,13214495),(320,17155244,3480776),
    (320,19368607,39335687),(320,20059718,8460119),(320,12256620,10884488),
    (320,19854539,20038079),(320,18455868,1928615),(320,19931142,1401015),
    (320,8960778,12162036),(320,20114763,1520735),(320,14112000,27486296),
    (320,18161492,3241160),(320,15987762,29735615),(320,10726770,13856916),
    (320,17813603,13313495),(320,9377636,25403831),(320,15215018,12940487),
    (320,17507787,33225335),(320,7669863,20986943),(320,16571878,4634999),
    (320,19757211,2007183),(320,11343999,11842151),(320,18076898,23661428),
    (320,14089112,23805080),(320,13398360,30656856),(320,6557319,15530231),
    (320,17959935,10231583),(320,12784893,17084199),(320,19522767,24306015),
    (320,19673811,1309703),(320,16205503,14894087),(320,10979374,15265652),
    (320,17959297,10689047),(320,20241832,23086808),(320,17903468,3953015),
    (320,12383694,14378663),(320,17952924,2874632),(320,14621082,9477300),
    (320,19497429,3796887),(320,16127864,15018167),(320,18674622,3278420),
    (320,11369900,11134856),(320,10803608,18508376),(320,3782670,17416244),
    (320,10874004,23893064),(320,9871797,26894111),(320,3397393,23095775),
    (320,15969432,4351640),(320,1729560,20242712),(320,15737598,13234388),
    (320,18908493,1499735),(320,17241158,37377527),(320,14981550,8192351),
    (320,19746432,874200),(320,19252478,24863156),(320,14566797,6992895),
    (320,11259768,21317336),(320,6914348,24903815),(320,17380842,7223124),
    (320,9626979,16119311),(320,14197246,29772431),(320,18611582,2302775),
    (320,5915378,18265268),(320,11132547,28668351),(320,15873704,5249816),
    (320,9574732,20488520),(320,17080308,6482255),(320,14106962,9384308),
    (320,18776142,8459220),(320,11743641,18986063),(320,3632650,17191412),
    (320,19959697,9411695),(320,5313687,15599415),(320,15491214,5830292),
    (320,16307695,6044783),(320,9521536,14552408),(320,19514287,6382199),
    (320,20214218,128180),(320,17251412,3015767),(320,20180512,30370031),
    (320,10816418,9758591),(320,9489277,12266135),(320,19813636,4875272),
    (320,11748036,17429576),(320,17833528,36250136),(320,17283343,8961575),
    (320,11220398,16217255),(320,18348482,11523188),(320,17452563,34724135),
    (320,7964353,15306815),(320,19909774,560951),(320,18252267,4005935),
    (320,18761867,14848151),(320,15653880,4624751),(320,19577430,1097876),
    (320,8280404,17515784),(320,20126646,396791),(320,11076476,16161416),
    (320,14700552,6707928),(320,17209242,4371380),(320,19979460,18266888),
    (320,13525494,10782932),(320,16054380,9989832),(320,18359292,6423095),
    (320,18585118,21937940),(320,9051775,13521647),(187,20253728,2347585)]
private lemma largeFirstChecked :
    verify 410286423278424 20255528 largeFirst (20255528,8719640) = true := by
  decide +kernel

private def largeSecond : List (ℕ × ℤ × ℤ) :=
  [(320,18942075,2947569),(320,5766432,15628200),(320,16847193,4771825),
    (320,11956356,28995873),(320,19686737,2637985),(320,18225007,10393993),
    (320,18026446,10411564),(320,13531874,8524972),(320,6483883,25330585),
    (320,13318602,21853612),(320,10159501,11687929),(320,20208642,63820),
    (320,13720838,27652780),(320,17590091,6087673),(320,9386121,18245473),
    (320,17535268,37409656),(320,19827192,4305697),(320,12994993,20647705),
    (320,13757238,25794465),(320,19443413,7402945),(320,12639477,18129633),
    (320,14216564,26865073),(320,13586320,32792488),(320,13238223,10479417),
    (320,15343118,14793025),(320,17072627,4974985),(320,10057544,27599929),
    (320,8049118,13919500),(320,9923536,10748497),(320,572925,20498361),
    (320,2520882,19937625),(320,5101796,16381897),(320,12576690,16221804),
    (320,18340788,5203185),(320,18263190,33791244),(320,17713559,5276209),
    (320,17073753,9758785),(320,15343305,7929769),(320,17163924,3210729),
    (320,10673844,21687649),(320,11830523,12594145),(320,11705514,26425932),
    (320,14486802,32580465),(320,18481572,14910520),(320,9273502,26677036),
    (320,19997747,353929),(320,7256337,13375153),(320,7015452,17168440),
    (320,13828278,12509260),(320,17525578,8242705),(320,18163962,9647313),
    (320,15280648,33288040),(320,16867944,20231016),(320,18636868,2055736),
    (320,7333084,24371512),(320,10160328,15312705),(320,17247510,18062137),
    (320,8016718,16909561),(320,18458858,9527785),(320,4443243,24171625),
    (320,15389478,15094545),(320,17678864,6463513),(320,18866408,1543705),
    (320,14628673,17331241),(320,13781652,16732545),(320,14928006,18811468),
    (320,18786948,5353720),(320,15024202,6792193),(320,16449313,25760641),
    (320,9726732,13706680),(320,16386654,5691361),(320,3895752,18921457),
    (320,16695097,14457073),(320,13968063,20426737),(320,13087512,16621665),
    (320,13306440,8635993),(320,15694431,32927073),(320,10632714,10990849),
    (320,19457288,1568296),(320,16723133,17615761),(320,16983142,23142865),
    (320,16376415,25374001),(320,19908590,423889),(320,19742812,24949873),
    (320,8702380,20262328),(320,12188253,30277185),(320,19520914,7029169),
    (320,18438882,19603500),(320,20074043,1066585),(320,4137290,17724337),
    (320,17259198,19579345),(320,12145383,28790745),(320,6596907,15201825),
    (320,20030660,367753),(320,12893848,26039080),(320,17826996,21687649),
    (320,19855990,1345201),(320,5232772,15795385),(320,13794978,20905105),
    (320,5494203,23162073),(320,19563917,1556305),(320,18212604,8452536),
    (320,19161698,1452553),(320,16620030,32744908),(320,8737498,16626985),
    (320,20183209,27903649),(320,12998382,14616625),(320,11400372,26038072),
    (320,17775357,13689985),(320,10171602,29114572),(320,19440558,4340697),
    (320,18506462,1817260),(320,16426326,31748073),(320,18379377,2284305),
    (320,20247640,31326376),(320,20247201,25369),(320,954912,20356840),(320,20160092,5985961),
    (320,11131722,23927820),(320,20039853,6424665),(320,17366916,4322872),
    (320,573193,20184025),(320,10559528,16583161),(320,20254143,13225),(320,18781557,3909049),
    (320,13283886,33046321),(320,12561222,9513865),(320,17338743,6424345),
    (320,2379727,21687649),(320,15001030,5273356),(320,15576291,10464721),
    (320,19583283,2618113),(320,14598641,10846753),(320,10604748,10893624),
    (320,16490602,6994156),(320,16830942,4440748),(320,19660548,959953),
    (320,17708096,17750929),(320,7795332,21990840),(320,8094569,18595273),
    (320,13864398,13762060),(320,19497383,1630777),(320,20152982,405868),
    (320,11794000,26996776),(320,5885347,19345153),(320,16128948,29347593),
    (320,15756262,16681729),(320,18912642,3109164),(320,13317590,10205644),
    (320,12764837,21687649),(320,19257498,14937036),(320,9905100,21921729),
    (320,3509638,22448140),(320,16072802,35004985),(320,20154901,12275113),
    (320,20252090,10924),(320,19655515,16098721),(320,19866302,1944385),
    (320,14854218,28308921),(320,15677469,33685089),(320,18958491,1601961),
    (320,14551847,6940873),(320,5163757,17451505),(320,9514607,18328297),
    (320,19033675,6858553),(320,5379082,20695756),(320,3210466,18053644),
    (320,10889803,9885577),(320,18901080,25379673),(320,19436910,13490233),
    (320,15953472,6233665),(320,14665143,5894025),(320,19316057,15826633),
    (320,14088052,16048120),(320,4254735,23215201),(320,9505027,17963785),
    (320,3282170,19609921),(320,10800127,21051937),(320,17618457,5725185),
    (320,19951976,15903976),(320,7620118,26920300),(320,13657752,6688936),
    (320,17132813,31175281),(320,15058296,30230376),(320,19191432,5109864),
    (320,10342971,27762793),(320,16175868,6165625),(320,17071318,6022060),
    (320,17880366,15698593),(320,14079849,24706969),(320,8176632,24412425),
    (320,11725770,10311436),(320,13971000,21687649),(320,14791029,17979313),
    (320,14021560,20059048),(320,20096594,4490161),(320,13443614,17922892),
    (320,15023708,19316152),(320,17714621,4847089),(320,11866932,29559145),
    (320,5885738,19438252),(320,19596922,1870828),(320,17997234,18005289),
    (320,19610393,991225),(320,11642807,9705025),(320,7930584,27337192),
    (320,18004752,3570009),(320,14404075,19555537),(320,19612585,3777313),
    (320,20151818,24579340),(320,18572686,3454924),(320,5859396,22574392),
    (320,11373776,18607537),(320,4590013,21927145),(320,11469492,15517945),
    (320,9409710,23202348),(320,3374730,18697009),(320,12142040,26513041),
    (320,14418488,13405945),(320,19816602,4420012),(320,15926172,12648001),
    (320,19582233,4423441),(320,17632787,24155497),(320,4397577,18559545),
    (320,16168922,5846764),(320,19318227,9639393),(320,12339548,14199145),
    (320,9543393,25717497),(320,17422902,4443657),(320,19407887,3370753),
    (320,12652708,17047585),(320,4406549,19218409),(320,17970560,27860233),
    (320,9215070,27788524),(320,17858128,28288936),(320,18568644,12412024),
    (320,17558224,24924001),(320,19179327,4863345),(320,14822536,10615144),
    (320,14845624,6952969),(320,16946598,6541089),(320,5620720,19150888),
    (320,16508896,11378833),(320,12139970,30143353),(320,11298702,23248492),
    (320,13223558,22596940),(320,17392578,31026345),(320,15787006,25589932),
    (320,18232148,2103145),(320,19678243,10368625),(320,9570407,17434417),
    (320,18806179,6025321),(320,19273516,22168441),(320,4612338,24031617),
    (320,19496129,7074841),(320,12714479,25271929),(320,17547164,4071769),
    (320,16570885,4543081),(320,6131056,21645352),(320,20254900,926641),
    (320,15239695,8000353),(320,17598076,5337649),(320,14810785,6174961),
    (320,9590640,28565233),(320,8898062,14711020),(320,6975577,19222105),
    (320,14394282,13047225),(320,15776499,6571401),(320,19588307,4112425),
    (320,20180968,88225),(320,20220027,311865),(320,16954047,25034713),
    (320,15800967,18964401),(320,10573156,19316152),(320,20200887,105385),
    (320,15134168,10324825),(320,6611031,17743713),(320,1727747,21687649),
    (320,9366723,11651865),(320,3867343,20925865),(320,19331964,11318008),
    (320,20019892,29247145),(320,14932812,10454145),(320,17494619,11852017),
    (320,14521032,30495705),(320,10370321,13209673),(320,15794078,30554665),
    (320,12106788,20276664),(320,17141688,28338216),(320,16454466,10920529),
    (320,16943843,15358225),(320,19969188,475512),(320,15512448,7302120),
    (320,15600258,8388172),(320,4226421,20478417),(320,7500831,16581273),
    (320,15134547,7259305),(320,5008018,24332620),(320,20149588,2413849),
    (320,19719021,5561161),(320,13923296,17360872),(320,14292732,15484225),
    (320,8102522,24476236),(320,16478677,5229361),(320,15876521,27692809),
    (320,11483514,22711276),(320,16737258,21687649),(320,14902007,10188865),
    (320,7413944,21687649),(320,17752350,12573033),(320,19793058,1957708),
    (320,17613858,4348012),(320,18130386,32648716),(320,19190518,20821420),
    (320,18610980,36045816),(320,6447663,18312585),(320,19791938,15550705),
    (187,20255528,8719640)]
private lemma largeSecondChecked :
    verify 410286423278424 20255528 largeSecond (20253728,2347585) = true := by
  decide +kernel
private lemma largePeriod : minimalPeriod frac (frac (Real.sqrt 410286423278424)) = 203254 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤410286423278424)
  have bounds : 20255528<Real.sqrt 410286423278424 ∧ Real.sqrt 410286423278424<20255529 := by
    constructor <;> nlinarith [Real.sqrt_nonneg (410286423278424:ℝ)]
  have fl : ⌊Real.sqrt 410286423278424⌋=20255528 :=
    Int.floor_eq_iff.mpr (by norm_num; exact ⟨bounds.1.le,bounds.2⟩)
  have a1 : (surdCFStep 410286423278424)^[101627] (20255528,8719640)=(20253728,2347585) :=
    by
      have h := verify_ok _ _ fl _ _ largeFirstChecked
      rw [show steps largeFirst = 101627 by decide +kernel,
        show finish largeFirst (20255528,8719640)=(20253728,2347585) by decide +kernel] at h
      exact h
  have a2 : (surdCFStep 410286423278424)^[101627] (20253728,2347585)=(20255528,8719640) :=
    by
      have h := verify_ok _ _ fl _ _ largeSecondChecked
      rw [show steps largeSecond = 101627 by decide +kernel,
        show finish largeSecond (20253728,2347585)=(20255528,8719640) by decide +kernel] at h
      exact h
  apply periodCert 410286423278424 20255528 203254 101627 2 20253728 2347585 7906953 15435719
    (by decide) (by decide +kernel) fl (by decide) (by decide)
  · change (surdCFStep 410286423278424)^[101627+101627] (20255528,8719640)=(20255528,8719640)
    rw [iterate_add_apply,a1,a2]
  · exact a1
  · exact stride_ok _ _ fl 2 (20255528,8719640) (7906953,15435719) (by decide +kernel)
  · intro e; norm_num at e; field_simp at e; linarith [bounds.1,bounds.2]
  · intro e; norm_num at e; field_simp at e; linarith [bounds.1,bounds.2]
  · intro k hk
    have dvd := Nat.dvd_of_mem_divisors hk
    rcases Nat.even_or_odd k with ev|od
    · obtain ⟨j,h⟩ := ev; have kj : k = 2*j := by omega
      have jd : j ∣ 101627 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
        (by simpa [kj] using dvd : (2*j) ∣ 2*101627)
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 101627)).mp jd with h|h
      · right; right; simp [kj,h]
      · left; omega
    · right; left
      have cp : k.Coprime 2 := Nat.coprime_two_right.mpr od
      exact cp.dvd_of_dvd_mul_left (show k ∣ 2*101627 from dvd)

private def smallFirst : List (ℕ × ℤ × ℤ) :=
  [(46,1827,2285)]
private lemma smallFirstChecked : verify 4729494 2174 smallFirst (2174,3218) = true := by
  decide +kernel

private def smallSecond : List (ℕ × ℤ × ℤ) :=
  [(46,2174,3218)]
private lemma smallSecondChecked : verify 4729494 2174 smallSecond (1827,2285) = true := by
  decide +kernel
private lemma smallPeriod : minimalPeriod frac (frac (Real.sqrt 4729494)) = 92 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤4729494)
  have bounds : 2174<Real.sqrt 4729494 ∧ Real.sqrt 4729494<2175 := by
    constructor <;> nlinarith [Real.sqrt_nonneg (4729494:ℝ)]
  have fl : ⌊Real.sqrt 4729494⌋=2174 :=
    Int.floor_eq_iff.mpr (by norm_num; exact ⟨bounds.1.le,bounds.2⟩)
  have a1 : (surdCFStep 4729494)^[46] (2174,3218)=(1827,2285) :=
    verify_ok _ _ fl _ _ smallFirstChecked
  have a2 : (surdCFStep 4729494)^[46] (1827,2285)=(2174,3218) :=
    verify_ok _ _ fl _ _ smallSecondChecked
  apply periodCert 4729494 2174 92 46 4 1827 2285 1833 1965
    (by decide) (by decide +kernel) fl (by decide) (by decide)
  · change (surdCFStep 4729494)^[46+46] (2174,3218)=(2174,3218)
    rw [iterate_add_apply,a1,a2]
  · exact a1
  · exact stride_ok _ _ fl 4 (2174,3218) (1833,1965) (by decide +kernel)
  · intro e; norm_num at e; field_simp at e; linarith [bounds.1,bounds.2]
  · intro e; norm_num at e; field_simp at e; linarith [bounds.1,bounds.2]
  · decide +kernel

private abbrev rad : ℤ := 4729494
private abbrev ux : ℕ := 109931986732829734979866232821433543901088049
private abbrev uy : ℕ := 50549485234315033074477819735540408986340
private def unit : Solution₁ rad := .mk ux uy (by decide +kernel)

private def bracket (i : Fin 12) : ℕ :=
  (#[7413905405817831682616, 301778314435018, 60884749345, 369318292, 12283694,
      1080347, 174477, 42254, 13588, 5371, 2478, 1287] : Array ℕ).getD i.val 0

private def cheb (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 =>
    let q := cheb a n
    (a * q.1 + (a * a - 1) * q.2, q.1 + a * q.2)

private lemma mono {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    (cheb a n).1 ≤ (cheb b n).1 ∧ (cheb a n).2 ≤ (cheb b n).2 := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    simp only [cheb]
    constructor <;> gcongr <;>
      first
      | exact ih.1
      | exact ih.2

private lemma growth (a n : ℕ) : a ^ n ≤ (cheb a n).1 := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    simp only [cheb, pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans (Nat.le_add_right ..)

open Pell Pell.Solution₁

private lemma coord (u : Solution₁ rad) (a : ℕ) (ha : u.x = a) (_hn : 0 < a) (n : ℕ) :
    (u ^ n).x = (cheb a n).1 ∧ (u ^ n).y = u.y * (cheb a n).2 := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    have h := u.prop_x
    rw [ha] at h
    simp only [pow_succ, x_mul, y_mul, cheb, ih.1, ih.2, ha, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by nlinarith : 1 ≤ a * a), Nat.cast_one]
    constructor
    · linear_combination -((cheb a n).2 : ℤ) * h
    · ring


private lemma least : IsFundamental unit := by
  obtain ⟨u, hu⟩ :=
    IsFundamental.exists_of_not_isSquare (d := rad) (by decide) (by decide +kernel)
  obtain ⟨n, h⟩ :=
    hu.eq_pow_of_nonneg (a := unit) (by decide +kernel) (by decide +kernel)
  let a := u.x.toNat
  have ac : u.x = (a : ℤ) := (Int.toNat_of_nonneg hu.x_pos.le).symm
  have lo : 2175 ≤ a := by
    have prop := u.prop; have hy := hu.2.1; have hx := hu.1; rw [ac] at prop hx
    by_contra! h; have h' : (a : ℤ) ≤ 2174 := by exact_mod_cast (by omega : a ≤ 2174)
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (a : ℤ)) h', sq_nonneg (u.y - 1)]
  have val : ux = (cheb a n).1 := by
    have e := congrArg Solution₁.x h; rw [(coord _ _ ac (by omega) n).1] at e
    change (ux : ℤ) = ↑(cheb a n).1 at e
    exact_mod_cast e
  have bound : n < 14 := by
    by_contra! no; have h1 := Nat.pow_le_pow_right (by decide : 0 < 2175) no
    have h2 := Nat.pow_le_pow_left lo n; have h3 := growth a n
    have big : ux < 2175 ^ 14 := by decide +kernel
    omega
  have ab :
    ∀ j : Fin 12,
      (cheb (bracket j) (j.val + 2)).1 < ux ∧
        ux < (cheb (bracket j + 1) (j.val + 2)).1 :=
    by decide +kernel
  have n1 : n = 1 := by
    rcases n with _ | n
    · simp only [cheb] at val; exact False.elim ((by decide +kernel : ux ≠ 1) val)
    rcases n with _ | n
    · rfl
    let j : Fin 12 := ⟨n, by omega⟩
    have lim := ab j
    change
      (cheb (bracket j) (n + 2)).1 < ux ∧ ux < (cheb (bracket j + 1) (n + 2)).1 at lim
    change ux = (cheb a (n + 2)).1 at val
    rcases le_or_gt a (bracket j) with le | lt
    · exact False.elim (by have := (mono le (n + 2)).1; omega)
    · exact
        False.elim (by have := (mono (show bracket j + 1 ≤ a by omega) (n + 2)).1; omega)
  rw [n1, pow_one] at h; rwa [h]



private def resPow : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => let q := resPow n
           ((q.1*(ux%9314)+q.2*(uy%9314)*7296)%9314,(q.1*(uy%9314)+q.2*(ux%9314))%9314)
private lemma residuePow (n : ℕ) : (((unit^n).x : ZMod 9314) = (resPow n).1) ∧
    (((unit^n).y : ZMod 9314) = (resPow n).2) := by
  induction n with
  | zero => simp [resPow]
  | succ n ih =>
    rw [pow_succ]; simp only [x_mul,y_mul,Int.cast_add,Int.cast_mul,ih.1,ih.2,resPow]
    simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul]
    rw [show (unit.x:ZMod 9314)=9063 by decide +kernel,
      show (unit.y:ZMod 9314)=7708 by decide +kernel,show (rad:ZMod 9314)=7296 by decide]
    change _ = _ * (9063:ZMod 9314) + _ * (7708:ZMod 9314) * 7296 ∧ _
    rw [show (ux:ZMod 9314) = 9063 by decide +kernel,
      show (uy:ZMod 9314) = 7708 by decide +kernel]; constructor <;> ring
private def checkResidues : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | n+1,x,y => y != 0 && checkResidues n ((x*9063+y*7708*7296)%9314) ((x*7708+y*9063)%9314)
private lemma checked {n k : ℕ} (hc : checkResidues n (resPow k).1 (resPow k).2 = true) :
    ∀ j < n, (resPow (k+j)).2 ≠ 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    simp only [checkResidues,Bool.and_eq_true,bne_iff_ne] at hc
    intro j hj; cases j with
    | zero => simpa using hc.1
    | succ j =>
      rw [show k+(j+1)=(k+1)+j by omega]; apply ih (k := k+1) _ j (by omega); exact hc.2
private lemma conductorNat (n : ℕ) : (9314:ℤ) ∣ (unit^n).y ↔ 2329 ∣ n := by
  have uxR := (residuePow 2329).1; have uyR := (residuePow 2329).2
  have e : resPow 2329=(9313,0) := by decide +kernel
  rw [e] at uxR uyR
  have step (j : ℕ) : (((unit^(j+2329)).y:ZMod 9314)= -((unit^j).y:ZMod 9314)) := by
    rw [pow_add,y_mul]; push_cast; rw [uyR,uxR]; change _ * 0 + _ * (9313:ZMod 9314) = _
    rw [show (9313:ZMod 9314)= -1 by decide]; ring
  have modY (k r : ℕ) : ((unit^(r+2329*k)).y:ZMod 9314)=0 ↔ ((unit^r).y:ZMod 9314)=0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,step,neg_eq_zero,ih]
  change ((9314:ℕ):ℤ) ∣ (unit^n).y ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; conv_lhs => rw [← Nat.mod_add_div n 2329,modY]
  have first : ∀ i : Fin 2329, (resPow i.val).2=0 ↔ i.val=0 := by
    intro i; by_cases h : i.val=0
    · simp [h,resPow]
    · have check : checkResidues 2328 (resPow 1).1 (resPow 1).2 = true := by decide +kernel
      have ne := checked check (i.val-1) (by omega)
      rw [show 1+(i.val-1)=i.val by omega] at ne; simp [h,ne]
  rw [(residuePow _).2,ZMod.natCast_eq_zero_iff]
  let i : Fin 2329 := ⟨n%2329,Nat.mod_lt _ (by decide)⟩
  have small (j : ℕ) : (resPow j).2<9314 := by
    cases j <;> first | decide | exact Nat.mod_lt _ (by decide)
  change 9314∣(resPow i.val).2 ↔ _
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (small _),first]; exact Nat.dvd_iff_mod_eq_zero.symm
private lemma conductorInt (z : ℤ) : (9314:ℤ) ∣ (unit^z).y ↔ (2329:ℤ) ∣ z := by
  cases z with
  | ofNat n =>
    change _ ∣ (unit ^ (n:ℤ)).y ↔ ((2329:ℕ):ℤ) ∣ (n:ℤ)
    rw [zpow_natCast,conductorNat,Int.natCast_dvd_natCast]
  | negSucc n =>
    rw [zpow_negSucc,y_inv,dvd_neg,conductorNat,Int.negSucc_eq,dvd_neg]
    exact_mod_cast (Iff.rfl : 2329 ∣ n+1 ↔ 2329 ∣ n+1)

private lemma transfer {d D : ℤ} (C m : ℕ) (hm : 0 < m) (hD : D = d * (C : ℤ) ^ 2)
    (u : Solution₁ d) (lf : IsFundamental u) (test : ∀ n : ℕ, (C:ℤ)∣(u^n).y ↔ m∣n) :
    ∃ b : Solution₁ D, IsFundamental b ∧ b.x=(u^m).x ∧ (C:ℤ)*b.y=(u^m).y := by
  let v := u^m
  obtain ⟨y,hy⟩ := (test m).mpr dvd_rfl
  have py : v.y=(C:ℤ)*y := hy
  let b : Solution₁ D := .mk v.x y (by
    have eq := v.prop; rw [py] at eq
    rw [hD]; linear_combination eq)
  have xgt : 1<v.x := by
    have yp := y_zpow_pos lf.x_pos lf.2.1 (by exact_mod_cast hm : (0:ℤ)<m)
    have xp := x_pow_pos lf.x_pos m; have eq := v.prop
    rw [zpow_natCast] at yp; change 0<v.y at yp
    have hd := lf.d_pos; nlinarith [mul_pos hd (sq_pos_of_ne_zero yp.ne')]
  have yp := y_zpow_pos lf.x_pos lf.2.1 (by exact_mod_cast hm : (0:ℤ)<m)
  have ly : 0 < y := by
    rw [zpow_natCast] at yp; change 0<v.y at yp; rw [py] at yp
    exact pos_of_mul_pos_right yp (by positivity)
  refine ⟨b,?_,rfl,hy.symm⟩
  refine ⟨show 1 < v.x from xgt,show 0 < y from ly,?_⟩
  intro c hc
  let a : Solution₁ d := .mk c.x (C * |c.y|) (by
    rw [mul_pow,sq_abs]; linear_combination c.prop + c.y^2*hD)
  obtain ⟨n,e⟩ := lf.eq_pow_of_nonneg (a := a) (by change 0<c.x; omega)
    (by change 0≤(C:ℤ)*|c.y|; positivity)
  have hn : m ∣ n := (test n).mp (by rw [← e]; exact dvd_mul_right _ _)
  have np : n≠0 := by
    rintro rfl; have eq := congrArg Solution₁.x e
    change c.x=(u^0).x at eq; simp at eq; omega
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero np) hn
  have h : (u^m).x ≤ (u^n).x := by
    have yy := lf.y_strictMono.monotone (show (m:ℤ) ≤ (n:ℤ) by exact_mod_cast hle)
    simp only [zpow_natCast] at yy
    have eq := (u^n).prop; have eq2 := (u^m).prop
    have hd := lf.d_pos
    have ylo : 0 ≤ (u^m).y := by
      simpa only [zpow_natCast] using
        (y_zpow_pos lf.x_pos lf.2.1 (by exact_mod_cast hm : (0:ℤ)<m)).le
    have sq := mul_self_le_mul_self ylo yy
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr sq), x_pow_pos lf.x_pos n,x_pow_pos lf.x_pos m]
  change (u^m).x ≤ a.x; simpa only [e] using h


/-- **The cattle-problem period is 203254 and its Pell units have index 2329.**
The radicand is 9314 squared times 4729494. The continued fractions of the two square roots
have least tail periods 203254 and 92. Let $\varepsilon>1$ be the fundamental unit of $\mathbb
Z[\sqrt{4729494}]$. Exactly its powers $\varepsilon^n$ with $2329\mid n$ have second coefficient
divisible by $9314$. Hence $\varepsilon^{2329}$, with its second coefficient divided by $9314$, is
the least positive solution of $x^2-9314^2\cdot4729494\,y^2=1$.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 7, §6, pp. 95–96,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=96>.
Clark reports the larger period. The squarefree computation and conductor index are derived. -/
public theorem archimedes_cattle_period_and_unit_index :
    let T := fun x : ℝ ↦ (Int.fract x)⁻¹
    minimalPeriod T (T (Real.sqrt 410286423278424))=203254 ∧
      minimalPeriod T (T (Real.sqrt 4729494))=92 ∧
      ∃ u : Solution₁ 4729494, u.x=109931986732829734979866232821433543901088049 ∧
        u.y=50549485234315033074477819735540408986340 ∧ IsFundamental u ∧
        (∀ z : ℤ, (9314:ℤ)∣(u^z).y ↔ (2329:ℤ)∣z) ∧
        ∃ b : Solution₁ 410286423278424, IsFundamental b ∧ b.x=(u^2329).x ∧
          9314*b.y=(u^2329).y := by
  intro T
  refine ⟨largePeriod,smallPeriod,unit,rfl,rfl,least,conductorInt,?_⟩
  exact transfer 9314 2329 (by decide) (by decide) unit least conductorNat

end
end MetaMathlibExt
