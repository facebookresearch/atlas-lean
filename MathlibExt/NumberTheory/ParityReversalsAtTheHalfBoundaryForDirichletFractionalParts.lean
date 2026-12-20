/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Denominator-parity reversals at the half boundary for Dirichlet fractional parts -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def eligible (weak : Bool) (n k : ℕ) : Bool :=
  if weak then decide (2 * (n % k) ≤ k) else decide (2 * (n % k) < k)

private def bias (weak : Bool) (n : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 n, if eligible weak n k then (if k % 2 = 0 then (1 : ℤ) else -1) else 0

private def cross (n : ℕ) : Bool :=
  decide (bias false n < 0 ∧ 0 < bias true n)

private def lo : Fin 5 → ℕ :=
  ![2, 130, 258, 514, 1026]

private def hi : Fin 5 → ℕ :=
  ![128, 256, 512, 1024, 2048]

private def tied (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun k ↦ 2 * (n % k) = k)

private theorem gap (n : ℕ) : bias true n - bias false n = ((tied n).card : ℤ) := by
  unfold bias tied; rw [← Finset.sum_sub_distrib, ← Finset.sum_boole];
  apply Finset.sum_congr rfl; intro k hk
  by_cases h : 2 * (n % k) = k
  · have he : k % 2 = 0 := by omega
    simp [eligible, h, he]
  · by_cases le : 2 * (n % k) < k
    · simp [eligible, le, le.le, h]
    · simp [eligible, le, show ¬2 * (n % k) ≤ k by omega, h]

private def oddD (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d ↦ 1 < d ∧ Odd d)

private theorem dFrom {n k : ℕ} (h : k ∈ tied n) :
    2 * (n / k) + 1 ∈ oddD n ∧ 2 * (n / (2 * (n / k) + 1)) = k := by
  obtain ⟨rk, he⟩ := mem_filter.mp h; obtain ⟨kp, kn⟩ := mem_Icc.mp rk
  let b := n % k; let d := 2 * (n / k) + 1; have hb : 0 < b := by dsimp [b]; omega
  have e : 2 * b = k := he; have q : 0 < n / k := Nat.div_pos kn kp
  have de : n = d * b := by
    have z := Nat.div_add_mod n k; dsimp [d, b]
    nlinarith only [z, congrArg (fun a : ℕ ↦ a * (n / k)) he]
  change d ∈ oddD n ∧ 2 * (n / d) = k; have od : Odd d := ⟨n / k, rfl⟩
  have dp : 1 < d := by dsimp [d]; omega
  refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b, de⟩, by omega⟩, dp, od⟩, ?_⟩
  rw [Nat.div_eq_of_eq_mul_right (by omega) de, e]

private theorem kFrom {n d : ℕ} (h : d ∈ oddD n) :
    2 * (n / d) ∈ tied n ∧ 2 * (n / (2 * (n / d))) + 1 = d := by
  obtain ⟨md, hd, ⟨a, ha⟩⟩ := mem_filter.mp h; obtain ⟨dv, hn⟩ := Nat.mem_divisors.mp md
  let b := n / d; have e : b * d = n := Nat.div_mul_cancel dv
  have bp : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) dv) (by omega)
  have de : n = b + a * (2 * b) := by rw [← e, ha]; ring
  have sm : b < 2 * b := by omega
  have r : n % (2 * b) = b := by
    conv_lhs => rw [de, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt sm]
  have q : n / (2 * b) = a := by
    conv_lhs =>
      rw [de, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt sm, Nat.zero_add]
  change 2 * b ∈ tied n ∧ 2 * (n / (2 * b)) + 1 = d;
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, by rw [r]⟩, by rw [q, ha]⟩; nlinarith

private theorem ties (n : ℕ) : (tied n).card = (oddD n).card :=
  Finset.card_bij' (fun k _ ↦ 2 * (n / k) + 1) (fun d _ ↦ 2 * (n / d)) (fun _ h ↦ (dFrom h).1)
    (fun _ h ↦ (kFrom h).1) (fun _ h ↦ (dFrom h).2) (fun _ h ↦ (kFrom h).2)

private def aaG0 : Array ℕ :=
  #[138642056673312, 160356387899552, 155825163339680, 147577702057890, 151490585540827,
    155818721679516, 142831731206054, 168879716161891, 169086929742112, 165022770001763,
    142829683845536, 137820694788252, 151911392196455, 182485149927192, 164475159075035,
    125379198167338]

private def aaG1 : Array ℕ :=
  #[173829734885408, 160092212557403, 133758679926816, 173408995879068, 155818586404959,
    125381210933802, 191141656504352, 199521992071393, 152179827660641, 142692241721892,
    155414995818782, 164747757877093, 160009652685348, 186262572091546, 103737983350761,
    169154663790163]

private def aaG2 : Array ℕ :=
  #[150953648072734, 178151493830176, 155954112748131, 138088960383319, 151629905693354,
    186537452054048, 191290922129308, 138363870713831, 177870209669985, 159869798885536,
    182768483018150, 173413086624359, 164333459740507, 125933284632998, 142284255987736,
    155279803697056]

private def aaG3 : Array ℕ :=
  #[94108599621861, 195813558311119, 178018315774372, 151485956064810, 165181986006944,
    172586136664283, 164878820432105, 186945577298464, 142286165485600, 164899372771240,
    227014313113827, 172863161980501, 99407566600805, 124417294321826, 159457515054998,
    183179844434210]

private def aaG4 : Array ℕ :=
  #[181509167601629, 137541421226339, 117278926588066, 168393328134178, 221723936573078,
    191550634964969, 93694165621605, 248461097031769, 169634372372410, 151348750428316,
    133080206133398, 156649869171301, 173402148378591, 146474953250531, 196029330352296,
    141987870255648]

private def aaG5 : Array ℕ :=
  #[151904745834902, 103050723621284, 164207097927517, 155129274545625, 178297491831655,
    169769863547816, 177743337735704, 165176331043876, 182357661186401, 208309457876823,
    147563595307245, 177608283261214, 132672084658472, 169630075299360, 156242046740764,
    172725827402069]

private def aaG6 : Array ℕ :=
  #[76235127248877, 230587625731801, 177472685681966, 133747907365158, 152177747765150,
    191292971279888, 147724922911087, 199517896226263, 182071777982419, 134456611538858,
    133481620434090, 159743161771678, 201048000177302, 163775282264933, 119803308055139,
    129286193125607]

private def aaG7 : Array ℕ :=
  #[187241996613977, 203710742579616, 160413111633574, 152040206584226, 181805385136288,
    129301665978735, 173266989552847, 190732541270621, 152463192189872, 178022782707614,
    159740914148248, 169082568148644, 182061242416879, 155404088506325, 129286294895209,
    230450219251293]

private def aa (n : ℕ) : ℕ :=
  let bank : Fin 8 → Array ℕ := ![aaG0, aaG1, aaG2, aaG3, aaG4, aaG5, aaG6, aaG7];
  (bank (Fin.ofNat 8 (n / 16)))[n % 16]!

private def bbG0 : Array ℕ :=
  #[138711866673184, 160563637115106, 160293053667361, 147649659811812, 156095881537822,
    160286645561693, 147439174424616, 169224404855206, 177955014064611, 169492807829412,
    147435013650916, 142426024077789, 156381396731880, 187092593661791, 177876614941084,
    125453336959340]

private def bbG1 : Array ℕ :=
  #[178709942597859, 169095588874012, 138230831683683, 178014292138337, 169082636863842,
    130126093114092, 195749100763235, 203992096999844, 161050026198946, 147435010488935,
    168816418122465, 169217796220840, 164891974326892, 199528702933467, 108345493686378,
    169636825515798]

private def bbG2 : Array ℕ :=
  #[164217665509599, 182625793062627, 169492940991146, 147094550768152, 156239496395628,
    191142782391911, 204557053487327, 142971313965096, 182475573300260, 173271254743651,
    187378107799079, 178297555749550, 186393603229724, 130403322984936, 147166577637597,
    159747694549347]

private def bbG3 : Array ℕ :=
  #[103118384326956, 205091779512594, 191421986232933, 156095580321515, 169924722260067,
    185852334614944, 178144951290282, 191550907103976, 155962465704481, 169373672544233,
    231621790927146, 186127179425560, 103879752182440, 129574527424997, 181517591951449,
    183393536117221]

private def bbG4 : Array ℕ :=
  #[194912737921060, 150942977747620, 121886403893604, 172998625450085, 235129687398489,
    204956318705708, 98711812287404, 257604059785754, 174241849669691, 155956228241639,
    155142430014039, 161119940553510, 187078416091302, 159876443187108, 200507958122732,
    146732820060771]

private def bbG5 : Array ℕ :=
  #[169568990812759, 107658166856423, 169087273134114, 168532844341024, 191701028367272,
    174377341361259, 191144894257115, 169788070278247, 187102543882664, 230369534273818,
    160831907187056, 182763335334372, 145938283125355, 174104408618595, 169918314977759,
    177331290909206]

private def bbG6 : Array ℕ :=
  #[80982156904878, 239868028495648, 199672348491249, 142757692078441, 156785292171235,
    204696541591633, 152194927733170, 204125340485282, 212928015018136, 139203708303340,
    138638819991021, 173007212755039, 205659772450009, 177176671562794, 133067359038564,
    133893669923242]

private def bbG7 : Array ℕ :=
  #[192124353128864, 216981201934947, 173683537458921, 156783009954277, 204277778385505,
    133909109721648, 186672707347870, 204134030691230, 161335571496050, 183177868851301,
    173004932109401, 173561196443495, 195737509605298, 177601670949020, 134170764028714,
    230934495430306]

private def bb (n : ℕ) : ℕ :=
  let bank : Fin 8 → Array ℕ := ![bbG0, bbG1, bbG2, bbG3, bbG4, bbG5, bbG6, bbG7];
  (bank (Fin.ofNat 8 (n / 16)))[n % 16]!

private def cached (b : Bool) (n : ℕ) : ℤ :=
  let i := n / 2 - 1;
  let a := if b then bb (i / 8) else aa (i / 8);
  (((a >>> (6 * (i % 8))) % 64 : ℕ) : ℤ) - 32

private def sg (k : ℕ) : ℤ :=
  if k % 2 = 0 then 1 else -1

private def pref (k : ℕ) : ℤ :=
  if k % 2 = 0 then 0 else -1

private theorem prefStep (k : ℕ) : pref (k + 1) = pref k + sg (k + 1) := by
  unfold pref sg
  split_ifs <;> omega

private def partialB (b : Bool) (n t : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 t, if eligible b n k then sg k else 0

private theorem incB (b : Bool) (n t : ℕ) :
    partialB b n (t + 1) =
      partialB b n t + (if eligible b n (t + 1) then sg (t + 1) else 0) :=
  Finset.sum_Icc_succ_top (by omega) _

private def cut (b : Bool) (n q : ℕ) :=
  (if b then 2 * n - 1 else 2 * n) / (2 * q + 1)

private theorem testB (b : Bool) (n k q : ℕ) (hn : 0 < n) (_hk : 0 < k) (h : n / k = q) :
    eligible b n k = true ↔ cut b n q < k := by
  have a := Nat.div_add_mod n k; rw [h] at a
  cases b <;>
    simp only [eligible, cut, ite_false, ite_true, decide_eq_true_eq, Bool.false_eq_true,
      Nat.div_lt_iff_lt_mul (show 0 < 2 * q + 1 by omega)]
  · constructor <;> intro hh <;> nlinarith only [hh, a]
  · have t : 2 * n - 1 + 1 = 2 * n := by omega
    constructor <;> intro hh <;> nlinarith only [hh, a, t]

private theorem block (b : Bool) (n u : ℕ) (hn : 0 < n) (hu : 0 < u) :
    let q := n / u;
    let m := n / (q + 1);
    let stop := max m (cut b n q);
    partialB b n u = partialB b n m + pref u - pref (min u stop) := by
  intro q m stop
  have less : m < u := (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mpr (Nat.lt_mul_div_succ n hu)
  have inside (k : ℕ) (lo : m < k) (hi : k ≤ u) : n / k = q := by
    have h1 : q * u ≤ n := Nat.div_mul_le_self n u
    have h2 : n < k * (q + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mp lo
    apply Nat.div_eq_of_lt_le (le_trans (Nat.mul_le_mul_left q hi) h1);
    simpa only [Nat.mul_comm] using h2
  have mstop : m ≤ stop := le_max_left ..
  have h (y : ℕ) (low : m ≤ y) (high : y ≤ u) :
    partialB b n y = partialB b n m + pref y - pref (min y stop) := by
    induction y with
    | zero =>
      have em : m = 0 := Nat.eq_zero_of_le_zero low
      rw [em, Nat.zero_min]; ring
    | succ y ih =>
      by_cases ey : y + 1 = m
      · rw [ey, min_eq_left mstop]; ring
      have my : m < y + 1 := by omega
      have old := ih (by omega) (by omega)
      have eb := testB b n (y + 1) q hn (by omega) (inside (y + 1) my high)
      by_cases st : stop < y + 1
      · have yes : eligible b n (y + 1) = true := eb.mpr (lt_of_le_of_lt (le_max_right ..) st)
        rw [incB]; simp only [yes, ite_true];
        rw [old, min_eq_right (by omega : stop ≤ y), min_eq_right (by omega : stop ≤ y + 1),
          prefStep];
        ring
      · have no : eligible b n (y + 1) ≠ true := by
          intro hh; have t := eb.mp hh
          have z : stop < y + 1 := max_lt my t; exact st z
        rw [incB]; simp only [Bool.eq_false_iff.mpr no, Bool.false_eq_true, ite_false];
        rw [old, min_eq_left (by omega : y ≤ stop), min_eq_left (by omega : y + 1 ≤ stop)];
        ring
  exact h u less.le le_rfl

private def fast (b : Bool) (n : ℕ) : ℕ → ℕ → ℕ × ℤ
  | 0, u => (u, 0)
  | t + 1, u =>
    if u = 0 then (0, 0)
    else
      let q := n / u;
      let m := n / (q + 1);
      let a := fast b n t m;
      (a.1, a.2 + pref u - pref (min u (max m (cut b n q))))

private theorem fastOK (b : Bool) (n fuel u : ℕ) (hn : 0 < n) :
    partialB b n u = partialB b n (fast b n fuel u).1 + (fast b n fuel u).2 := by
  induction fuel generalizing u with
  | zero => simp [fast]
  | succ t ih =>
    by_cases h : u = 0
    · subst u; simp [fast]
    · have calcB := block b n u hn (by omega); dsimp only at calcB
      have prev := ih (n / (n / u + 1)); simp only [fast, h, ite_false]; rw [calcB, prev];
      ring

private def ok (i : ℕ) : Prop :=
  let n := 2 * (i + 1);
  ∀ b : Bool, fast b n 96 n = (0, cached b n)

private theorem allCC0 : ∀ t : Fin 16, ok (0 + t.val) := by unfold ok; decide +kernel

private theorem allCC1 : ∀ t : Fin 16, ok (16 + t.val) := by unfold ok; decide +kernel

private theorem allCC2 : ∀ t : Fin 16, ok (32 + t.val) := by unfold ok; decide +kernel

private theorem allCC3 : ∀ t : Fin 16, ok (48 + t.val) := by unfold ok; decide +kernel

private theorem allCC4 : ∀ t : Fin 16, ok (64 + t.val) := by unfold ok; decide +kernel

private theorem allCC5 : ∀ t : Fin 16, ok (80 + t.val) := by unfold ok; decide +kernel

private theorem allCC6 : ∀ t : Fin 16, ok (96 + t.val) := by unfold ok; decide +kernel

private theorem allCC7 : ∀ t : Fin 16, ok (112 + t.val) := by unfold ok; decide +kernel

private theorem allCC8 : ∀ t : Fin 16, ok (128 + t.val) := by unfold ok; decide +kernel

private theorem allCC9 : ∀ t : Fin 16, ok (144 + t.val) := by unfold ok; decide +kernel

private theorem allCC10 : ∀ t : Fin 16, ok (160 + t.val) := by unfold ok; decide +kernel

private theorem allCC11 : ∀ t : Fin 16, ok (176 + t.val) := by unfold ok; decide +kernel

private theorem allCC12 : ∀ t : Fin 16, ok (192 + t.val) := by unfold ok; decide +kernel

private theorem allCC13 : ∀ t : Fin 16, ok (208 + t.val) := by unfold ok; decide +kernel

private theorem allCC14 : ∀ t : Fin 16, ok (224 + t.val) := by unfold ok; decide +kernel

private theorem allCC15 : ∀ t : Fin 16, ok (240 + t.val) := by unfold ok; decide +kernel

private theorem allCC16 : ∀ t : Fin 16, ok (256 + t.val) := by unfold ok; decide +kernel

private theorem allCC17 : ∀ t : Fin 16, ok (272 + t.val) := by unfold ok; decide +kernel

private theorem allCC18 : ∀ t : Fin 16, ok (288 + t.val) := by unfold ok; decide +kernel

private theorem allCC19 : ∀ t : Fin 16, ok (304 + t.val) := by unfold ok; decide +kernel

private theorem allCC20 : ∀ t : Fin 16, ok (320 + t.val) := by unfold ok; decide +kernel

private theorem allCC21 : ∀ t : Fin 16, ok (336 + t.val) := by unfold ok; decide +kernel

private theorem allCC22 : ∀ t : Fin 16, ok (352 + t.val) := by unfold ok; decide +kernel

private theorem allCC23 : ∀ t : Fin 16, ok (368 + t.val) := by unfold ok; decide +kernel

private theorem allCC24 : ∀ t : Fin 16, ok (384 + t.val) := by unfold ok; decide +kernel

private theorem allCC25 : ∀ t : Fin 16, ok (400 + t.val) := by unfold ok; decide +kernel

private theorem allCC26 : ∀ t : Fin 16, ok (416 + t.val) := by unfold ok; decide +kernel

private theorem allCC27 : ∀ t : Fin 16, ok (432 + t.val) := by unfold ok; decide +kernel

private theorem allCC28 : ∀ t : Fin 16, ok (448 + t.val) := by unfold ok; decide +kernel

private theorem allCC29 : ∀ t : Fin 16, ok (464 + t.val) := by unfold ok; decide +kernel

private theorem allCC30 : ∀ t : Fin 16, ok (480 + t.val) := by unfold ok; decide +kernel

private theorem allCC31 : ∀ t : Fin 16, ok (496 + t.val) := by unfold ok; decide +kernel

private theorem allCC32 : ∀ t : Fin 16, ok (512 + t.val) := by unfold ok; decide +kernel

private theorem allCC33 : ∀ t : Fin 16, ok (528 + t.val) := by unfold ok; decide +kernel

private theorem allCC34 : ∀ t : Fin 16, ok (544 + t.val) := by unfold ok; decide +kernel

private theorem allCC35 : ∀ t : Fin 16, ok (560 + t.val) := by unfold ok; decide +kernel

private theorem allCC36 : ∀ t : Fin 16, ok (576 + t.val) := by unfold ok; decide +kernel

private theorem allCC37 : ∀ t : Fin 16, ok (592 + t.val) := by unfold ok; decide +kernel

private theorem allCC38 : ∀ t : Fin 16, ok (608 + t.val) := by unfold ok; decide +kernel

private theorem allCC39 : ∀ t : Fin 16, ok (624 + t.val) := by unfold ok; decide +kernel

private theorem allCC40 : ∀ t : Fin 16, ok (640 + t.val) := by unfold ok; decide +kernel

private theorem allCC41 : ∀ t : Fin 16, ok (656 + t.val) := by unfold ok; decide +kernel

private theorem allCC42 : ∀ t : Fin 16, ok (672 + t.val) := by unfold ok; decide +kernel

private theorem allCC43 : ∀ t : Fin 16, ok (688 + t.val) := by unfold ok; decide +kernel

private theorem allCC44 : ∀ t : Fin 16, ok (704 + t.val) := by unfold ok; decide +kernel

private theorem allCC45 : ∀ t : Fin 16, ok (720 + t.val) := by unfold ok; decide +kernel

private theorem allCC46 : ∀ t : Fin 16, ok (736 + t.val) := by unfold ok; decide +kernel

private theorem allCC47 : ∀ t : Fin 16, ok (752 + t.val) := by unfold ok; decide +kernel

private theorem allCC48 : ∀ t : Fin 16, ok (768 + t.val) := by unfold ok; decide +kernel

private theorem allCC49 : ∀ t : Fin 16, ok (784 + t.val) := by unfold ok; decide +kernel

private theorem allCC50 : ∀ t : Fin 16, ok (800 + t.val) := by unfold ok; decide +kernel

private theorem allCC51 : ∀ t : Fin 16, ok (816 + t.val) := by unfold ok; decide +kernel

private theorem allCC52 : ∀ t : Fin 16, ok (832 + t.val) := by unfold ok; decide +kernel

private theorem allCC53 : ∀ t : Fin 16, ok (848 + t.val) := by unfold ok; decide +kernel

private theorem allCC54 : ∀ t : Fin 16, ok (864 + t.val) := by unfold ok; decide +kernel

private theorem allCC55 : ∀ t : Fin 16, ok (880 + t.val) := by unfold ok; decide +kernel

private theorem allCC56 : ∀ t : Fin 16, ok (896 + t.val) := by unfold ok; decide +kernel

private theorem allCC57 : ∀ t : Fin 16, ok (912 + t.val) := by unfold ok; decide +kernel

private theorem allCC58 : ∀ t : Fin 16, ok (928 + t.val) := by unfold ok; decide +kernel

private theorem allCC59 : ∀ t : Fin 16, ok (944 + t.val) := by unfold ok; decide +kernel

private theorem allCC60 : ∀ t : Fin 16, ok (960 + t.val) := by unfold ok; decide +kernel

private theorem allCC61 : ∀ t : Fin 16, ok (976 + t.val) := by unfold ok; decide +kernel

private theorem allCC62 : ∀ t : Fin 16, ok (992 + t.val) := by unfold ok; decide +kernel

private theorem allCC63 : ∀ t : Fin 16, ok (1008 + t.val) := by unfold ok; decide +kernel

private theorem allC (n : ℕ) (hn : n ≤ 1023) : ok n := by
  let b : Fin 64 := ⟨n / 16, by omega⟩; let t : Fin 16 := Fin.ofNat 16 n;
  have h : ∀ b : Fin 64, ok (16 * b.val + t.val) := by
    intro b; fin_cases b
    · exact allCC0 t
    · exact allCC1 t
    · exact allCC2 t
    · exact allCC3 t
    · exact allCC4 t
    · exact allCC5 t
    · exact allCC6 t
    · exact allCC7 t
    · exact allCC8 t
    · exact allCC9 t
    · exact allCC10 t
    · exact allCC11 t
    · exact allCC12 t
    · exact allCC13 t
    · exact allCC14 t
    · exact allCC15 t
    · exact allCC16 t
    · exact allCC17 t
    · exact allCC18 t
    · exact allCC19 t
    · exact allCC20 t
    · exact allCC21 t
    · exact allCC22 t
    · exact allCC23 t
    · exact allCC24 t
    · exact allCC25 t
    · exact allCC26 t
    · exact allCC27 t
    · exact allCC28 t
    · exact allCC29 t
    · exact allCC30 t
    · exact allCC31 t
    · exact allCC32 t
    · exact allCC33 t
    · exact allCC34 t
    · exact allCC35 t
    · exact allCC36 t
    · exact allCC37 t
    · exact allCC38 t
    · exact allCC39 t
    · exact allCC40 t
    · exact allCC41 t
    · exact allCC42 t
    · exact allCC43 t
    · exact allCC44 t
    · exact allCC45 t
    · exact allCC46 t
    · exact allCC47 t
    · exact allCC48 t
    · exact allCC49 t
    · exact allCC50 t
    · exact allCC51 t
    · exact allCC52 t
    · exact allCC53 t
    · exact allCC54 t
    · exact allCC55 t
    · exact allCC56 t
    · exact allCC57 t
    · exact allCC58 t
    · exact allCC59 t
    · exact allCC60 t
    · exact allCC61 t
    · exact allCC62 t
    · exact allCC63 t
  have e : 16 * b.val + t.val = n := by change 16 * (n / 16) + n % 16 = n; omega
  exact e ▸ h b

private theorem dataB (b : Bool) (n : ℕ) (hn : 2 ≤ n) (nm : n ≤ 2048) (ev : n % 2 = 0) :
    bias b n = cached b n := by
  have h := allC (n / 2 - 1) (by omega)
  have e : 2 * (n / 2 - 1 + 1) = n := by omega
  unfold ok at h; dsimp only at h; rw [e] at h; have f := fastOK b n 96 n (by omega)
  rw [h b] at f; change partialB b n n = cached b n; simpa [partialB] using f

private def tag (n : ℕ) : Prop :=
  cached false n < 0 ∧ 0 < cached true n

private instance decTag (n : ℕ) : Decidable (tag n) := by unfold tag; infer_instance

private theorem transfer (a b : ℕ) (ha : 2 ≤ a) (hb : b ≤ 2048) :
    ((Icc a b).filter (fun n ↦ n % 2 = 0 ∧ cross n)) =
      ((Icc a b).filter (fun n ↦ n % 2 = 0 ∧ tag n)) := by
  ext n; simp only [mem_filter, mem_Icc]; apply and_congr_right; intro ⟨an, nb⟩
  apply and_congr_right; intro ev; unfold cross tag; simp only [decide_eq_true_eq];
  rw [dataB _ _ (by omega) (by omega) ev, dataB _ _ (by omega) (by omega) ev]

private def limits (n : ℕ) : Prop :=
  -23 ≤ cached false n ∧
    cached false n ≤ 27 ∧
      -21 ≤ cached true n ∧
        cached true n ≤ 30 ∧
          (cached false n = -23 ↔ n = 1786) ∧
            (cached false n = 27 ↔ n = 1988) ∧
              (cached true n = -21 ↔ n = 1486) ∧ (cached true n = 30 ↔ n = 1988)

/-- **Denominator-parity reversals at the half boundary for Dirichlet fractional parts**

For an even numerator $n$, count the even denominators $1\le k\le n$ for which the
fractional part of $n/k$ is less than one half, minus the count for odd denominators.
Also form the bias when equality at one half is included. Their difference, weak minus
strict, equals the number of odd divisors greater than one of $n$: a boundary denominator
has the form $2n/d$ for exactly one such divisor $d$.

At the even numerators from 2 to 2048 the strict bias is negative and the weak bias positive
in 104 cases. The counts in the intervals ending at 128, 256, 512, 1024, and 2048 are
6, 5, 13, 21, and 59. The strict extrema are $-23$ at 1786 and 27 at 1988. The weak extrema
are $-21$ at 1486 and 30 at 1988. Each is attained only once.

Source: Jeffrey C. Lagarias,
[Euler’s constant: Euler’s work and modern developments](https://arxiv.org/pdf/1303.1856v6#page=37),
arXiv:1303.1856v6 (25 Oct 2013), §3.4, Theorem 3.4.1 and the half-interval discussion on
pp. 37–38. The parity biases, strict-to-weak reversals, and finite extrema are derived here. -/
public theorem parity_reversals_at_the_half_boundary_for_dirichlet_fractional_parts :
    let eligible (weak : Bool) (n k : ℕ) : Bool :=
      if weak then decide (2 * (n % k) ≤ k) else decide (2 * (n % k) < k)
    let bias (weak : Bool) (n : ℕ) : ℤ :=
      ∑ k ∈ Icc 1 n, if eligible weak n k then (if k % 2 = 0 then (1 : ℤ) else -1) else 0
    let cross (n : ℕ) : Bool := decide (bias false n < 0 ∧ 0 < bias true n)
    let lo : Fin 5 → ℕ := ![2, 130, 258, 514, 1026]
    let hi : Fin 5 → ℕ := ![128, 256, 512, 1024, 2048]
    (∀ n : ℕ,
        0 < n →
          bias true n - bias false n =
            ((n.divisors.filter (fun d ↦ 1 < d ∧ Odd d)).card : ℤ)) ∧
      (∀ i : Fin 5,
          ((Icc (lo i) (hi i)).filter (fun n ↦ n % 2 = 0 ∧ cross n)).card =
            (![6, 5, 13, 21, 59] : Fin 5 → ℕ) i) ∧
        ((Icc 2 2048).filter (fun n ↦ n % 2 = 0 ∧ cross n)).card = 104 ∧
          ∀ n : ℕ,
            2 ≤ n →
              n ≤ 2048 →
                n % 2 = 0 →
                  -23 ≤ bias false n ∧
                    bias false n ≤ 27 ∧
                      -21 ≤ bias true n ∧
                        bias true n ≤ 30 ∧
                          (bias false n = -23 ↔ n = 1786) ∧
                            (bias false n = 27 ↔ n = 1988) ∧
                              (bias true n = -21 ↔ n = 1486) ∧
                                (bias true n = 30 ↔ n = 1988) := by
  intro eligible bias cross lo hi
  refine ⟨fun n _ ↦ (gap n).trans (congrArg (fun t : ℕ ↦ (t : ℤ)) (ties n)), ?_, ?_, ?_⟩
  · intro i;
    have e :=
      transfer (lo i) (hi i) ((by decide +kernel : ∀ i : Fin 5, 2 ≤ MetaMathlibExt.lo i) i)
        ((by decide +kernel : ∀ i : Fin 5, MetaMathlibExt.hi i ≤ 2048) i)
    exact
      (congrArg Finset.card e).trans
        ((by decide +kernel :
            ∀ i : Fin 5,
              ((Icc (MetaMathlibExt.lo i) (MetaMathlibExt.hi i)).filter
                    (fun n ↦ n % 2 = 0 ∧ tag n)).card =
                (![6, 5, 13, 21, 59] : Fin 5 → ℕ) i)
          i)
  · exact
      (congrArg Finset.card (transfer 2 2048 (by decide) (by decide))).trans
        (by decide +kernel)
  · intro n hn h ev; have e : bias = MetaMathlibExt.bias := rfl;
    rw [e, dataB false n hn h ev, dataB true n hn h ev];
    exact
      (by unfold limits; decide +kernel : ∀ t : Fin 1024, limits (2 * (t.val + 1)))
          ⟨n / 2 - 1, by omega⟩ |>
        fun x ↦
        (show 2 * ((⟨n / 2 - 1, by omega⟩ : Fin 1024).val + 1) = n by dsimp; omega) ▸ x

end MetaMathlibExt
