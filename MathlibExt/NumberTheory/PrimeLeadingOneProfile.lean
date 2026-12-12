/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeNumberTheorem
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.PSeries
import MathlibExt.Analysis.Series.StolzCesaro
import Mathlib.Tactic

namespace MetaMathlibExt
open Filter Topology Asymptotics Finset MeasureTheory
private noncomputable def piR (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
private noncomputable def H (k : ℕ) : ℝ := 10 ^ (k + 1 : ℕ)
private def N (k : ℕ) := 10 ^ (k + 1 : ℕ)
private noncomputable def scale (k : ℕ) : ℝ := H k / Real.log (H k)
private lemma Hcast (k : ℕ) : (N k : ℝ) = H k := by simp [H, N]
private lemma Hpos (k : ℕ) : 1 < H k := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
private lemma Htop : Tendsto H atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by
    norm_num : (1 : ℝ) < 10)).comp (tendsto_add_atTop_nat 1)
private lemma asymPi : (fun x : ℝ => piR x) ~[atTop] (fun x => x / Real.log x) := by
  have p := MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem.comp_tendsto
    (tendsto_nat_floor_atTop (α := ℝ))
  have f := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  exact p.trans (f.div (f.log tendsto_id))
private lemma scaledPi (a : ℝ) (ha : 0 < a) : Tendsto (fun k => piR (a * H k) / scale k)
    atTop (𝓝 a) := by
  have top := Htop.const_mul_atTop ha
  have nz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have hp := (isEquivalent_iff_tendsto_one nz).mp asymPi
  have hl : Tendsto (fun k => Real.log (a * H k) / Real.log (H k)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := Real.log a)).div_atTop (Real.tendsto_log_atTop.comp Htop)
    convert h.add_const 1 using 1
    · funext k
      rw [Real.log_mul ha.ne' (lt_trans zero_lt_one (Hpos k)).ne']
      simp only [Function.comp_apply]
      field_simp [(Real.log_pos (Hpos k)).ne']
    · ring
  have hs := ((hp.comp top).mul_const a).div hl (by norm_num : (1 : ℝ) ≠ 0)
  convert hs.congr' _ using 1
  · norm_num
  filter_upwards [top.eventually (eventually_gt_atTop (1 : ℝ))] with k hk
  dsimp [Pi.div_def, Function.comp_def, scale]
  field_simp [(Real.log_pos hk).ne', (Real.log_pos (Hpos k)).ne', ha.ne', (lt_trans
      zero_lt_one (Hpos k)).ne']
private def good (p : ℕ) := ∃ j, 10 ^ j ≤ p ∧ p < 2 * 10 ^ j
private noncomputable def A (n : ℕ) : ℝ := by classical exact ((n.primesLE.filter good).card : ℝ)
private lemma markBlock {p k : ℕ} (prime : p.Prime) (left : N k < p) (right : p ≤ N (k + 1)) :
    good p ↔ p ≤ 2 * N k := by
  have h10 (j : ℕ) : ¬(N j).Prime := by
    intro h; have d : 10 ∣ N j := by simp [N, pow_succ]
    rcases (Nat.dvd_prime h).mp d with z|z; · omega
    · exact (by decide : ¬ Nat.Prime 10) (z.symm ▸ h)
  have h20 : ¬ (2 * N k).Prime := by
    intro h; have z := (Nat.dvd_prime h).mp (dvd_mul_right 2 (N k)); have b : 1 < N k :=
        one_lt_pow₀ (by decide) (Nat.succ_ne_zero _); omega
  have inc (a b : ℕ) (hab : a ≤ b) : (10 : ℕ) ^ a ≤ 10 ^ b := Nat.pow_le_pow_right (by decide) hab
  constructor
  · rintro ⟨j, hj, h⟩; have e : j ≤ k + 1 := by
      by_contra! c; have l := inc (k + 2) j c; change p ≤ 10 ^ (k + 2) at right
      have ep : p = N (k + 1) := by change p = 10 ^ (k + 2); omega
      exact h10 _ (ep ▸ prime)
    have z := inc j (k + 1) e; dsimp [N]; omega
  · intro h; exact ⟨k + 1, left.le, lt_of_le_of_ne h (fun z => h20 (z ▸ prime))⟩
private lemma diffCount (a b : ℕ) (hab : a ≤ b) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ioc a b).filter (fun p => p.Prime ∧ P p)).card = (b.primesLE.filter P).card -
        (a.primesLE.filter P).card := by
  let U (i : ℕ) := i.primesLE.filter P
  have sub : U a⊆U b := by intro x; simp only [U, mem_filter, Nat.mem_primesLE]; grind
  rw [←card_sdiff_of_subset sub]; congr 1; ext x; simp [U, Nat.mem_primesLE]; grind
private lemma increment (k n : ℕ) (lo : N k ≤ n) (hi : n ≤ N (k + 1)) :
    A n - A (N k) = piR (min n (2 * N k) : ℕ) - piR (N k) := by
  classical
  have eq : ((Ioc (N k) n).filter (fun p => p.Prime ∧ good p)) =
      ((Ioc (N k) (min n (2 * N k))).filter (fun p => p.Prime ∧ True)) := by
    ext p; simp only [mem_filter, mem_Ioc, and_true, le_min_iff]
    by_cases h : p.Prime <;> simp only [h, true_and, and_true, false_and, and_false]
    constructor
    · rintro ⟨⟨l, r⟩, g⟩; exact ⟨l, r, (markBlock h l (r.trans hi)).mp g⟩
    · rintro ⟨l, r, g⟩; exact ⟨⟨l, r⟩, (markBlock h l (r.trans hi)).mpr g⟩
  have c := congrArg Finset.card eq
  rw [diffCount _ _ lo, diffCount _ _ (by omega)] at c
  simp only [Finset.filter_true, Nat.primesLE_card_eq_primeCounting] at c
  have sub : ((N k).primesLE.filter good).card ≤ (n.primesLE.filter good).card := by
    apply card_le_card; intro x; simp only [mem_filter, Nat.mem_primesLE]; grind
  have pp : (N k).primeCounting ≤ (min n (2 * N k)).primeCounting :=
      Nat.monotone_primeCounting (by omega)
  have v := congrArg (Nat.cast : ℕ → ℝ) c
  rw [Nat.cast_sub sub, Nat.cast_sub pp] at v
  simpa only [A, piR, Nat.floor_natCast] using v

private lemma Hnext (k : ℕ) : H (k + 1) = 10 * H k := by simp [H, pow_succ']
private lemma Nnext (k : ℕ) : N (k + 1) = 10 * N k := by simp [N, pow_succ']
private lemma decade (k : ℕ) (t : ℝ) (lo : 1 ≤ t) (hi : t ≤ 10) :
    A ⌊t * H k⌋₊-A (N k) = piR ((min t 2) * H k) - piR (H k) := by
  have pos := (lt_trans zero_lt_one (Hpos k)).le
  have l : N k ≤ ⌊t * H k⌋₊ := Nat.le_floor (by
    rw [Hcast]; nlinarith [mul_nonneg (sub_nonneg.mpr lo) pos])
  have r : ⌊t * H k⌋₊ ≤ N (k + 1) := by
    apply Nat.floor_le_of_le; rw [Hcast, Hnext]; gcongr
  have eq := increment k _ l r
  have floor : min ⌊t * H k⌋₊ (2 * N k) = ⌊(min t 2) * H k⌋₊ := by
    rw [show min t 2 * H k = min (t * H k) (2 * H k) by rcases le_total t 2 with ht|ht <;>
        simp [ht, mul_le_mul_of_nonneg_right ht pos], (show Monotone (Nat.floor : ℝ → ℕ) from
        fun _ _ h => Nat.floor_mono h).map_min]
    have fl : ⌊2 * H k⌋₊ = 2 * N k := by
      rw [←Hcast, ←Nat.cast_ofNat (n := 2), ←Nat.cast_mul, Nat.floor_natCast]
    rw [fl]
  simpa only [piR, Nat.floor_natCast, floor, Hcast] using eq
private lemma piPos {n : ℕ} (hn : N 0 ≤ n) : 0 < piR n := by
  rw [piR, Nat.floor_natCast]; exact_mod_cast (Nat.pos_of_ne_zero (mt
      Nat.primeCounting_eq_zero_iff.mp (by change 10 ≤ n at hn; omega)))
private lemma piMono : Monotone piR := fun _ _ h => Nat.cast_le.mpr
    (Nat.monotone_primeCounting (Nat.floor_mono h))
private lemma baseRatio : Tendsto (fun k => A (N k) / piR (H k)) atTop (𝓝 (1 / 9 : ℝ)) := by
  apply stolz_cesaro
  · apply strictMono_nat_of_lt_succ; intro k
    have nonzero := Nat.exists_prime_lt_and_le_two_mul (n := N k) (by dsimp [N]; positivity)
    obtain ⟨p, hp, hl, hr⟩ := nonzero
    rw [←Hcast, ←Hcast, piR, piR, Nat.floor_natCast, Nat.floor_natCast, Nat.cast_lt,
        ←Nat.primesLE_card_eq_primeCounting, ←Nat.primesLE_card_eq_primeCounting]
    apply card_lt_card; apply Finset.ssubset_iff_of_subset (fun x hx =>
        Nat.mem_primesLE.mpr ⟨by rw [Nnext]; nlinarith [(Nat.mem_primesLE.mp hx).1],
        (Nat.mem_primesLE.mp hx).2⟩) |>.mpr
    exact ⟨p, Nat.mem_primesLE.mpr ⟨by rw [Nnext]; omega, hp⟩, fun h => (not_le.mpr hl)
        (Nat.mem_primesLE.mp h).1⟩
  · exact tendsto_natCast_atTop_atTop.comp (Nat.tendsto_primeCounting.comp
      (tendsto_nat_floor_atTop.comp Htop))
  · have top := ((scaledPi 2 (by norm_num)).sub (scaledPi 1 (by norm_num))).div
      ((scaledPi 10 (by norm_num)).sub (scaledPi 1 (by norm_num))) (by norm_num)
    convert top using 1
    · funext k; rw [←Nat.floor_natCast (R := ℝ) (N (k + 1)), Hcast, Hnext, decade k 10 (by
        norm_num) le_rfl]
      simp only [Pi.div_apply, min_eq_right (by norm_num : (2 : ℝ) ≤ 10), one_mul, ← sub_div]
      have sc : 0 < scale k := div_pos (by linarith [Hpos k]) (Real.log_pos (Hpos k))
      rw [div_div_div_cancel_right₀ sc.ne']
    · norm_num
private lemma profile (t : ℝ) (hl : 1 ≤ t) (hr : t ≤ 10) :
    Tendsto (fun k => A ⌊t * H k⌋₊/piR (t * H k)) atTop (𝓝 ((1 / 9 + min t 2 - 1) / t)) := by
  have ha := baseRatio.mul (scaledPi 1 (by norm_num))
  have tt := scaledPi t (by linarith)
  have lim := ((ha.add (scaledPi (min t 2) (lt_min (by linarith) (by norm_num)))).sub
    (scaledPi 1 (by norm_num))).div tt (by linarith)
  convert lim using 1
  · funext k
    have d := decade k t hl hr
    have pp := piPos (n := N k) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Hcast] at pp; have hscale : 0 < scale k := div_pos (by linarith [Hpos k])
        (Real.log_pos (Hpos k))
    simp only [Pi.div_apply, one_mul]; by_cases hz : piR (t * H k) = 0
    · simp [hz]
    · rw [show A ⌊t * H k⌋₊ = A (N k) + piR (min t 2 * H k) - piR (H k) by linarith [d]]
      field_simp [pp.ne', hscale.ne', hz]
  · ring
private noncomputable def B (k : ℕ) (b : ℝ) : Finset ℕ := (Ioc (N k) ⌊b * H k⌋₊).filter Nat.Prime
private noncomputable def mass (s : ℝ) (k : ℕ) (b : ℝ) : ℝ := ∑ p ∈ B k b, (p : ℝ) ^ (-s)
private lemma harmonicBlock {b : ℝ} (b1 : 1 ≤ b) : Tendsto (fun k => Real.log (H k) * mass
    1 k b) atTop (𝓝 (Real.log b)) := by
  let f (k : ℕ) (t : ℝ) := (piR (t * H k) / scale k) / t ^ 2
  have point (t : ℝ) (ht : t ∈ Set.Ioc 1 b) : Tendsto (fun k => f k t) atTop (𝓝 t⁻¹) := by
    convert (scaledPi t (by linarith [ht.1])).div_const (t ^ 2) using 1; field_simp
  have bd := (scaledPi b (by linarith)).bddAbove_range
  obtain ⟨C, hC⟩ := bd
  have lim : Tendsto (fun k => ∫ t in Set.Ioc 1 b, f k t) atTop (𝓝 (∫ t in Set.Ioc 1 b, t⁻¹)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => |C|)
    · intro k; apply Measurable.aestronglyMeasurable
      have m : Measurable (fun t : ℝ => piR (t * H k)) := (piMono.measurable.comp
          (measurable_id.mul_const _))
      exact (m.div_const _).div (measurable_id.pow_const 2)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · intro k; filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hs : 0 < scale k := div_pos (by linarith [Hpos k]) (Real.log_pos (Hpos k))
      have v : 0 ≤ piR (t * H k) := Nat.cast_nonneg _
      have le := hC (Set.mem_range_self k)
      have hh := piMono (mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ H k by linarith [Hpos k]))
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]; exact (div_le_self
          (div_nonneg v hs.le) (by nlinarith [ht.1])).trans ((div_le_div_of_nonneg_right hh
          hs.le).trans (le.trans (le_abs_self _)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact point _ ht
  have I : ∫ t in Set.Ioc 1 b, t⁻¹ = Real.log b := by
    rw [←intervalIntegral.integral_of_le b1, integral_inv_of_pos (by norm_num) (by linarith)]; simp
  rw [I] at lim
  have eq (k : ℕ) : Real.log (H k) * mass 1 k b = (piR (b * H k) / scale k) / b - piR (H k)
      / scale k + ∫ t in Set.Ioc 1 b, f k t := by
    let h := H k
    have hpos : 0 < h := lt_trans zero_lt_one (Hpos k)
    let c (n : ℕ) := if n.Prime then (1 : ℝ) else 0
    have sumc (x : ℝ) : ∑ n ∈ Icc 0 ⌊x⌋₊, c n = piR x := by
      rw [piR, ←Nat.primesLE_card_eq_primeCounting]
      rw [Nat.primesLE_eq_filter_Icc_zero, Finset.card_filter]
      push_cast
      rfl
    have d : ∀ t ∈ Set.Icc h (b * h), DifferentiableAt ℝ (fun x : ℝ=>x⁻¹) t := fun t ht =>
        differentiableAt_inv (by linarith [ht.1])
    have der : deriv (fun x : ℝ=>x⁻¹) = fun x => -(x ^ 2)⁻¹ := by funext x; simp [deriv_inv']
    have si := sum_mul_eq_sub_sub_integral_mul c (f := fun x : ℝ=>x⁻¹) hpos.le (show h ≤ b
        * h by nlinarith) d (by
      rw [der]; apply ContinuousOn.integrableOn_Icc; exact ((continuousOn_id.pow 2).inv₀
          (fun (x : ℝ) (hx : x ∈ Set.Icc h (b * h)) => pow_ne_zero _ (ne_of_gt (hpos.trans_le
          hx.1)))).neg)
    simp_rw [sumc] at si; rw [der] at si
    have sumEq : mass 1 k b = ∑ n ∈ Ioc ⌊h⌋₊ ⌊b * h⌋₊, (n : ℝ)⁻¹ * c n := by
      dsimp [mass, B, c, h]
      rw [←Hcast, Nat.floor_natCast]
      simp [Finset.sum_filter, Real.rpow_neg_one]
    rw [sumEq, si]
    rw [←intervalIntegral.integral_of_le (show h ≤ b * h by nlinarith),
        ←intervalIntegral.integral_of_le b1]
    have shift := intervalIntegral.integral_comp_mul_right (f := fun t => -(t ^ 2)⁻¹ * piR
        t) (a := 1) (b := b) hpos.ne'
    rw [one_mul] at shift
    rw [smul_eq_mul] at shift
    have shift' : (∫ t in h..b * h, -(t ^ 2)⁻¹ * piR t) = h * (∫ t in (1 : ℝ)..b, -((t * h)
        ^ 2)⁻¹ * piR (t * h)) := by
      rw [shift]; field_simp
    rw [shift']; have logne := (Real.log_pos (Hpos k)).ne'
    have int : (∫ t in (1 : ℝ)..b, f k t) = (-Real.log h * h) * (∫ t in (1 : ℝ)..b, -((t *
        h) ^ 2)⁻¹ * piR (t * h)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      have tp : 0 < t := by rw [Set.uIcc_of_le b1] at ht; linarith [ht.1]
      dsimp [f, scale]; change piR (t * h) / (h / Real.log h) / t ^ 2 = _
      field_simp [hpos.ne', tp.ne', logne]
    rw [int]; change Real.log h * _ = _ ; dsimp only [scale]; subst h
    field_simp [hpos.ne', logne, show b ≠ 0 by linarith]; ring
  simp_rw [eq]; have l := (((scaledPi b (by linarith)).div_const b).sub (scaledPi 1 (by
      norm_num))).add lim
  simpa [one_mul, div_self (by linarith : b ≠ 0)] using l

private abbrev L : Filter ℝ := 𝓝[>] (1 : ℝ)
private noncomputable def term (s : ℝ) (P : ℕ → Prop) (n : ℕ) : ℝ := by
  classical exact if n.Prime ∧ P n then (n : ℝ) ^ (-s) else 0
private noncomputable def cutSum (s : ℝ) (P : ℕ → Prop) (n : ℕ) := ∑ i ∈ range (n + 1), term s P i
private noncomputable def total (s : ℝ) (P : ℕ → Prop) := ∑' i, term s P i
private lemma termsum {s : ℝ} (hs : 1 < s) (P : ℕ → Prop) : Summable (term s P) := by
  classical
  apply (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).of_nonneg_of_le
  · intro n; unfold term; split_ifs <;> positivity
  · intro n; unfold term; split_ifs <;> first | rfl | positivity
private lemma tendPartial {s : ℝ} (hs : 1 < s) (P : ℕ → Prop) :
    Tendsto (fun k => cutSum s P (N k)) atTop (𝓝 (total s P)) :=
  (termsum hs P).hasSum.tendsto_sum_nat.comp <| (tendsto_add_atTop_nat 1).comp <|
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10 : ℕ))).comp (tendsto_add_atTop_nat 1)
private lemma totalTop : Tendsto (fun s => total s (fun _ => True)) L atTop := by
  let f (s : ℝ) := ∑' p : {p : ℕ // p.Prime}, (p.val : ℝ) ^ (-s)
  have eq (s : ℝ) : total s (fun _ => True) = f s := by
    classical
    change total s _ = ∑' p : ({p : ℕ | p.Prime} : Set ℕ), ((p.val : ℕ) : ℝ) ^ (-s)
    rw [_root_.tsum_subtype ({p : ℕ | p.Prime} : Set ℕ) (fun n : ℕ => (n : ℝ) ^ (-s))];
        unfold total; apply tsum_congr; intro i; by_cases h : i.Prime <;> simp [term,
        Set.indicator, h]
  have big := NumberTheory.PrimeCounting.prime_sums_near_one.1
  obtain ⟨C, hC⟩ := big.bound
  have log : Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) L atTop := by
    apply Real.tendsto_log_atTop.comp
    simp only [one_div]; apply tendsto_inv_nhdsGT_zero.comp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((continuous_sub_right 1).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ))] with s h using sub_pos.mpr h
  rw [tendsto_atTop] at log ⊢; intro b
  filter_upwards [log (b + C), hC] with s hs hb
  change ‖f s - Real.log (1 / (s - 1))‖ ≤ C*‖(1 : ℝ)‖ at hb
  rw [norm_one, mul_one, Real.norm_eq_abs] at hb; rw [eq]; linarith [(abs_le.mp hb).1]
private lemma partialStep (s : ℝ) (k : ℕ) :
    cutSum s good (N (k + 1)) - cutSum s good (N k) = mass s k 2 ∧
    cutSum s (fun _=>True) (N (k + 1)) - cutSum s (fun _=>True) (N k) = mass s k 10 := by
  classical
  have sub : N k ≤ N (k + 1) := by rw [Nnext]; omega
  have calcStep (P : ℕ → Prop) : cutSum s P (N (k + 1)) - cutSum s P (N k) =
      ∑ n ∈ Ioc (N k) (N (k + 1)), term s P n := by
    have f := Finset.sum_range_add_sum_Ico (term s P) (Nat.succ_le_succ sub)
    have eq : Ico (N k + 1) (N (k + 1) + 1) = Ioc (N k) (N (k + 1)) := by ext n; simp
    rw [eq] at f
    unfold cutSum
    linarith
  have eq (a : ℕ) : ⌊(a : ℝ) * H k⌋₊ = a * N k := by rw [←Hcast, ←Nat.cast_mul, Nat.floor_natCast]
  constructor
  · rw [calcStep]; unfold mass B; rw [←Nat.cast_ofNat (n := 2), eq, Finset.sum_filter]
    unfold term
    have fs : (Ioc (N k) (N (k + 1))).filter (fun n => n.Prime ∧ good n) = (Ioc (N k) (2 *
        N k)).filter Nat.Prime := by
      ext n; simp only [mem_filter, mem_Ioc]; constructor
      · rintro ⟨⟨l, r⟩, hn, g⟩; exact ⟨⟨l, (markBlock hn l r).mp g⟩, hn⟩
      · rintro ⟨⟨l, r⟩, hn⟩; have nr : n ≤ N (k + 1) := by rw [Nnext]; omega
        exact ⟨⟨l, nr⟩, hn, (markBlock hn l nr).mpr r⟩
    simp only [← Finset.sum_filter, fs]
  · rw [calcStep]
    unfold mass B term
    rw [←Nat.cast_ofNat (n := 10), eq, Nnext, Finset.sum_filter]
    simp
private lemma boundMass {s b : ℝ} (hs : 1 ≤ s) (hb : 1 ≤ b) (hb' : b ≤ 10) (k : ℕ) :
    (10 : ℝ) ^ (1 - s) * H k ^ (1 - s) * mass 1 k b ≤ mass s k b ∧ mass s k b ≤ H k ^ (1 -
        s) * mass 1 k b := by
  have h := (lt_trans zero_lt_one (Hpos k))
  have bnd {p : ℕ} (hp : p ∈ B k b) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1)
  have e (p : ℕ) (hp : p ∈ B k b) : (10 : ℝ) ^ (1 - s) * H k ^ (1 - s) * (p : ℝ) ^ (-1 : ℝ)
      ≤ (p : ℝ) ^ (-s) ∧
      (p : ℝ) ^ (-s) ≤ H k ^ (1 - s) * (p : ℝ) ^ (-1 : ℝ) := by
    obtain ⟨l, r⟩ := bnd hp; have lp : H k ≤ (p : ℝ) := by rw [←Hcast]; exact_mod_cast l.le
    have pr : (p : ℝ) ≤ 10 * H k := (Nat.le_floor_iff (mul_nonneg (by linarith) h.le)).mp r
        |>.trans (mul_le_mul_of_nonneg_right hb' h.le)
    have pow := Real.rpow_le_rpow_of_nonpos (h.trans_le lp) pr (by linarith : 1 - s ≤ 0)
    have pow' := Real.rpow_le_rpow_of_nonpos h lp (by linarith : 1 - s ≤ 0)
    rw [Real.mul_rpow (by norm_num) h.le] at pow
    rw [show -s = (1 - s) + (-1) by ring, Real.rpow_add (h.trans_le lp)]
    exact ⟨mul_le_mul_of_nonneg_right pow (by positivity), mul_le_mul_of_nonneg_right pow'
        (by positivity)⟩
  unfold mass
  simp_rw [Finset.mul_sum]
  exact ⟨sum_le_sum fun p hp => (e p hp).1, sum_le_sum fun p hp => (e p hp).2⟩
private lemma massRatio : Tendsto (fun sk : ℝ × ℕ => mass sk.1 sk.2 2 / mass sk.1 sk.2 10)
    (L ×ˢ atTop) (𝓝 (Real.log 2 / Real.log 10)) := by
  have r := (harmonicBlock (b := 2) (by norm_num)).div (harmonicBlock (b := 10) (by
      norm_num)) (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne'
  have r' : Tendsto (fun k => mass 1 k 2 / mass 1 k 10) atTop (𝓝 (Real.log 2 / Real.log 10)) :=
    r.congr fun k => mul_div_mul_left _ _ (Real.log_pos (Hpos k)).ne'
  have a : Tendsto (fun s : ℝ => (10 : ℝ) ^ (1 - s)) L (𝓝 1) := by
    have hc : ContinuousAt (fun s : ℝ => (10 : ℝ) ^ (1 - s)) 1 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have r₂ := r'.comp (tendsto_snd (f := L) (g := atTop (α := ℕ)))
  have a₁ := a.comp (tendsto_fst (g := atTop (α := ℕ)))
  have pos := (harmonicBlock (b := 10) (by norm_num)).eventually (lt_mem_nhds (Real.log_pos
      (by norm_num : (1 : ℝ) < 10)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using a₁.mul r₂)
    (by simpa using r₂.div a₁ (by norm_num : (1 : ℝ) ≠ 0))
  all_goals filter_upwards [(Filter.prod_mem_prod (self_mem_nhdsWithin (a := (1 : ℝ)) :
      Set.Ioi 1 ∈ L) pos)] with sk hsk
  all_goals have hs : 1 ≤ sk.1 := le_of_lt hsk.1
  all_goals have hd : 0 < mass 1 sk.2 10 := pos_of_mul_pos_right hsk.2 (Real.log_pos (Hpos _)).le
  all_goals have lo := boundMass hs (by norm_num : (1 : ℝ) ≤ 2) (by norm_num) sk.2
  all_goals have hi := boundMass hs (by norm_num : (1 : ℝ) ≤ 10) le_rfl sk.2
  all_goals have pp : 0 < (10 : ℝ) ^ (1 - sk.1) := by positivity
  all_goals have hh : 0 < H sk.2 ^ (1 - sk.1) := Real.rpow_pos_of_pos (lt_trans zero_lt_one
      (Hpos _)) _
  all_goals have hsD : 0 < mass sk.1 sk.2 10 := lt_of_lt_of_le (mul_pos (mul_pos pp hh) hd) hi.1
  all_goals have num : 0 ≤ mass 1 sk.2 2 := Finset.sum_nonneg fun _ _ => by positivity
  · change (10 : ℝ) ^ (1 - sk.1) * (mass 1 sk.2 2 / mass 1 sk.2 10) ≤
        mass sk.1 sk.2 2 / mass sk.1 sk.2 10
    rw [← mul_div_assoc, div_le_div_iff₀ hd hsD]
    nlinarith [mul_le_mul_of_nonneg_left hi.2 (mul_nonneg pp.le num),
      mul_le_mul_of_nonneg_right lo.1 hd.le]
  · change mass sk.1 sk.2 2 / mass sk.1 sk.2 10 ≤
        (mass 1 sk.2 2 / mass 1 sk.2 10) / (10 : ℝ) ^ (1 - sk.1)
    rw [div_div, div_le_div_iff₀ hsD (mul_pos hd pp)]
    nlinarith [mul_le_mul_of_nonneg_right lo.2 (mul_nonneg hd.le pp.le),
      mul_le_mul_of_nonneg_left hi.1 num]

private lemma massNN (s : ℝ) (k : ℕ) (b : ℝ) : 0 ≤ mass s k b := Finset.sum_nonneg fun _ _
    => by positivity
private lemma cutNN (s : ℝ) (P : ℕ → Prop) (n : ℕ) : 0 ≤ cutSum s P n := by
  apply Finset.sum_nonneg; intro i _; dsimp [term]; split_ifs <;> positivity
private lemma cutBound {s : ℝ} (hs : 1 ≤ s) (P : ℕ → Prop) (n : ℕ) : cutSum s P n ≤ n + 1 := by
  calc cutSum s P n ≤ ∑ _i ∈ range (n + 1), (1 : ℝ) := by
         apply sum_le_sum; intro i _; unfold term; split_ifs with h
         · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h.1.one_le) (by linarith)
         · norm_num
       _ = _ := by simp
private lemma density : Tendsto (fun s => total s good / total s (fun _ => True)) L (𝓝
    (Real.log 2 / Real.log 10)) := by
  let r := Real.log 2 / Real.log 10
  have rp : 0 ≤ r := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  rw [Metric.tendsto_nhds]; intro ε hε
  have near := (Metric.tendsto_nhds.mp massRatio) (ε / 2) (by linarith)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp near
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hV
  let M : ℝ := (1 + r) * ((N k : ℝ) + 1)
  filter_upwards [hU, self_mem_nhdsWithin (a := (1 : ℝ)), totalTop.eventually
      (eventually_gt_atTop (2 * M / ε + 1))] with s hs hs1 hsBig
  have one : 1 < s := hs1
  let T := cutSum s (fun _=>True); let A := cutSum s good
  have step (j : ℕ) (hj : k ≤ j) : |mass s j 2 - r * mass s j 10| ≤ (ε / 2) * mass s j 10 := by
    have e := hUV (show (s, j) ∈ U ×ˢ V from ⟨hs, hk j hj⟩)
    change dist (mass s j 2 / mass s j 10) r < ε / 2 at e; rw [Real.dist_eq] at e
    have pos : 0 < mass s j 10 := by
      obtain ⟨p, hp, hl, hr⟩ := Nat.exists_prime_lt_and_le_two_mul (N j) (by dsimp [N]; positivity)
      unfold mass; apply Finset.sum_pos' (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i)
          _) ⟨p, ?_, Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _⟩
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨hl, ?_⟩, hp⟩
      apply Nat.le_floor
      rw [← Hcast]
      exact_mod_cast (show p ≤ 10 * N j by omega)
    calc
      _ = |(mass s j 2 / mass s j 10 - r) * mass s j 10| := by congr 1; field_simp
      _ = _ := abs_mul ..
      _ ≤ _ := by rw [abs_of_pos pos]; gcongr
  have bound (j : ℕ) (hj : k ≤ j) : |A (N j) - r * T (N j)| ≤ M + ε / 2 * T (N j) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have a := cutBound one.le good (N k); have b := cutBound one.le (fun _=>True) (N k)
      have a0 := cutNN s good (N k); have b0 := cutNN s (fun _=>True) (N k)
      change |cutSum s good (N k) - r * cutSum s (fun _=>True) (N k)| ≤ _
      apply abs_le.mpr
      dsimp [M, T]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left b rp, mul_nonneg rp b0,
          mul_nonneg hε.le b0]
    | succ j hj ih =>
      obtain ⟨n, d⟩ := partialStep s j
      change A (N (j + 1)) - A (N j) = _ at n; change T (N (j + 1)) - T (N j) = _ at d
      have st := step j hj
      calc
        _ = |(A (N j) - r * T (N j)) + (mass s j 2 - r * mass s j 10)| := by
          congr 1; linear_combination n - r * d
        _ ≤ _ := abs_add_le ..
        _ ≤ _ := by linarith [add_le_add ih st, congrArg (fun z => ε / 2 * z) d]
  have l := ((tendPartial one good).sub ((tendPartial one (fun _=>True)).const_mul r)).abs
  have g := ((tendPartial one (fun _=>True)).const_mul (ε / 2)).const_add M
  have fin := le_of_tendsto_of_tendsto l g (eventually_atTop.mpr ⟨k, fun j hj => bound j hj⟩)
  have m0 : 0 ≤ M := by dsimp [M]; positivity
  have pos : 0 < total s (fun _=>True) := by
    nlinarith [div_nonneg (by linarith : 0 ≤ 2 * M) hε.le]
  rw [Real.dist_eq, div_sub', abs_div, abs_of_pos pos, div_lt_iff₀ pos] <;> try exact pos.ne'
  have sm : 2 * M < ε * total s (fun _=>True) := by
    have := (div_lt_iff₀ hε).mp (show 2 * M / ε < total s (fun _=>True) by linarith); linarith
  change |total s good - total s (fun _=>True) * r|<_; rw [mul_comm _ r]; nlinarith

private noncomputable def ratio (n : ℕ) := A n / piR n
private lemma rbounds (n : ℕ) : 0 ≤ ratio n ∧ ratio n ≤ 1 := by
  classical
  have c := Finset.card_le_card (filter_subset good n.primesLE)
  rw [Nat.primesLE_card_eq_primeCounting] at c
  have na : 0 ≤ A n := Nat.cast_nonneg _
  have pa : 0 ≤ piR n := Nat.cast_nonneg _
  refine ⟨div_nonneg na pa, ?_⟩; by_cases z : piR n = 0
  · simp [ratio, z]
  · apply (div_le_one (lt_of_le_of_ne pa (Ne.symm z))).mpr
    simpa only [A, piR, Nat.floor_natCast] using (Nat.cast_le (α := ℝ)).mpr c
private lemma bracket {n k : ℕ} (lo : N k ≤ n) (hi : n ≤ N (k + 1)) :
    min (ratio (N k)) (ratio (N (k + 1))) ≤ ratio n ∧ ratio n ≤ ratio (2 * N k) := by
  classical
  have nx (j : ℕ) : N 0 ≤ N j := Nat.pow_le_pow_right (by decide) (by omega)
  have mid : N k ≤ 2 * N k := by omega
  have hi2 : 2 * N k ≤ N (k + 1) := by rw [Nnext]; omega
  have rising {i j : ℕ} (li : N k ≤ i) (ij : i ≤ j) (jh : j ≤ 2 * N k) : ratio i ≤ ratio j := by
    have a := increment k i li (ij.trans (jh.trans hi2))
    have b := increment k j (li.trans ij) (jh.trans hi2)
    rw [min_eq_left (ij.trans jh)] at a; rw [min_eq_left jh] at b
    have na : A i ≤ piR i := by
      have h := (rbounds i).2; exact (div_le_one (piPos ((nx k).trans li))).mp h
    unfold ratio
    apply (div_le_div_iff₀ (piPos ((nx k).trans li)) (piPos ((nx k).trans (li.trans ij)))).mpr
    have m := piMono (Nat.cast_le.mpr ij : (i : ℝ) ≤ j)
    have t : A j = A i + (piR j - piR i) := by linarith
    rw [t]; nlinarith [mul_nonneg (sub_nonneg.mpr na) (sub_nonneg.mpr m)]
  have last {i j : ℕ} (li : 2 * N k ≤ i) (ij : i ≤ j) (jh : j ≤ N (k + 1)) : ratio j ≤ ratio i := by
    have a := increment k i (mid.trans li) (ij.trans jh)
    have b := increment k j (mid.trans (li.trans ij)) jh
    rw [min_eq_right li] at a; rw [min_eq_right (li.trans ij)] at b
    unfold ratio; rw [show A j = A i by linarith]; exact div_le_div_of_nonneg_left
        (Nat.cast_nonneg _) (piPos ((nx k).trans (mid.trans li))) (piMono (by exact_mod_cast
        ij))
  rcases le_total n (2 * N k) with h|h
  · exact ⟨min_le_of_left_le (rising le_rfl lo h), rising lo h le_rfl⟩
  · exact ⟨min_le_of_right_le (last h hi le_rfl), last le_rfl h hi⟩
private lemma extremes : liminf ratio atTop = 1 / 9 ∧ limsup ratio atTop = 5 / 9 := by
  let k (n : ℕ) := Nat.log 10 n - 1
  have kt : Tendsto k atTop atTop := by
    rw [tendsto_atTop]; intro m; filter_upwards [eventually_ge_atTop (10 ^ (m + 1))] with n hn
    have h := Nat.le_log_of_pow_le (by decide : 1 < 10) hn; dsimp [k]; omega
  have bounds : ∀ᶠ n in atTop, min (ratio (N (k n))) (ratio (N (k n + 1))) ≤ ratio n ∧
      ratio n ≤ ratio (2 * N (k n)) := by
    filter_upwards [eventually_ge_atTop (10 : ℕ)] with n hn
    have h : 1 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
    apply bracket
    · dsimp [k, N]; rw [Nat.sub_add_cancel h]; exact Nat.pow_log_le_self _ (by omega)
    · dsimp [N, k]; rw [show Nat.log 10 n - 1 + 1 + 1 = Nat.log 10 n + 1 by omega]; exact
        (Nat.lt_pow_succ_log_self (by decide) _).le
  have nt : Tendsto N atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 <
      (10 : ℕ))).comp (tendsto_add_atTop_nat 1)
  have nt2 : Tendsto (fun j => 2 * N j) atTop atTop := tendsto_atTop_mono (fun j => (by
      omega : N j ≤ 2 * N j)) nt
  have v1 : Tendsto (fun j => ratio (N j)) atTop (𝓝 (1 / 9 : ℝ)) := by
    simpa only [ratio, Hcast] using baseRatio
  have v2 : Tendsto (fun j => ratio (2 * N j)) atTop (𝓝 (5 / 9 : ℝ)) := by
    have h := profile 2 (by norm_num) (by norm_num)
    convert h using 1
    · funext j
      unfold ratio
      rw [show (2 : ℝ) * H j = ((2 * N j : ℕ) : ℝ) by simp [Hcast], Nat.floor_natCast]
    · norm_num
  have bounded (f : Filter ℕ) : IsBoundedUnder (· ≤ ·) f ratio :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun n => (rbounds n).2)⟩
  have bounded' (f : Filter ℕ) : IsBoundedUnder (·≥·) f ratio :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n => (rbounds n).1)⟩
  have vmin : Tendsto (fun n => min (ratio (N (k n))) (ratio (N (k n + 1)))) atTop (𝓝 (1 /
      9 : ℝ)) := by
    simpa only [min_self, Function.comp_def] using (v1.comp kt).min (v1.comp
        ((tendsto_add_atTop_nat 1).comp kt))
  have vmax : Tendsto (fun n => ratio (2 * N (k n))) atTop (𝓝 (5 / 9 : ℝ)) := v2.comp kt
  have down := liminf_le_liminf (bounds.mono fun _ h => h.1) vmin.isBoundedUnder_ge
      (bounded (atTop (α := ℕ))).isCoboundedUnder_ge
  have up := limsup_le_limsup (bounds.mono fun _ h => h.2) (bounded' (atTop (α :=
      ℕ))).isCoboundedUnder_le vmax.isBoundedUnder_le
  rw [vmin.liminf_eq] at down; rw [vmax.limsup_eq] at up
  refine ⟨le_antisymm ?_ down, le_antisymm up ?_⟩
  · rw [←v1.liminf_eq]
    exact nt.liminf_le_liminf_comp ((bounded (map N atTop)).isCoboundedUnder_ge)
      (bounded' (atTop (α := ℕ)))
  · rw [←v2.limsup_eq]; exact nt2.limsup_comp_le_limsup ((bounded' (map (fun j => 2 * N j)
      atTop)).isCoboundedUnder_le) (bounded (atTop (α := ℕ)))

/-- **Cutoff profile and Dirichlet density of the primes beginning with one.**
On the decimal scale $x=t10^k$, for $1\leq t\leq10$, the proportion among primes tends to
$(1/9+\min(t,2)-1)/t$. Hence the lower and upper proportions are $1/9$ and $5/9$: there is
no natural density relative to the primes. Weighting each prime by $p^{-s}$ instead gives
a limit as $s$ decreases to one, namely $\log 2/\log 10$.

Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 9, Problem 4(h)–(j), p. 6,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet9.pdf#page=6>. The cutoff profile and
its sharp extrema are derived here. -/
public theorem prime_leading_digit_one_cutoff_profile_and_dirichlet_density :
    let digit (n : ℕ) := ∃ j : ℕ, 10 ^ j ≤ n ∧ n < 2 * 10 ^ j
    let A (n : ℕ) := by classical exact ((n.primesLE.filter digit).card : ℝ)
    let R (n : ℕ) := A n / (n.primeCounting : ℝ)
    (∀ t : ℝ, 1 ≤ t → t ≤ 10 → Tendsto (fun k : ℕ => R ⌊t * 10 ^ k⌋₊) atTop (𝓝 ((1 / 9 +
        min t 2 - 1) / t))) ∧
      liminf R atTop = 1 / 9 ∧ limsup R atTop = 5 / 9 ∧
      Tendsto (fun s : ℝ => (∑' p : ℕ, (by classical exact if p.Prime ∧ digit p then (p :
          ℝ) ^ (-s) else 0)) /
        (∑' p : ℕ, if p.Prime then (p : ℝ) ^ (-s) else 0)) (𝓝[>] 1) (𝓝 (Real.log 2 /
            Real.log 10)) := by
  classical
  refine ⟨fun t a b => ?_, ?_, ?_, ?_⟩
  · exact (tendsto_add_atTop_iff_nat 1).mp (profile t a b)
  · convert extremes.1 using 2; funext n; simp only [ratio, piR, A, Nat.floor_natCast]; congr 2
  · convert extremes.2 using 2; funext n; simp only [ratio, piR, A, Nat.floor_natCast]; congr 2
  · apply density.congr; intro s; congr 1; apply tsum_congr; intro n; simp [term]
end MetaMathlibExt
