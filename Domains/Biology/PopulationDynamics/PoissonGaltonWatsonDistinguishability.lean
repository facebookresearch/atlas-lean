/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationDynamics.PoissonGaltonWatsonHellinger
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Find

/-!
# Distinguishability of Poisson branching paths

All events below are sets of finite paths. Threshold tests compare the two **joint** masses;
no ratio is taken at a zero mass. Contiguity is directional: a null sequence for the
hypothesis law must also be null for the alternative law.
-/

@[expose] public section

namespace PoissonGaltonWatson

open Real Filter Topology Set
open scoped NNReal

/-- **Probability of a finite-path event.**
For nonnegative immigration and offspring rates `α,β`, deterministic initial count `x`, horizon
`n` and a set `E` of `n`-generation paths, sum the joint masses of the paths belonging to `E`.
Every event on this countable discrete space is measurable.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, §2 (the finite-generation path laws). -/
noncomputable def eventProb (α β : ℝ≥0) (x : ℕ) {n : ℕ} (E : Set (Fin n → ℕ)) : ℝ :=
  ∑' w, E.indicator (pathMass α β n x) w

private theorem event_hasSum (α β : ℝ≥0) (x : ℕ) {n : ℕ} (E : Set (Fin n → ℕ)) :
    HasSum (E.indicator (pathMass α β n x)) (eventProb α β x E) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ (hasSum_pathMass α β n x).summable <;> intro w <;>
    by_cases hw : w ∈ E <;> simp [Set.indicator, hw, mass_nonneg]

private theorem event_nonneg (α β : ℝ≥0) (x : ℕ) {n : ℕ} (E : Set (Fin n → ℕ)) :
    0 ≤ eventProb α β x E :=
  tsum_nonneg fun w => by by_cases hw : w ∈ E <;> simp [Set.indicator, hw, mass_nonneg]

private theorem event_compl (α β : ℝ≥0) (x : ℕ) {n : ℕ} (E : Set (Fin n → ℕ)) :
    eventProb α β x Eᶜ = 1 - eventProb α β x E := by
  have h : HasSum (pathMass α β n x) (eventProb α β x E + eventProb α β x Eᶜ) :=
    ((event_hasSum α β x E).add (event_hasSum α β x Eᶜ)).congr_fun fun w => by
      by_cases hw : w ∈ E <;> simp [hw]
  linarith [h.unique (hasSum_pathMass α β n x)]

private def threshold (αA βA αH βH : ℝ≥0) (x n : ℕ) (z : ℝ) : Set (Fin n → ℕ) :=
  {w | pathMass αH βH n x w < exp (-z) * pathMass αA βA n x w}

private theorem weighted_self {p : ℝ} (hp : 0 ≤ p) (t : Ioo (0 : ℝ) 1) :
    p ^ (t : ℝ) * p ^ (1 - (t : ℝ)) = p := by
  rw [← rpow_add_of_nonneg hp t.2.1.le (sub_nonneg.mpr t.2.2.le),
    show (t : ℝ) + (1 - (t : ℝ)) = 1 by ring, rpow_one]

private theorem threshold_errors (αA βA αH βH : ℝ≥0) (x n : ℕ) (z : ℝ) (t : Ioo (0 : ℝ) 1) :
    let E := threshold αA βA αH βH x n z
    eventProb αH βH x E ≤ exp (-z) ∧
      exp (-z * (1 - (t : ℝ))) * eventProb αA βA x Eᶜ ≤ hellinger αA βA αH βH t n x := by
  let p := pathMass αA βA n x
  let q := pathMass αH βH n x
  let E := threshold αA βA αH βH x n z
  constructor
  · have h := (hasSum_pathMass αA βA n x).mul_left (exp (-z))
    rw [mul_one] at h
    apply hasSum_le _ (event_hasSum αH βH x E) h
    intro w
    by_cases hw : w ∈ E
    · exact (Set.indicator_of_mem hw _).le.trans (le_of_lt hw)
    · rw [Set.indicator_of_notMem hw]
      exact mul_nonneg (exp_nonneg _) (mass_nonneg ..)
  · apply hasSum_le _ ((event_hasSum αA βA x Eᶜ).mul_left _) (hasSum_mix αA βA αH βH t n x)
    intro w
    have hp := mass_nonneg αA βA n x w
    have hq := mass_nonneg αH βH n x w
    by_cases hw : w ∈ Eᶜ
    · rw [Set.indicator_of_mem hw]
      have hw' : exp (-z) * p w ≤ q w := le_of_not_gt hw
      calc _ = p w ^ (t : ℝ) * (exp (-z) * p w) ^ (1 - (t : ℝ)) := by
                 rw [mul_rpow (exp_nonneg _) hp, ← exp_mul, mul_left_comm, weighted_self hp]
           _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg (exp_nonneg _) hp) hw'
             (sub_nonneg.mpr t.2.2.le)) (rpow_nonneg hp _)
    · rw [Set.indicator_of_notMem hw, mul_zero]
      exact mul_nonneg (rpow_nonneg hp _) (rpow_nonneg hq _)

/-- **Entire separation with positive immigration and distinct offspring means.**
Both immigration means `αA,αH` and both offspring means `βA,βH` are positive, and `βA ≠ βH`.
For any initial count, the events where the alternative joint mass exceeds the hypothesis joint
mass have alternative probability tending to one and hypothesis probability tending to zero
along the full sequence of horizons. Equal immigration means and integer rate crossings are allowed.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, Proposition 3.2(c) for the equal-ratio limit,
Proposition 3.5(c), §3.3(a2)–(a5), and Corollary 3.6(a) for separation; the explicit
full-sequence likelihood test and inclusion of zero initial count are derived here. -/
theorem separating_events {αA βA αH βH : ℝ≥0} (hiA : 0 < αA) (hiH : 0 < αH)
    (hA : 0 < βA) (hH : 0 < βH) (hne : βA ≠ βH) (x : ℕ) :
    let E := fun n => {w | pathMass αH βH n x w < pathMass αA βA n x w}
    Tendsto (fun n => eventProb αA βA x (E n)) atTop (𝓝 1) ∧
      Tendsto (fun n => eventProb αH βH x (E n)) atTop (𝓝 0) := by
  let E := fun n => {w | pathMass αH βH n x w < pathMass αA βA n x w}
  let t : Ioo (0 : ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
  have hz := tendsto_hellinger_zero_positiveImmigration hiA hiH hA hH hne t x
  have hc : Tendsto (fun n => eventProb αA βA x (E n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => event_nonneg ..) (fun n => ?_) hz
    simpa [threshold, E] using (threshold_errors αA βA αH βH x n 0 t).2
  constructor
  · simpa [event_compl] using hc.const_sub 1
  · refine squeeze_zero (fun _ => event_nonneg ..) (fun n => ?_) hz
    apply hasSum_le _ (event_hasSum αH βH x (E n)) (hasSum_mix αA βA αH βH t n x)
    intro w
    have hq := mass_nonneg αH βH n x w
    have hp := mass_nonneg αA βA n x w
    by_cases hw : w ∈ E n
    · rw [Set.indicator_of_mem hw]
      calc _ = _ := (weighted_self hq t).symm
           _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow hq (le_of_lt hw) t.2.1.le)
             (rpow_nonneg hq _)
    · rw [Set.indicator_of_notMem hw]
      exact mul_nonneg (rpow_nonneg hp _) (rpow_nonneg hq _)

private theorem zero_path_lower (β : ℝ≥0) (x n : ℕ) :
    exp (-(β : ℝ) * x) ≤ pathMass 0 β n x (fun _ => 0) := by
  have tail0 (m : ℕ) : Fin.tail (fun _ : Fin (m + 1) => (0 : ℕ)) = (fun _ => 0) := rfl
  have hz (m : ℕ) : pathMass 0 β m 0 (fun _ => 0) = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [pathMass, ProbabilityTheory.poissonMeasure_real_singleton, tail0, ih]
  cases n with
  | zero =>
    apply exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr β.coe_nonneg) (Nat.cast_nonneg x)
  | succ n => simp [pathMass, ProbabilityTheory.poissonMeasure_real_singleton, tail0, hz, neg_mul]

/-- **Without immigration the two sequences cannot be entirely separated.**
For any nonnegative offspring means `βA,βH` and deterministic initial population `x`,
there is no strictly increasing sequence of horizons with events whose alternative probabilities
tend to one and hypothesis probabilities to zero. The two laws give the all-zero observed path
a uniformly positive mass, even if both offspring means are supercritical.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, Proposition 3.1(c) and Corollary 3.6(c);
the common-atom argument and inclusion of zero rates are derived here. -/
theorem not_entirelySeparated_noImmigration (βA βH : ℝ≥0) (x : ℕ) :
    ¬ ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (E : (j : ℕ) → Set (Fin (φ j) → ℕ)),
      Tendsto (fun j => eventProb 0 βA x (E j)) atTop (𝓝 1) ∧
      Tendsto (fun j => eventProb 0 βH x (E j)) atTop (𝓝 0) := by
  rintro ⟨φ, _, E, hA, hH⟩
  have hc : Tendsto (fun j => eventProb 0 βA x (E j)ᶜ) atTop (𝓝 0) := by
    simpa [event_compl] using hA.const_sub 1
  obtain ⟨j, hjA, hjH⟩ := ((hc.eventually_lt_const (exp_pos (-(βA : ℝ) * x))).and
    (hH.eventually_lt_const (exp_pos (-(βH : ℝ) * x)))).exists
  have atom (β : ℝ≥0) (S : Set (Fin (φ j) → ℕ)) (hw : (fun _ => 0) ∈ S) :
      exp (-(β : ℝ) * x) ≤ eventProb 0 β x S := by
    refine (zero_path_lower β x (φ j)).trans ?_
    have h := le_hasSum (event_hasSum 0 β x S) (fun _ => 0) (fun w _ =>
      show 0 ≤ S.indicator (pathMass 0 β (φ j) x) w by
        by_cases h : w ∈ S <;> simp [h, mass_nonneg])
    simpa only [Set.indicator_of_mem hw] using h
  by_cases hw : (fun _ => 0) ∈ E j
  · exact (not_le.mpr hjH) (atom βH _ hw)
  · exact (not_le.mpr hjA) (atom βA _ hw)

private theorem event_defect (βA βH : ℝ≥0) (x n : ℕ) (E : Set (Fin n → ℕ))
    (t : Ioo (0 : ℝ) 1) :
    let u := 1 - (t : ℝ)
    (t : ℝ) / 2 * eventProb 0 βA x E ≤ 1 - hellinger 0 βA 0 βH t n x +
      u * exp (log 2 * t / u) * eventProb 0 βH x E := by
  let u := 1 - (t : ℝ)
  let C := u * exp (log 2 * t / u)
  have hu : 0 < u := sub_pos.mpr t.2.2
  let p := pathMass 0 βA n x
  let q := pathMass 0 βH n x
  have tilted (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ (t : ℝ) * b ^ u ≤ t / 2 * a + C * b := by
    let v := log 2 * t / u
    have h := Real.geom_mean_le_arith_mean2_weighted t.2.1.le hu.le
      (mul_nonneg (exp_nonneg (-log 2)) ha) (mul_nonneg (exp_nonneg v) hb)
      (show (t : ℝ) + u = 1 by dsimp [u]; ring)
    have hh : exp (-log 2 * (t : ℝ)) * exp (v * u) = 1 := by
      rw [← exp_add, show v * u = log 2 * t from div_mul_cancel₀ _ hu.ne']
      simp
    rw [mul_rpow (exp_nonneg _) ha, mul_rpow (exp_nonneg _) hb, ← exp_mul, ← exp_mul] at h
    have hprod : exp (-log 2 * (t : ℝ)) * a ^ (t : ℝ) * (exp (v * u) * b ^ u) =
        a ^ (t : ℝ) * b ^ u := by
      calc _ = (exp (-log 2 * (t : ℝ)) * exp (v * u)) * (a ^ (t : ℝ) * b ^ u) := by ring
           _ = _ := by rw [hh, one_mul]
    rw [hprod, exp_neg, exp_log (by norm_num : 0 < (2 : ℝ))] at h
    dsimp only [C]
    change _ ≤ _ + u * exp v * b
    linarith
  have hcmp := hasSum_le (f := fun w => p w ^ (t : ℝ) * q w ^ u)
    (g := fun w => ((t : ℝ) * p w + u * q w - ((t : ℝ)/2) * E.indicator p w) + C * E.indicator q w)
    (fun w => by
      have hp := mass_nonneg 0 βA n x w
      have hq := mass_nonneg 0 βH n x w
      by_cases hw : w ∈ E
      · simp only [Set.indicator_of_mem hw]
        linarith [tilted _ _ hp hq, mul_nonneg hu.le hq]
      · simp only [Set.indicator_of_notMem hw, mul_zero, sub_zero, add_zero]
        exact Real.geom_mean_le_arith_mean2_weighted t.2.1.le hu.le hp hq (by dsimp [u]; ring))
    (hasSum_mix 0 βA 0 βH t n x) (((((hasSum_pathMass 0 βA n x).mul_left (t : ℝ)).add
      ((hasSum_pathMass 0 βH n x).mul_left u)).sub ((event_hasSum 0 βA x E).mul_left _)).add
      ((event_hasSum 0 βH x E).mul_left C))
  change _ ≤ _ + C * _
  dsimp only [u] at hcmp
  linarith

private noncomputable def geom (A H : ℝ≥0) (z : ℝ) : ℝ := (A : ℝ) ^ z * (H : ℝ) ^ (1-z)

private noncomputable def arith (A H : ℝ≥0) (z : ℝ) : ℝ := z * A + (1-z) * H

private theorem geom_cont {A H : ℝ≥0} (hA : 0 < A) (hH : 0 < H) : Continuous (geom A H) :=
  (Real.continuous_const_rpow (show 0 < (A : ℝ) from hA).ne').mul
    ((Real.continuous_const_rpow (show 0 < (H : ℝ) from hH).ne').comp
      (continuous_const.sub continuous_id))

private theorem pick_left {a : ℝ} {P : ℝ → Prop} (h : ∀ᶠ z in 𝓝 a, P z) : ∃ z < a, P z := by
  obtain ⟨l, u, ⟨hl, hu⟩, hi⟩ := h.exists_Ioo_subset
  obtain ⟨z, hlz, hza⟩ := exists_between hl
  exact ⟨z, hza, hi ⟨hlz, hza.trans hu⟩⟩

private theorem pick_order {P : ℝ → Prop} (hp : ∀ᶠ z in 𝓝 (1 : ℝ), P z) :
    ∃ t : Ioo (0 : ℝ) 1, 1/2 < (t : ℝ) ∧ P t := by
  obtain ⟨z, hz, hhalf, h⟩ := pick_left ((eventually_gt_nhds (by norm_num : (1:ℝ)/2 < 1)).and hp)
  exact ⟨⟨z, by constructor <;> linarith⟩, hhalf, h⟩

-- At the critical boundary it is the strict inequality exp(d) > 1+d for d<0
-- that provides the lower barrier, not a contraction with Lipschitz constant less than one.
private theorem subcritical_barrier {A H : ℝ≥0} (hA : 0 < A) (hH : 0 < H) (hc : A ≤ 1)
    (x : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : Ioo (0 : ℝ) 1 in comap Subtype.val (𝓝 1), ∀ n, 1 - ε < hellinger 0 A 0 H t n x := by
  have hd0 : Tendsto (fun d : ℝ => exp (d * x)) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (continuous_exp.comp (continuous_id.mul_const (x : ℝ))).tendsto 0
  obtain ⟨d, hd, hde⟩ := pick_left (hd0.eventually_const_lt (by linarith : 1-ε < 1))
  have hv : d < (A : ℝ) * exp d - A := by
    have h₁ := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hd.ne) (show 0 < (A : ℝ) from hA)
    nlinarith [mul_nonneg (show 0 ≤ 1 - (A : ℝ) from sub_nonneg.mpr hc) (neg_nonneg.mpr hd.le)]
  have hF : Continuous (fun z : ℝ => geom A H z * exp d - arith A H z) :=
    ((geom_cont hA hH).mul_const _).sub (by unfold arith; fun_prop)
  have hF1 : d < geom A H 1 * exp d - arith A H 1 := by simpa [geom, arith] using hv
  apply eventually_comap.mpr
  filter_upwards [(hF.tendsto 1).eventually_const_lt hF1] with z hi
  rintro t rfl n
  have hinv (m : ℕ) : d ≤ slope (geom A H t) (arith A H t) m := by
    induction m with
    | zero => exact hd.le
    | succ m ih =>
      exact hi.le.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ih)
        (mul_nonneg (rpow_nonneg A.coe_nonneg _) (rpow_nonneg H.coe_nonneg _))) _)
  rw [hellinger_noImmigration]
  exact hde.trans_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hinv n) (Nat.cast_nonneg x)))

/-- **The near-order-one Hellinger limit is uniform in the horizon.**
The offspring means `βA,βH` are positive, `βA ≤ 1`, immigration is zero, and the initial
population is any nonnegative integer. As `t` approaches one through `(0,1)`, the infimum
of the finite-path integrals over all horizons tends to one.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, §3.4 (CEa) and Corollary 3.6(b);
the uniform bound follows here from equation (20). -/
theorem tendsto_iInf_hellinger_noImmigration {βA βH : ℝ≥0} (hA : 0 < βA) (hH : 0 < βH)
    (hc : βA ≤ 1) (x : ℕ) : Tendsto (fun t : Ioo (0 : ℝ) 1 => ⨅ n, hellinger 0 βA 0 βH t n x)
      (comap Subtype.val (𝓝 1)) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨s, hrs, hs⟩ := exists_between hr
    filter_upwards [subcritical_barrier hA hH hc x (sub_pos.mpr hs)] with t ht
    exact hrs.trans_le (le_ciInf fun n => by have := ht n; linarith)
  · intro r hr
    refine .of_forall fun t => lt_of_le_of_lt ?_ hr
    have hbd : BddBelow (Set.range (fun n => hellinger 0 βA 0 βH t n x)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      change 0 ≤ hellinger 0 βA 0 βH t n x
      rw [hellinger_noImmigration]
      exact exp_nonneg _
    simpa only [hellinger_noImmigration, slope, zero_mul, exp_zero] using ciInf_le hbd 0

/-- **Directional contiguity without immigration at or below criticality.**
Both offspring means `βA,βH` are positive, `βA ≤ 1`, and there is no immigration.
For any initial count and sequence of events, convergence of their hypothesis probabilities to
zero implies convergence of their alternative probabilities to zero. No bound on `βH` is needed.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, §3.4 (CEa) and Corollary 3.6(b);
the inclusion of equal means and zero initial count is derived here. -/
theorem contiguous_noImmigration {βA βH : ℝ≥0} (hA : 0 < βA) (hH : 0 < βH) (hc : βA ≤ 1)
    (x : ℕ) (E : (n : ℕ) → Set (Fin n → ℕ))
    (hE : Tendsto (fun n => eventProb 0 βH x (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => eventProb 0 βA x (E n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => .of_forall fun n => hb.trans_le (event_nonneg ..), fun ε hε => ?_⟩
  obtain ⟨t, ht, hb⟩ := pick_order
    (eventually_comap.mp (subcritical_barrier hA hH hc x (show 0 < ε / 8 by positivity)))
  have hbar := hb t rfl
  let C := (1-(t : ℝ)) * exp (log 2 * t / (1-(t : ℝ)))
  have hC : Tendsto (fun n => C * eventProb 0 βH x (E n)) atTop (𝓝 0) := by
    simpa using hE.const_mul C
  filter_upwards [hC.eventually_lt_const (show 0 < ε/8 by positivity)] with n hn
  have h := event_defect βA βH x n (E n) t
  change _ ≤ 1 - _ + C * _ at h
  by_contra! hge
  have := mul_le_mul_of_nonneg_left hge (show 0 ≤ (t : ℝ)/2 by have := t.2.1; positivity)
  nlinarith [hbar n, mul_lt_mul_of_pos_right ht hε]

-- Above a fixed negative barrier d, the slope loses at least b-q in each step when q exp d ≥ 1.
private theorem eventually_slope_le {q b d : ℝ} (hq : 0 ≤ q) (hqb : q < b) (hdq : 1 ≤ q * exp d) :
    ∀ᶠ n in atTop, slope q b n ≤ d := by
  let a := slope q b
  have ha : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero => simpa [a, slope] using sub_nonpos.mpr hqb.le
    | succ n ih => exact sub_le_sub_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ih) hq) b
  suffices ∃ N, a N ≤ d by
    obtain ⟨N, hN⟩ := this
    exact (eventually_ge_atTop N).mono fun n hn => (ha hn).trans hN
  by_contra! h
  have dec (n : ℕ) : a (n + 1) ≤ a n + (q-b) := by
    have hn : a n ≤ 0 := ha (Nat.zero_le n)
    have hx : 1 ≤ q * exp (a n) := hdq.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h n).le) hq)
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-a n)) (exp_nonneg (a n))
    rw [← exp_add, neg_add_cancel, exp_zero] at hh
    change q * exp (a n) - b ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hh hq,
      mul_nonneg (sub_nonneg.mpr hx) (neg_nonneg.mpr hn)]
  have bound (n : ℕ) : a n ≤ n * (q - b) := by
    induction n with
    | zero => simp [a, slope]
    | succ n ih => rw [Nat.cast_succ]; linarith [dec n]
  obtain ⟨N, hN⟩ := exists_nat_gt ((-d) / (b - q))
  have hn := (div_lt_iff₀ (sub_pos.mpr hqb)).mp hN
  nlinarith [h N, bound N]

/-- **Failure of directional contiguity in the supercritical no-immigration case.**
The alternative offspring mean satisfies `1 < βA`, the hypothesis offspring mean `βH` is
positive and distinct from `βA`, immigration is zero, and the initial count is positive.
There are events along the full sequence of horizons whose hypothesis probabilities tend to
zero but whose alternative probabilities do not tend to zero. Together with the common-atom
obstruction this gives neither contiguity nor entire separation, even when both means exceed one.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, §3.4 (CEa) and Corollary 3.6(c). -/
theorem not_contiguous_noImmigration {βA βH : ℝ≥0} (hs : 1 < βA) (hH : 0 < βH)
    (hne : βA ≠ βH) {x : ℕ} (hx : 0 < x) :
    ∃ E : (n : ℕ) → Set (Fin n → ℕ), Tendsto (fun n => eventProb 0 βH x (E n)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n => eventProb 0 βA x (E n)) atTop (𝓝 0) := by
  classical
  have hA : 0 < βA := zero_lt_one.trans hs
  have hD : Continuous (fun d : ℝ => (βA : ℝ) * exp d) := continuous_exp.const_mul _
  have hD0 : 1 < (βA : ℝ) * exp 0 := by simpa using (show (1 : ℝ) < βA from hs)
  obtain ⟨d, hd, hβd⟩ := pick_left ((hD.tendsto 0).eventually_const_lt hD0)
  let c := exp (d * x)
  have hc : c < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hd (by exact_mod_cast hx))
  let δ := (1-c)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  -- Fix a likelihood threshold first. An order sufficiently near one makes its weight near one;
  -- at that fixed order the slope eventually crosses d, uniformly separating the tail from zero.
  have cutoff (k : ℕ) : ∃ N, ∀ n ≥ N, δ ≤ eventProb 0 βA x (threshold 0 βA 0 βH x n k) := by
    have hG := ((geom_cont hA hH).mul_const (exp d)).tendsto 1
    have hG1 : 1 < geom βA βH 1 * exp d := by simpa [geom] using hβd
    have hT : Continuous (fun z : ℝ => exp (-(k : ℝ) * (1-z)) * (1-δ)) := by fun_prop
    have hT1 : c < exp (-(k : ℝ) * (1-1)) * (1-δ) := by simp; dsimp [δ]; linarith
    obtain ⟨t, _, htG, htT⟩ := pick_order
      ((hG.eventually_const_lt hG1).and ((hT.tendsto 1).eventually_const_lt hT1))
    have hlt : geom βA βH t < arith βA βH t :=
      (geom_mean_lt_arith_mean2_weighted_iff_of_pos t.2.1 (sub_pos.mpr t.2.2)
        βA.coe_nonneg βH.coe_nonneg (by ring)).2 (by exact_mod_cast hne)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_slope_le
      (q := geom βA βH t) (b := arith βA βH t) (d := d)
      (mul_nonneg (rpow_nonneg βA.coe_nonneg _) (rpow_nonneg βH.coe_nonneg _)) hlt htG.le)
    refine ⟨N, fun n hn => ?_⟩
    have hHn : hellinger 0 βA 0 βH t n x ≤ c := by
      rw [hellinger_noImmigration]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hN n hn) (Nat.cast_nonneg x))
    have htest := (threshold_errors 0 βA 0 βH x n k t).2
    rw [event_compl] at htest
    by_contra! he
    exact (not_lt_of_ge (htest.trans hHn)) (htT.trans
      (mul_lt_mul_of_pos_left (sub_lt_sub_left he 1) (exp_pos _)))
  choose N hN using cutoff
  let K (n : ℕ) := Nat.findGreatest (fun k => N k ≤ n) n
  have hK : Tendsto K atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop (max k (N k))).mono fun n hn => Nat.le_findGreatest
      ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  let E := fun n => threshold 0 βA 0 βH x n (K n)
  have hsmall : Tendsto (fun n => exp (-(K n : ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hK)
  refine ⟨E, squeeze_zero (fun _ => event_nonneg ..) (fun n => ?_) hsmall, ?_⟩
  · exact (threshold_errors 0 βA 0 βH x n (K n) ⟨1/2, by constructor <;> norm_num⟩).1
  · intro hz
    obtain ⟨n, hsmall', hn⟩ := ((hz.eventually_lt_const hδ).and (eventually_ge_atTop (N 0))).exists
    have hk := Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn
    exact hsmall'.not_ge (hN (K n) n hk)

end PoissonGaltonWatson
