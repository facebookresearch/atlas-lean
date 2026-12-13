/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Combinatorics.Words.RelativePositionFrequency
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean positions in binary words

The letter frequencies are complementary. Thus their upper and lower limits have to be
paired in opposite orders, while a convergent difference translates the upper limits of
the position sequences together, and likewise their lower limits. At relative slope zero
a direct prefix count places the two positions on opposite sides of twice the index, up
to the endpoint correction for positions numbered from zero.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 34,
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=17>.
-/

namespace MetaMathlibExt
namespace PositionMeans
open Filter Topology

private noncomputable abbrev pos (w : ℕ → Bool) (b : Bool) (n : ℕ) : ℝ :=
  letterPosition w b n / (n : ℝ)
private noncomputable abbrev freq (w : ℕ → Bool) (b : Bool) (n : ℕ) : ℝ :=
  letterCount w b n / (n : ℝ)
private noncomputable abbrev rel (w : ℕ → Bool) (n : ℕ) : ℝ := relativePosition w n / (n : ℝ)
private abbrev EL (f : ℕ → ℝ) (x : EReal) := Tendsto (fun n => (f n : EReal)) atTop (𝓝 x)
private abbrev Up (f : ℕ → ℝ) := IsBoundedUnder (· ≤ ·) atTop f
private abbrev Down (f : ℕ → ℝ) := IsBoundedUnder (· ≥ ·) atTop f

private lemma difference (w : ℕ → Bool) (n : ℕ) : rel w n = pos w false n - pos w true n := by
  simp [rel, pos, relativePosition_eq_sub, sub_div]

private lemma complement (w : ℕ → Bool) (b : Bool) :
    freq w (!b) =ᶠ[atTop] fun n => 1 - freq w b n := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have sum : (letterCount w true n : ℝ) + letterCount w false n = n := by
    exact_mod_cast letterCount_true_add_false w n
  cases b <;> simp only [freq, Bool.not_false, Bool.not_true] <;> field_simp <;> linarith

private lemma frequency_bounds (w : ℕ → Bool) (b : Bool) : Down (freq w b) ∧ Up (freq w b) := by
  refine ⟨isBoundedUnder_of_eventually_ge (a := 0)
      (.of_forall fun n => by dsimp [freq]; positivity),
    isBoundedUnder_of_eventually_le (a := 1) (.of_forall fun n => ?_)⟩
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast (letterCount_eq_count w b n ▸ Nat.count_le _ : letterCount w b n ≤ n)

-- A prefix of length 2n−1 contains at least n copies of one letter and fewer than n
-- copies of the other. In particular there cannot be two coincident infinite limits.
private lemma straddle {w : ℕ → Bool} (hw : BothLettersInfinite w) {n : ℕ} (hn : 0 < n) :
    min (pos w false n) (pos w true n) ≤ 2 ∧
    2 - 1 / (n : ℝ) ≤ max (pos w false n) (pos w true n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let m := 2 * j + 1
  have cnt := letterCount_true_add_false w m
  have iff' (b) : letterPosition w b (j + 1) < m ↔ j < letterCount w b m := by
    rw [letterPosition_succ, letterCount_eq_count]
    exact (Nat.lt_nth_iff_count_lt ((bothLettersInfinite_iff.mp hw) b)).symm
  have lt : letterPosition w false (j + 1) < m ∨ letterPosition w true (j + 1) < m := by
    rw [iff', iff']; dsimp [m] at *; omega
  have ge : m ≤ letterPosition w false (j + 1) ∨ m ≤ letterPosition w true (j + 1) := by
    by_contra! bad; obtain ⟨x, y⟩ := bad; have := (iff' _).mp x
    have := (iff' _).mp y; dsimp [m] at *; omega
  have lo (b) (l : letterPosition w b (j + 1) < m) : pos w b (j + 1) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr; push_cast; dsimp [m] at l
    exact_mod_cast (by omega : letterPosition w b (j + 1) ≤ 2 * (j + 1))
  have hi (b) (l : m ≤ letterPosition w b (j + 1)) :
      2 - 1 / ((j + 1 : ℕ) : ℝ) ≤ pos w b (j + 1) := by
    dsimp only [pos]; rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    have le : ((2 * j + 1 : ℕ) : ℝ) ≤ letterPosition w b (j + 1) := by exact_mod_cast l
    push_cast at *; linarith
  exact ⟨min_le_iff.mpr (lt.imp (lo _) (lo _)), le_max_iff.mpr (ge.imp (hi _) (hi _))⟩

private lemma baseline {w : ℕ → Bool} (hw : BothLettersInfinite w) (b : Bool) :
    ∀ᶠ n : ℕ in atTop, 1 - 1 / (n : ℝ) ≤ pos w b n := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have le := Nat.le_nth (p := fun i => w i = b) (n := j)
    (fun fin => ((bothLettersInfinite_iff.mp hw b) fin).elim)
  dsimp only [pos]; rw [letterPosition_succ, le_div_iff₀ (by positivity), sub_mul, one_mul,
    div_mul_cancel₀ _ (by positivity)]
  push_cast; linarith [show (j : ℝ) ≤ Nat.nth (fun i => w i = b) j by exact_mod_cast le]

private lemma finite_bounds {w : ℕ → Bool} (hw : BothLettersInfinite w) {x : ℝ}
    (h : Tendsto (rel w) atTop (𝓝 x)) (b : Bool) : Down (pos w b) ∧ Up (pos w b) := by
  refine ⟨isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun n => by dsimp [pos]; positivity),
    isBoundedUnder_of_eventually_le (a := 2 + |x| + 1) ?_⟩
  filter_upwards [eventually_gt_atTop 0, h.abs.eventually_le_const (by linarith : |x| < |x| + 1)]
      with n hn hb
  obtain ⟨lo, _⟩ := straddle hw hn
  have d := difference w n; rw [abs_le] at hb
  cases b <;> rcases min_le_iff.mp lo with l | l <;> linarith [abs_nonneg x]

private lemma positive_half {w : ℕ → Bool} (hw : BothLettersInfinite w) (b : Bool) :
    ∀ᶠ n in atTop, 1 / 2 ≤ pos w b n := by
  filter_upwards [baseline hw b, eventually_ge_atTop 2] with n hb hn
  have h : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  linarith

private lemma extremes {w : ℕ → Bool} (hw : BothLettersInfinite w) (b : Bool) (ub : Up (pos w b)) :
    (limsup (pos w b) atTop)⁻¹ = liminf (freq w b) atTop ∧
    (liminf (pos w b) atTop)⁻¹ = limsup (freq w b) atTop := by
  let F (x : ℝ) := (max (1 / 2) x)⁻¹
  have anti : Antitone F := fun x y h => inv_anti₀
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (max_le_max_left _ h)
  have cont : Continuous F := (continuous_const.max continuous_id).inv₀ fun x =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have ev := positive_half hw b
  have lb : Down (pos w b) := isBoundedUnder_of_eventually_ge ev
  have lo := le_liminf_of_le ub.isCobounded_flip ev
  have hi := lo.trans (liminf_le_limsup ub lb)
  have eqn : F ∘ pos w b =ᶠ[atTop] fun n => (n : ℝ) / letterPosition w b n := by
    filter_upwards [ev] with n hn; change (max (1 / 2) (pos w b n))⁻¹ = _
    rw [max_eq_right hn]; exact inv_div ..
  obtain ⟨s, i⟩ := limsup_liminf_letterCount_div hw b
  have a := anti.map_limsup_of_continuousAt (pos w b) cont.continuousAt ub lb.isCobounded_flip
  have c := anti.map_liminf_of_continuousAt (pos w b) cont.continuousAt ub.isCobounded_flip lb
  exact ⟨(show _ = F _ by simp only [F, max_eq_right hi]).trans
      (a.trans ((liminf_congr eqn).trans i.symm)),
    (show _ = F _ by simp only [F, max_eq_right lo]).trans
      (c.trans ((limsup_congr eqn).trans s.symm))⟩

private lemma cross {w : ℕ → Bool} (hw : BothLettersInfinite w) (b : Bool)
    (ub : Up (pos w b)) (uc : Up (pos w (!b))) :
    (limsup (pos w b) atTop)⁻¹ + (liminf (pos w (!b)) atTop)⁻¹ = 1 := by
  rw [(extremes hw b ub).1, (extremes hw (!b) uc).2, limsup_congr (complement w b)]
  have anti : Antitone (fun x : ℝ => 1 - x) := fun _ _ h => sub_le_sub_left h _
  have bd := frequency_bounds w b
  have eq := anti.map_liminf_of_continuousAt (freq w b)
    (continuous_const.sub continuous_id).continuousAt bd.2.isCobounded_flip bd.1
  change _ + limsup ((fun x : ℝ => 1 - x) ∘ freq w b) atTop = 1
  rw [← eq]; simp

private lemma shift {u v : ℕ → ℝ} {x : ℝ} (h : Tendsto u atTop (𝓝 x)) (lo : Down v) (hi : Up v) :
    limsup (v + u) atTop = limsup v atTop + x ∧ liminf (v + u) atTop = liminf v atTop + x := by
  have upper := limsup_add_le lo hi h.isCoboundedUnder_le h.isBoundedUnder_le
  have lower := le_limsup_add hi lo.isCobounded_flip h.isBoundedUnder_le h.isBoundedUnder_ge
  have low := le_liminf_add lo hi h.isBoundedUnder_ge h.isCoboundedUnder_ge
  have up := liminf_add_le h.isBoundedUnder_ge h.isBoundedUnder_le lo hi.isCobounded_flip
  rw [add_comm u v] at up
  rw [h.limsup_eq] at upper up; rw [h.liminf_eq] at lower low; constructor <;> linarith

private lemma floor_limit {w : ℕ → Bool} (hw : BothLettersInfinite w) {b : Bool} {v : ℝ}
    (hv : Tendsto (pos w b) atTop (𝓝 v)) : 1 ≤ v := by
  have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using le_of_tendsto_of_tendsto ht hv (baseline hw b)

private lemma zero_slope {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h : Tendsto (rel w) atTop (𝓝 0)) (b : Bool) : Tendsto (pos w b) atTop (𝓝 2) := by
  have hi : Tendsto (fun n => 2 + |rel w n|) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds (x := (2 : ℝ)) |>.add h.abs
  have lo : Tendsto (fun n : ℕ => 2 - 1 / (n : ℝ) - |rel w n|) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ)) |>.sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).sub h.abs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rcases le_max_iff.mp (straddle hw hn).2 with h₁ | h₂ <;> cases b <;>
      linarith [difference w n, le_abs_self (rel w n), neg_le_abs (rel w n), abs_nonneg (rel w n)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rcases min_le_iff.mp (straddle hw hn).1 with h₁ | h₂ <;> cases b <;>
      linarith [difference w n, le_abs_self (rel w n), neg_le_abs (rel w n), abs_nonneg (rel w n)]

-- Translation by a convergent difference pairs like extrema. Complementarity of the
-- frequencies pairs opposite extrema. Together the identities force oscillation to vanish.
private lemma finite_slope {w : ℕ → Bool} (hw : BothLettersInfinite w) (x : ℝ)
    (hx : Tendsto (rel w) atTop (𝓝 x)) :
    Tendsto (pos w false) atTop (𝓝 ((2 + x + Real.sqrt (4 + x ^ 2)) / 2)) ∧
    Tendsto (pos w true) atTop (𝓝 ((2 - x + Real.sqrt (4 + x ^ 2)) / 2)) := by
  by_cases x0 : x = 0
  · subst x; norm_num; exact ⟨zero_slope hw hx false, zero_slope hw hx true⟩
  let P := pos w false; let Q := pos w true
  have bp := finite_bounds hw hx false; have bq := finite_bounds hw hx true
  have diff : Q + rel w = P := by funext n; dsimp [Q, P]; rw [difference]; ring
  obtain ⟨upper, lower⟩ := shift hx bq.1 bq.2; rw [diff] at upper lower
  let S := limsup Q atTop; let I := liminf Q atTop
  have cl := cross hw false bp.2 bq.2; have cr := cross hw true bq.2 bp.2
  change (limsup P atTop)⁻¹ + I⁻¹ = 1 at cl
  change S⁻¹ + (liminf P atTop)⁻¹ = 1 at cr
  have pos' (b) : 0 < liminf (pos w b) atTop := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (le_liminf_of_le (finite_bounds hw hx b).2.isCobounded_flip (positive_half hw b))
  have posS (b) := (pos' b).trans_le
    (liminf_le_limsup (finite_bounds hw hx b).2 (finite_bounds hw hx b).1)
  have ps : 0 < S := posS true; have pi : 0 < I := pos' true
  have psx : 0 < S + x := upper ▸ posS false
  have pix : 0 < I + x := lower ▸ pos' false
  rw [upper] at cl; rw [lower] at cr
  change (S + x)⁻¹ + I⁻¹ = 1 at cl; change S⁻¹ + (I + x)⁻¹ = 1 at cr
  field_simp [ps.ne', pi.ne', psx.ne', pix.ne'] at cl cr
  have prod : x * (S - I) = 0 := by linarith
  have si := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left x0)
  have qlim : Tendsto Q atTop (𝓝 I) := tendsto_of_le_liminf_of_limsup_le le_rfl si.le bq.2 bq.1
  have plim : Tendsto P atTop (𝓝 (I + x)) := diff ▸ qlim.add hx
  have q1 := floor_limit hw qlim; have p1 := floor_limit hw plim
  rw [si] at cl
  have square : (2 * I + x - 2) ^ 2 = 4 + x ^ 2 := by nlinarith
  have root : Real.sqrt (4 + x ^ 2) = 2 * I + x - 2 := by
    rw [← square, Real.sqrt_sq (by linarith)]
  rw [root, show (2 + x + (2 * I + x - 2)) / 2 = I + x by ring,
    show (2 - x + (2 * I + x - 2)) / 2 = I by ring]
  exact ⟨plim, qlim⟩

private lemma one_of_zero {w : ℕ → Bool} (hw : BothLettersInfinite w) (b : Bool)
    (h : Tendsto (pos w b) atTop atTop) : Tendsto (pos w (!b)) atTop (𝓝 1) := by
  have f := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw b).2.mpr h
  have c : Tendsto (freq w (!b)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub f).congr' (complement w b).symm
  simpa using ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw (!b)).1 1
    zero_lt_one le_rfl).mp c

private lemma from_infinite {w : ℕ → Bool} (hw : BothLettersInfinite w) :
    (EL (rel w) ⊤ → EL (pos w false) ⊤ ∧ EL (pos w true) 1) ∧
    (EL (rel w) ⊥ → EL (pos w false) 1 ∧ EL (pos w true) ⊤) := by
  constructor
  · intro h
    have p : Tendsto (pos w false) atTop atTop := tendsto_atTop_mono (fun n => by
      rw [difference]; exact sub_le_self _ (by dsimp [pos]; positivity))
      (EReal.tendsto_coe_nhds_top_iff.mp h)
    exact ⟨EReal.tendsto_coe_nhds_top_iff.mpr p, EReal.tendsto_coe.mpr (one_of_zero hw false p)⟩
  · intro h
    have t := tendsto_neg_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.mp h)
    have q : Tendsto (pos w true) atTop atTop := tendsto_atTop_mono (fun n => by
      dsimp only [Function.comp_apply]; rw [difference, neg_sub]
      exact sub_le_self _ (by dsimp [pos]; positivity)) t
    exact ⟨EReal.tendsto_coe.mpr (one_of_zero hw true q), EReal.tendsto_coe_nhds_top_iff.mpr q⟩

private lemma freq_of_pos {w : ℕ → Bool} (hw : BothLettersInfinite w) (b : Bool) {y : EReal}
    (h : EL (pos w b) y) : ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ Tendsto (freq w b) atTop (𝓝 d) := by
  induction y using EReal.rec with
  | bot =>
    obtain ⟨n, hn⟩ := ((EReal.tendsto_coe_nhds_bot_iff.mp h).eventually
      (eventually_lt_atBot (0 : ℝ))).exists
    exact (hn.not_ge (by dsimp [pos]; positivity)).elim
  | top => exact ⟨0, le_rfl, zero_le_one,
      (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw b).2.mpr
        (EReal.tendsto_coe_nhds_top_iff.mp h)⟩
  | coe y =>
    have t := EReal.tendsto_coe.mp h; have hy := floor_limit hw t
    have yp : 0 < y := by linarith
    refine ⟨1 / y, (one_div_pos.mpr yp).le, (div_le_one yp).mpr hy, ?_⟩
    apply ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw b).1 _ (one_div_pos.mpr yp)
      ((div_le_one yp).mpr hy)).mpr
    simpa using t

private lemma all_of_freq {w : ℕ → Bool} (hw : BothLettersInfinite w) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (h : Tendsto (freq w false) atTop (𝓝 d)) :
    ∃ p q x : EReal, EL (pos w false) p ∧ EL (pos w true) q ∧ EL (rel w) x ∧ p⁻¹ + q⁻¹ = 1 := by
  have c : Tendsto (freq w true) atTop (𝓝 (1 - d)) :=
    (tendsto_const_nhds.sub h).congr' (complement w false).symm
  have deq : rel w = pos w false - pos w true := funext (difference w)
  rcases hd.eq_or_lt with rfl | hpos
  · have p := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).2.mp h
    have q : Tendsto (pos w true) atTop (𝓝 1) := one_of_zero hw false p
    refine ⟨⊤, 1, ⊤, EReal.tendsto_coe_nhds_top_iff.mpr p, EReal.tendsto_coe.mpr q, ?_, by simp⟩
    apply EReal.tendsto_coe_nhds_top_iff.mpr; rw [deq]; exact p.atTop_add q.neg
  rcases hd'.lt_or_eq with hlt | rfl
  · have qa := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).1 (1 - d)
      (by linarith) (by linarith) |>.mp c
    have pb := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).1
      d hpos hd' |>.mp h
    refine ⟨(↑(1 / d : ℝ) : EReal), ↑(1 / (1 - d) : ℝ), ↑(1 / d - 1 / (1 - d) : ℝ),
      EReal.tendsto_coe.mpr pb, EReal.tendsto_coe.mpr qa,
      EReal.tendsto_coe.mpr (deq ▸ pb.sub qa), ?_⟩
    rw [← EReal.coe_inv, ← EReal.coe_inv, ← EReal.coe_add, ← EReal.coe_one]; congr 1; simp
  · have q := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).2.mp
      (by simpa using c)
    have p : Tendsto (pos w false) atTop (𝓝 1) := one_of_zero hw true q
    refine ⟨1, ⊤, ⊥, EReal.tendsto_coe.mpr p, EReal.tendsto_coe_nhds_top_iff.mpr q, ?_, by simp⟩
    have t := tendsto_neg_atTop_atBot.comp q
    apply EReal.tendsto_coe_nhds_bot_iff.mpr
    exact (t.atBot_add p).congr (fun n => by
      dsimp only [Function.comp_apply]; rw [difference]; ring)

end PositionMeans
open PositionMeans

open Filter Topology in
/-- **Mean values of the position functions.** Let $w$ be an infinite word over $\{a, b\}$ in
which both letters occur infinitely often, with letter position functions $p_a$, $p_b$ and
relative position function $r$, and consider the sequences $r(n)/n$, $p_b(n)/n$ and $p_a(n)/n$
in the extended reals $[-\infty, \infty]$. If one of the three sequences converges, then so do
the other two. If $p_b(n)/n \to p$ and $p_a(n)/n \to q$, then $1/p + 1/q = 1$, where
$1/\infty = 0$. If $r(n)/n \to x$ with $x$ real, then
$p_b(n)/n \to (2 + x + \sqrt{4 + x^2})/2$ and $p_a(n)/n \to (2 - x + \sqrt{4 + x^2})/2$. If
$r(n)/n \to \infty$, then $p_b(n)/n \to \infty$ and $p_a(n)/n \to 1$; if $r(n)/n \to -\infty$,
then $p_b(n)/n \to 1$ and $p_a(n)/n \to \infty$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 34
(`jis-2025-25.1.5-thm-34`). -/
public theorem relativePosition_letterPosition_mean_values {w : ℕ → Bool}
    (hw : BothLettersInfinite w) :
    let R := fun n : ℕ => (((relativePosition w n : ℝ) / n : ℝ) : EReal)
    let P := fun n : ℕ => (((letterPosition w false n : ℝ) / n : ℝ) : EReal)
    let Q := fun n : ℕ => (((letterPosition w true n : ℝ) / n : ℝ) : EReal)
    ((∃ x, Tendsto R atTop (𝓝 x)) ↔ ∃ y, Tendsto P atTop (𝓝 y)) ∧
      ((∃ x, Tendsto R atTop (𝓝 x)) ↔ ∃ z, Tendsto Q atTop (𝓝 z)) ∧
      (∀ y z, Tendsto P atTop (𝓝 y) → Tendsto Q atTop (𝓝 z) → y⁻¹ + z⁻¹ = 1) ∧
      (∀ x : ℝ, Tendsto R atTop (𝓝 x) →
        Tendsto P atTop (𝓝 (((2 + x + Real.sqrt (4 + x ^ 2)) / 2 : ℝ) : EReal)) ∧
          Tendsto Q atTop (𝓝 (((2 - x + Real.sqrt (4 + x ^ 2)) / 2 : ℝ) : EReal))) ∧
      (Tendsto R atTop (𝓝 ⊤) → Tendsto P atTop (𝓝 ⊤) ∧ Tendsto Q atTop (𝓝 1)) ∧
      (Tendsto R atTop (𝓝 ⊥) → Tendsto P atTop (𝓝 1) ∧ Tendsto Q atTop (𝓝 ⊤)) := by
  dsimp only
  change ((∃ x, EL (rel w) x) ↔ ∃ y, EL (pos w false) y) ∧
    ((∃ x, EL (rel w) x) ↔ ∃ z, EL (pos w true) z) ∧ _
  have both {x : EReal} (h : EL (rel w) x) :
      (∃ p, EL (pos w false) p) ∧ ∃ q, EL (pos w true) q := by
    induction x using EReal.rec with
    | bot => obtain ⟨p, q⟩ := (from_infinite hw).2 h; exact ⟨⟨_, p⟩, _, q⟩
    | top => obtain ⟨p, q⟩ := (from_infinite hw).1 h; exact ⟨⟨_, p⟩, _, q⟩
    | coe x =>
      obtain ⟨p, q⟩ := finite_slope hw x (EReal.tendsto_coe.mp h)
      exact ⟨⟨_, EReal.tendsto_coe.mpr p⟩, _, EReal.tendsto_coe.mpr q⟩
  have fromP {p : EReal} (h : EL (pos w false) p) :
      ∃ u v x : EReal, EL (pos w false) u ∧ EL (pos w true) v ∧ EL (rel w) x ∧ u⁻¹ + v⁻¹ = 1 := by
    obtain ⟨d, d0, d1, lim⟩ := freq_of_pos hw false h
    exact all_of_freq hw d0 d1 lim
  refine ⟨⟨fun ⟨_, h⟩ => (both h).1, ?_⟩, ⟨fun ⟨_, h⟩ => (both h).2, ?_⟩, ?_, ?_, from_infinite hw⟩
  · rintro ⟨p, h⟩; obtain ⟨_, _, x, _, _, hx, _⟩ := fromP h; exact ⟨x, hx⟩
  · rintro ⟨q, h⟩; obtain ⟨d, d0, d1, lim⟩ := freq_of_pos hw true h
    have f : Tendsto (freq w false) atTop (𝓝 (1 - d)) :=
      (tendsto_const_nhds.sub lim).congr' (complement w true).symm
    obtain ⟨_, _, x, _, _, hx, _⟩ := all_of_freq hw (sub_nonneg.mpr d1) (by linarith) f
    exact ⟨x, hx⟩
  · intro y z p q; obtain ⟨u, v, _, hu, hv, _, one⟩ := fromP p
    simpa only [tendsto_nhds_unique hu p, tendsto_nhds_unique hv q] using one
  · intro x h; obtain ⟨p, q⟩ := finite_slope hw x (EReal.tendsto_coe.mp h)
    exact ⟨EReal.tendsto_coe.mpr p, EReal.tendsto_coe.mpr q⟩

end MetaMathlibExt
