/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Binary two-expert regret with independent geometric stopping

A round is played before the stopping coin is tossed. The results concern a recurrence on the
loss gap and a relative history, in which equal binary losses are one outcome: they change
neither the loss difference nor regret. A forecaster seeing full labelled histories could tell
`(0,0)` from `(1,1)`; no theorem here relates the recurrence to expected external regret on such
histories. The larger cumulative-loss expert is designated first, breaking a tie by a fixed
order. Regret is against the better single expert in hindsight.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.StoppedExpertRegret

open Filter
open scoped Topology

/-- **Relative binary loss outcome.** For two experts with cumulative losses ordered just
before a round, record whether only the larger-loss expert incurs loss one, only the other
expert does, or both receive the same binary loss. At a tied score, use a fixed designation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.5 and Exercise 18.6, p. 332, consider two-expert losses
and geometric stopping. The relative-outcome representation used here is defined here. -/
inductive Outcome where
  | higher | lower | equal

open Outcome

/-- **Gap after the lower-loss expert incurs a unit loss.** A positive gap drops by one;
from a tie it becomes one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 18.6, p. 332, asks for the geometrically stopped
two-expert game. This relative-state update is defined here. -/
def down : ℕ → ℕ | 0 => 1 | m + 1 => m
/-- **Regret increment when only the lower-loss expert is charged.** If the forecaster assigns
mass $p$ to the designated higher-loss expert, its expected loss in the round is $1-p$. The
best cumulative loss increases by one if the old gap was positive, and by zero at a tie.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 18.6, p. 332, asks about regret against the best
fixed expert. This binary loss increment is defined here. -/
def gain : ℕ → ℝ → ℝ | 0, p => 1 - p | _ + 1, p => -p

/-- **Capped regret recurrence.** Let $b$ be a real number (the continuation probability) and
let $P$ give, for each relative history $h$ (newest outcome first) and gap $m$, the
probability assigned to the designated higher-loss expert. The value at cap $0$ is $0$. At cap
$n+1$, put $u=P(h,m)+b\,U$ and $v=$ `gain m (P h m)` $+\,b\,W$, where $U$ is the value at cap
$n$ after `higher` with gap $m+1$ and $W$ the value at cap $n$ after `lower` with gap
`down m`. If `fair` is true the value is $(u+v)/2$; otherwise it is the maximum of $u$, $v$
and $b$ times the value at cap $n$ after `equal` with gap $m$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.5.4, pp. 327–328, and Exercise 18.6, p. 332, ask for
the two-expert minimax strategies and regret at a geometric horizon. The capped recurrence
and the after-round stopping convention are specified here. -/
def capped (fair : Bool) (b : ℝ) (P : List Outcome → ℕ → ℝ) : ℕ → List Outcome → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, h, m =>
    let u := P h m + b * capped fair b P n (higher :: h) (m + 1)
    let v := gain m (P h m) + b * capped fair b P n (lower :: h) (down m)
    if fair then (u + v) / 2 else max u (max v (b * capped fair b P n (equal :: h) m))

/-- **One-step recurrence agrees with ordinary best-expert regret.** Suppose the two cumulative
binary loss counts are $a≤z$, and the forecaster uses the expert at $z$ with probability $p$.
Charging that expert adds $p$ to regret and increases the gap by one. Charging only its rival
changes the gap to the one-step lower-loss update and subtracts $p$ from regret when $a<z$,
but adds $1-p$ when the experts had tied. Charging both changes neither regret nor the gap.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.5.4, pp. 327–328, measures regret relative to the best
fixed expert. This one-step binary loss and gap calculation for Exercise 18.6 is proved here. -/
theorem binary_increments (a z : ℕ) (hz : a ≤ z) (p : ℝ) :
    (z + 1 - a = (z - a) + 1 ∧ p - (min a (z + 1) : ℕ) + (min a z : ℕ) = p) ∧
    ((a + 1 - z) + (z - (a + 1)) = down (z - a) ∧
      (1 - p) - (min (a + 1) z : ℕ) + (min a z : ℕ) = gain (z - a) p) ∧
    (z + 1 - (a + 1) = z - a ∧
      (1 : ℝ) - (min (a + 1) (z + 1) : ℕ) + (min a z : ℕ) = 0) := by
  have ez : min a z = a := Nat.min_eq_left hz
  have e₁ : min a (z + 1) = a := Nat.min_eq_left (by omega)
  have e₂ : min (a + 1) (z + 1) = a + 1 := Nat.min_eq_left (by omega)
  rw [ez, e₁, e₂]; refine ⟨⟨by omega, by ring⟩, ⟨?_, ?_⟩, by omega, by push_cast; ring⟩
  · rcases Nat.eq_zero_or_pos (z - a) with e | e
    · rw [e, down]; omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'; rw [hk, down]; omega
  · rcases Nat.eq_zero_or_pos (z - a) with e | e
    · have := Nat.min_eq_right (show z ≤ a + 1 by omega)
      rw [e, gain, this, show z = a by omega]; ring
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
      rw [hk, gain, Nat.min_eq_left (show a + 1 ≤ z by omega)]; push_cast; ring

private def beta (r : ℝ) := 2 * r / (1 + r ^ 2)
private def scale (r : ℝ) := (1 + r ^ 2) / (2 * (1 - r ^ 2))
private def V (r : ℝ) (m : ℕ) := scale r * r ^ m
private def pick (r : ℝ) (_ : List Outcome) (m : ℕ) := r ^ m / 2

private theorem b_range {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) : 0 ≤ beta r ∧ beta r < 1 := by
  unfold beta; constructor
  · positivity
  · rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos (sub_pos.mpr ht)]

private theorem v_range {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) (m : ℕ) :
    0 ≤ V r m ∧ V r m ≤ scale r := by
  have hs : 0 < 1 - r ^ 2 := by nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 1 + r by linarith)]
  have sc : 0 ≤ scale r := by unfold scale; positivity
  exact ⟨mul_nonneg sc (pow_nonneg hr m), by
    unfold V; exact mul_le_of_le_one_right sc (pow_le_one₀ hr ht.le)⟩

private theorem bell {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) (h : List Outcome) (m : ℕ) :
    pick r h m + beta r * V r (m + 1) = V r m ∧
      gain m (pick r h m) + beta r * V r (down m) = V r m := by
  have d : 0 < 1 - r ^ 2 := by nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 1 + r by linarith)]
  have e : 0 < 1 + r ^ 2 := by positivity
  cases m <;> constructor <;> simp only [pick, gain, down, beta, V, scale, pow_zero, pow_succ] <;>
    field_simp [ne_of_gt d, ne_of_gt e] <;> ring

private theorem fair_step {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) (p : ℝ) (m : ℕ) :
    ((p + beta r * V r (m + 1)) + (gain m p + beta r * V r (down m))) / 2 = V r m := by
  obtain ⟨u, v⟩ := bell hr ht [] m
  cases m <;> simp only [gain] at * <;> linarith

private theorem fair_bounds {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) (P : List Outcome → ℕ → ℝ) (n : ℕ)
    (h : List Outcome) (m : ℕ) : V r m - (beta r) ^ n * scale r ≤ capped true (beta r) P n h m ∧
      capped true (beta r) P n h m ≤ V r m := by
  have b0 := (b_range hr ht).1
  induction n generalizing h m with
  | zero =>
    simp only [capped, pow_zero, one_mul]
    exact ⟨by linarith [(v_range hr ht m).2], (v_range hr ht m).1⟩
  | succ n ih =>
    obtain ⟨ul, uu⟩ := ih (higher :: h) (m + 1)
    obtain ⟨vl, vu⟩ := ih (lower :: h) (down m)
    have eq := fair_step hr ht (P h m) m
    simp only [capped, ↓reduceIte, pow_succ]
    constructor
    · nlinarith only [eq, mul_le_mul_of_nonneg_left ul b0, mul_le_mul_of_nonneg_left vl b0]
    · linarith only [eq, mul_le_mul_of_nonneg_left uu b0, mul_le_mul_of_nonneg_left vu b0]

private theorem worst_upper {r : ℝ} (hr : 0 ≤ r) (ht : r < 1) (n : ℕ) (h : List Outcome) (m : ℕ) :
    capped false (beta r) (pick r) n h m ≤ V r m := by
  have ⟨b0, b1⟩ := b_range hr ht
  induction n generalizing h m with
  | zero => exact (v_range hr ht m).1
  | succ n ih =>
    have ⟨u, v⟩ := bell hr ht h m
    simp only [capped, Bool.false_eq_true, ↓reduceIte, max_le_iff]; refine ⟨?_, ?_, ?_⟩
    · linarith only [u, mul_le_mul_of_nonneg_left (ih (higher :: h) (m + 1)) b0]
    · linarith only [v, mul_le_mul_of_nonneg_left (ih (lower :: h) (down m)) b0]
    · exact (mul_le_mul_of_nonneg_left (ih (equal :: h) m) b0).trans
        (mul_le_of_le_one_left (v_range hr ht m).1 b1.le)

private theorem fair_le_worst (b : ℝ) (hb : 0 ≤ b) (P : List Outcome → ℕ → ℝ)
    (n : ℕ) (h : List Outcome) (m : ℕ) : capped true b P n h m ≤ capped false b P n h m := by
  induction n generalizing h m with
  | zero => rfl
  | succ n ih =>
    simp only [capped, Bool.false_eq_true, ↓reduceIte]
    have u := mul_le_mul_of_nonneg_left (ih (higher :: h) (m + 1)) hb
    have v := mul_le_mul_of_nonneg_left (ih (lower :: h) (down m)) hb
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2; rw [mul_two]
    exact add_le_add ((add_le_add le_rfl u).trans (le_max_left ..))
      ((add_le_add le_rfl v).trans ((le_max_left ..).trans (le_max_right ..)))

private theorem absolute_bound {b : ℝ} (hb : 0 ≤ b) (ht : b < 1) (P : List Outcome → ℕ → ℝ)
    (valid : ∀ h m, P h m ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (h : List Outcome) (m : ℕ) :
    capped false b P n h m ≤ 1 / (1 - b) := by
  have hd := sub_pos.mpr ht
  have e : 1 + b * (1 / (1 - b)) = 1 / (1 - b) := by field_simp; ring
  induction n generalizing h m with
  | zero => change 0 ≤ 1 / (1 - b); positivity
  | succ n ih =>
    have g : gain m (P h m) ≤ 1 := by
      have nn := (valid h m).1
      cases m <;> simp only [gain] <;> linarith
    simp only [capped, Bool.false_eq_true, ↓reduceIte, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · linarith only [e, (valid h m).2, mul_le_mul_of_nonneg_left (ih (higher :: h) (m + 1)) hb]
    · linarith only [e, g, mul_le_mul_of_nonneg_left (ih (lower :: h) (down m)) hb]
    · linarith only [e, mul_le_mul_of_nonneg_left (ih (equal :: h) m) hb]

/-- **Exact value of the regret recurrence at a geometric continuation probability.** Let
$0\le r<1$, $b=2r/(1+r^2)$, $K=(1+r^2)/(2(1-r^2))$, and fix a gap $m$ and relative history
$h$. The rule $Q$ giving probability $r^j/2$ at gap $j$ takes values in $[0,1]$. For every
rule $P$ with values in $[0,1]$ and every cap $n$, the values of `capped` (fair: `fair` true;
worst: `fair` false) satisfy
$Kr^m-b^nK\le$ fair value of $P$ $\le$ worst value of $P$, worst value of $Q$ $\le Kr^m$, and
worst value of $P$ $\le 1/(1-b)$. As $n\to\infty$ the fair values of $P$ and the worst values of
$Q$ both tend to $Kr^m$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 18.6, p. 332, asks for strategies and minimax regret
with two experts and geometric stopping. The recurrence, its closed-form value, the policy at
every gap and the uniform finite-cap estimates are proved here. -/
theorem minimax_certificate (r : ℝ) (hr : 0 ≤ r) (ht : r < 1) (P : List Outcome → ℕ → ℝ)
    (valid : ∀ h m, P h m ∈ Set.Icc (0 : ℝ) 1) (h : List Outcome) (m : ℕ) :
    let b := 2 * r / (1 + r ^ 2)
    let K := (1 + r ^ 2) / (2 * (1 - r ^ 2))
    let Q := fun (_ : List Outcome) (j : ℕ) => r ^ j / 2
    (∀ h' m', Q h' m' ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, K * r ^ m - b ^ n * K ≤ capped true b P n h m ∧
        capped true b P n h m ≤ capped false b P n h m ∧ capped false b Q n h m ≤ K * r ^ m ∧
        capped false b P n h m ≤ 1 / (1 - b)) ∧
      Tendsto (fun n => capped true b P n h m) atTop (𝓝 (K * r ^ m)) ∧
      Tendsto (fun n => capped false b Q n h m) atTop (𝓝 (K * r ^ m)) := by
  intro b K Q
  have probs : ∀ h' m', Q h' m' ∈ Set.Icc (0 : ℝ) 1 := by
    intro h' m'
    exact ⟨by dsimp [Q]; positivity, by dsimp [Q]; linarith [(pow_le_one₀ hr ht.le : r ^ m' ≤ 1)]⟩
  have hb := b_range hr ht
  have conv (D : List Outcome → ℕ → ℝ) : Tendsto (fun n => capped true b D n h m) atTop
      (𝓝 (V r m)) := by
    have z := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.1 hb.2).mul_const (scale r)
    have low : Tendsto (fun n : ℕ => V r m - (beta r) ^ n * scale r) atTop (𝓝 (V r m)) := by
      simpa using (tendsto_const_nhds (x := V r m)).sub z
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun n => (fair_bounds hr ht D n h m).1) (fun n => (fair_bounds hr ht D n h m).2)
  refine ⟨probs, fun n => ⟨(fair_bounds hr ht P n h m).1, fair_le_worst b hb.1 P n h m,
      worst_upper hr ht n h m, absolute_bound hb.1 hb.2 P valid n h m⟩, conv P, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (conv Q) tendsto_const_nhds
    (fun n => fair_le_worst b hb.1 Q n h m) (fun n => worst_upper hr ht n h m)

private theorem worst_mono {b : ℝ} (hb : 0 ≤ b) (P : List Outcome → ℕ → ℝ) (h : List Outcome)
    (m : ℕ) : Monotone (fun n => capped false b P n h m) := by
  apply monotone_nat_of_le_succ; intro n
  induction n generalizing h m with
  | zero =>
    simp only [capped, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    exact (le_max_right ..).trans (le_max_right ..)
  | succ n ih =>
    change max (_ + b * capped false b P n _ _) (max (_ + b * capped false b P n _ _) _) ≤
      max (_ + b * capped false b P (n + 1) _ _) (max (_ + b * capped false b P (n + 1) _ _) _)
    apply max_le_max
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _ _) hb)
    · exact max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _ _) hb))
        (mul_le_mul_of_nonneg_left (ih _ _) hb)

/-- **Least limiting value of the regret recurrence from a tie.** Let $0<δ\le1$ and
$b=1-δ$. For every rule $P$ with values in $[0,1]$, the worst values `capped false b P n [] 0`
converge as $n\to\infty$, and the least of these limits over all such rules is
$1/(2\sqrt{δ(2-δ)})$; at $δ=1$ it is $1/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 18.6, p. 332, asks for the value and optimal play
at a geometric horizon. The closed-form value of the recurrence and its attainment as a least
limit are proved here. -/
theorem stopping_value (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    IsLeast {L : ℝ | ∃ P : List Outcome → ℕ → ℝ, (∀ h m, P h m ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (fun n => capped false (1 - δ) P n [] 0) atTop (𝓝 L)}
      (1 / (2 * Real.sqrt (δ * (2 - δ)))) ∧
    ∀ P : List Outcome → ℕ → ℝ, (∀ h m, P h m ∈ Set.Icc (0 : ℝ) 1) →
      ∃ L, Tendsto (fun n => capped false (1 - δ) P n [] 0) atTop (𝓝 L) := by
  let b := 1 - δ
  let s := Real.sqrt (δ * (2 - δ))
  have b0 : 0 ≤ b := sub_nonneg.mpr h1
  have b1 : b < 1 := by dsimp [b]; linarith
  have s0 : 0 < s := Real.sqrt_pos.mpr (mul_pos hδ (by linarith))
  have circle : s ^ 2 + b ^ 2 = 1 := by
    dsimp [s, b]; rw [Real.sq_sqrt (mul_nonneg hδ.le (by linarith))]; ring
  let r := b / (1 + s)
  have hd : 0 < 1 + s := by linarith
  have hr : 0 ≤ r := div_nonneg b0 hd.le
  have ht : r < 1 := (div_lt_one hd).2 (by linarith)
  have rr : r ^ 2 = (1 - s) / (1 + s) := by
    dsimp [r]; rw [div_pow]; field_simp
    nlinarith only [circle, congrArg (fun y : ℝ => y * s) circle]
  have brep : beta r = b := by unfold beta; rw [rr]; dsimp [r]; field_simp; ring
  have krep : scale r = 1 / (2 * s) := by
    unfold scale; rw [rr]; field_simp; ring_nf; simp [s0.ne']
  have limits (P : List Outcome → ℕ → ℝ) (hP : ∀ h m, P h m ∈ Set.Icc (0 : ℝ) 1) :=
    minimax_certificate r hr ht P hP [] 0
  have bv : 2 * r / (1 + r ^ 2) = b := brep
  have kv : (1 + r ^ 2) / (2 * (1 - r ^ 2)) = 1 / (2 * s) := krep
  constructor
  · constructor
    · let P := fun (_ : List Outcome) (j : ℕ) => r ^ j / 2
      have hp : ∀ h m, P h m ∈ Set.Icc (0 : ℝ) 1 := by
        intro h m; change 0 ≤ r ^ m / 2 ∧ r ^ m / 2 ≤ 1
        exact ⟨by positivity, by linarith [(pow_le_one₀ hr ht.le : r ^ m ≤ 1)]⟩
      refine ⟨P, hp, ?_⟩
      change Tendsto (fun n => capped false b P n [] 0) atTop (𝓝 (1 / (2 * s)))
      simpa only [bv, kv, pow_zero, mul_one] using (limits P hp).2.2.2
    · rintro L ⟨P, hP, hL⟩
      obtain ⟨_, h, fair, _⟩ := limits P hP
      simp only [bv, kv, pow_zero, mul_one] at h fair
      exact le_of_tendsto_of_tendsto fair hL (Eventually.of_forall fun n => (h n).2.1)
  · intro P hP; exact ⟨_, tendsto_atTop_ciSup (worst_mono b0 P [] 0)
      ⟨1 / (1 - b), by rintro _ ⟨n, rfl⟩; exact absolute_bound b0 b1 P hP n [] 0⟩⟩

end MathlibExt.GameTheory.StoppedExpertRegret
