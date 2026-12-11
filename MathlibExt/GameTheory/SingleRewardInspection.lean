/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# Finite inspection with one available reward

All actions in a period are public once that period has ended, but the two current choices
are simultaneous. Each player can condition the next randomization on the public history.
A successful violation exhausts the sole reward, so subsequent zero-payoff periods can be
omitted. The formula below is verified against deviations in the entire behavioral plan.

Source: Bernhard von Stengel, [*Recursive Inspection Games*](https://arxiv.org/abs/1412.0129v2),
v2, 7 February 2016, §2, Theorem 1, equations (1)–(8), restricted to $k=1$ and $b\ge0$.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SingleRewardInspection

open Finset

/-- **Inspection denominator.** For $n$ periods, $m$ inspections and nonnegative penalty factor
$b$, sum $\binom nj b^{m-j}$ over $0\le j\le m$. The exponent uses natural subtraction
$\max\{m-j,0\}$, with $j\le m$ throughout the sum. Binomial coefficients above $n$ vanish.

Source: Bernhard von Stengel, [arXiv:1412.0129v2](https://arxiv.org/abs/1412.0129v2),
7 February 2016, §2, Theorem 1, equation (4). -/
noncomputable def denom (b : ℝ) (n m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), (n.choose j : ℝ) * b ^ (m - j)

private theorem dz (b : ℝ) (n : ℕ) : denom b n 0 = 1 := by simp [denom]

private theorem horizontal (b : ℝ) (n m : ℕ) :
    denom b n (m + 1) = b * denom b n m + n.choose (m + 1) := by
  unfold denom
  rw [sum_range_succ, mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [show m + 1 - j = (m - j) + 1 by have := mem_range.mp hj; omega, pow_succ]; ring

private theorem pascal (b : ℝ) (n m : ℕ) :
    denom b (n + 1) (m + 1) = denom b n m + denom b n (m + 1) := by
  induction m with
  | zero => rw [horizontal, horizontal, dz, dz, Nat.choose_succ_succ]; push_cast; simp; ring
  | succ m ih =>
    rw [horizontal b (n + 1) (m + 1), ih, Nat.choose_succ_succ]
    push_cast
    linear_combination - (horizontal b n m) - (horizontal b n (m + 1))

private theorem dpos {b : ℝ} (hb : 0 ≤ b) {n m : ℕ} (hm : m ≤ n) : 0 < denom b n m := by
  cases m with
  | zero => rw [dz]; norm_num
  | succ m =>
    rw [horizontal]
    apply add_pos_of_nonneg_of_pos (mul_nonneg hb (sum_nonneg fun _ _ => by positivity))
    exact_mod_cast Nat.choose_pos hm

/-- **Single-reward value formula.** With $n>0$ periods, $m$ inspections, reward $r\ge0$ and
penalty factor $b\ge0$, the inspector's candidate payoff is $-r\binom{n-1}{m}/s(n,m)$ when
$m<n$, with $s$ the inspection denominator. It is zero for $n=0$ or $m\ge n$. At $m=0<n$ it
reduces to $-r$. The positive-horizon clause uses the predecessor of $n$, not a negative index.

Source: Bernhard von Stengel, [arXiv:1412.0129v2](https://arxiv.org/abs/1412.0129v2),
7 February 2016, §2, Theorem 1, equations (1), (3)–(6), specialized to $k=1$. -/
noncomputable def value (b r : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, m => if n < m then 0 else -r * n.choose m / denom b (n + 1) m

private theorem value_succ (b r : ℝ) (n m : ℕ) :
    value b r (n + 1) m = -r * n.choose m / denom b (n + 1) m := by
  by_cases h : n < m
  · simp [value, h, Nat.choose_eq_zero_of_lt h]
  · simp [value, h]

private theorem covered (b r : ℝ) {n m : ℕ} (hm : n ≤ m) : value b r n m = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [value, Nat.choose_eq_zero_of_lt (show n < m by omega)]

private theorem emptyBudget (b r : ℝ) (n : ℕ) : value b r (n + 1) 0 = -r := by simp [value, dz]

/-- **Inspection probability.** At an interior public state with $0<m<n$ and one remaining
reward, inspect with probability $s(n-1,m-1)/s(n,m)$, where $s$ is the binomial denominator
with penalty factor $b\ge0$. Use no inspection at an empty budget and inspect with certainty
at a positive horizon with full coverage. In the ratio, $0<m<n$ ensures that both predecessor
indices are ordinary nonnegative differences.

Source: Bernhard von Stengel, [arXiv:1412.0129v2](https://arxiv.org/abs/1412.0129v2),
7 February 2016, §2, Theorem 1, equations (1), (3), (7). -/
noncomputable def inspectProb (b : ℝ) (n m : ℕ) : ℝ :=
  if m = 0 then 0 else if n ≤ m then 1 else denom b (n - 1) (m - 1) / denom b n m

private theorem interior {b r : ℝ} (hb : 0 ≤ b) {n m : ℕ} (hm : m ≤ n) :
    let p := inspectProb b (n + 2) (m + 1)
    0 ≤ p ∧ p ≤ 1 ∧
      p * value b r (n + 1) m + (1 - p) * value b r (n + 1) (m + 1) = value b r (n + 2) (m + 1) ∧
      p * (b * r) + (1 - p) * (-r) = value b r (n + 2) (m + 1) := by
  dsimp only
  have hL := dpos (b := b) hb (show m ≤ n + 1 by omega)
  have hR := dpos (b := b) hb (show m + 1 ≤ n + 1 by omega)
  have hD := dpos (b := b) hb (show m + 1 ≤ n + 2 by omega)
  have hsum := pascal b (n + 1) m
  have hp : inspectProb b (n + 2) (m + 1) = denom b (n + 1) m / denom b (n + 2) (m + 1) := by
    simp [inspectProb, show ¬ n + 2 ≤ m + 1 by omega]
  rw [hp]
  have hc : 1 - denom b (n + 1) m / denom b (n + 2) (m + 1) =
      denom b (n + 1) (m + 1) / denom b (n + 2) (m + 1) := by field_simp; linarith
  refine ⟨div_nonneg hL.le hD.le, (div_le_one₀ hD).mpr (by linarith), ?_, ?_⟩
  · rw [hc]; simp only [value_succ, Nat.choose_succ_succ, Nat.cast_add]
    field_simp; ring
  · rw [hc]; simp only [value_succ]
    field_simp
    linear_combination -r * (horizontal b (n + 1) m)

private theorem interlace {b r : ℝ} (hb : 0 ≤ b) (n m : ℕ)
    (hmono : value b r n m ≤ value b r n (m + 1)) :
    value b r n m ≤ value b r (n + 1) (m + 1) ∧
      value b r (n + 1) (m + 1) ≤ value b r n (m + 1) := by
  by_cases h : n ≤ m
  · simp [covered b r h, covered b r (show n + 1 ≤ m + 1 by omega),
      covered b r (show n ≤ m + 1 by omega)]
  · cases n with
    | zero => omega
    | succ n =>
      obtain ⟨hp, hp', hl, -⟩ := interior (r := r) hb (show m ≤ n by omega)
      constructor <;> rw [← hl]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hmono)]
      · nlinarith only [mul_nonneg hp (sub_nonneg.mpr hmono)]

private theorem more_budget {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (n m : ℕ) :
    value b r n m ≤ value b r n (m + 1) := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    have h := fun k => interlace hb n k (ih k)
    cases m with
    | zero =>
      apply le_trans _ (h 0).1
      rw [emptyBudget]; cases n with
      | zero => change -r ≤ 0; linarith
      | succ n => rw [emptyBudget]
    | succ m => exact (h m).2.trans (h (m + 1)).1

/-- **Behavioral plans for a public inspection history.** With $n$ periods and one unused
reward, a player specifies an independent action probability at each live history: inspection
for the inspector, violation for the inspectee. After legal play, the two possible observed
inspection decisions lead to separately chosen continuation plans. A violation ends all further
payoff. A zero inspection budget masks any request to inspect.

Source: Bernhard von Stengel, [arXiv:1412.0129v2](https://arxiv.org/abs/1412.0129v2),
7 February 2016, §2, equations (1)–(3), full-information interpretation. -/
def Plan : ℕ → Type
  | 0 => Unit
  | n + 1 => unitInterval × Plan n × Plan n

private abbrev stage (b r p q L R : ℝ) :=
  (1 - q) * (p * L + (1 - p) * R) + q * (p * (b * r) + (1 - p) * (-r))

/-- **Expected inspector payoff from behavioral play.** With $n$ publicly observed periods,
$m$ inspections and one unused reward $r\ge0$, players randomize simultaneously at each live
history. Detection pays $br$ to the inspector and a successful violation pays $-r$; either
uses the sole reward. Legal play continues with unchanged budget unless an inspection occurred,
when the budget becomes $\max\{m-1,0\}$. At $m=0$ no inspection occurs. At horizon zero no
further payoff is incurred; the inspectee minimizes the inspector's payoff.

Source: Bernhard von Stengel, [arXiv:1412.0129v2](https://arxiv.org/abs/1412.0129v2),
7 February 2016, §2, equations (1)–(3), with a single use of the reward. -/
noncomputable def payoff (b r : ℝ) : (n m : ℕ) → Plan n → Plan n → ℝ
  | 0, _, _, _ => 0
  | n + 1, m, P, Q =>
    let p : ℝ := if m = 0 then 0 else P.1.val
    let q := Q.1.val
    (1 - q) * (p * payoff b r n (m - 1) P.2.1 Q.2.1 + (1 - p) * payoff b r n m P.2.2 Q.2.2) +
      q * (p * (b * r) + (1 - p) * (-r))

private theorem stage_mono {b r p q L R L' R' : ℝ} (hp : p ∈ unitInterval) (hq : q ∈ unitInterval)
    (hL : L ≤ L') (hR : R ≤ R') : stage b r p q L R ≤ stage b r p q L' R' := by
  unfold stage
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hL hp.1)
    (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hp.2))) (sub_nonneg.mpr hq.2)

private theorem local_saddle {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (n m : ℕ) :
    ∃ p q : unitInterval, p.val = inspectProb b (n + 1) m ∧
      (∀ z : unitInterval, value b r (n + 1) m ≤ stage b r (if m = 0 then 0 else p.val) z
        (value b r n (m - 1)) (value b r n m)) ∧
      ∀ z : unitInterval, stage b r (if m = 0 then 0 else z.val) q
        (value b r n (m - 1)) (value b r n m) ≤ value b r (n + 1) m := by
  cases m with
  | zero =>
    refine ⟨0, 1, by simp [inspectProb], ?_, ?_⟩
    · intro z
      rw [emptyBudget]
      change -r ≤ stage b r 0 z.val (value b r n 0) (value b r n 0)
      simp only [stage, zero_mul, sub_zero, one_mul, zero_add]
      cases n with
      | zero => change -r ≤ (1 - z.val) * 0 + z.val * (-r)
                nlinarith only [mul_nonneg hr (sub_nonneg.mpr z.property.2)]
      | succ n => rw [emptyBudget]; linarith
    · intro z; simp [stage, emptyBudget]
  | succ m =>
    by_cases h : n ≤ m
    · have hl := covered b r h
      have hr' := covered b r (show n ≤ m + 1 by omega)
      have hv := covered b r (show n + 1 ≤ m + 1 by omega)
      refine ⟨1, 0, by simp [inspectProb, show n + 1 ≤ m + 1 by omega], ?_, ?_⟩
      · intro z; simp [stage, hl, hr', hv, mul_nonneg z.property.1 (mul_nonneg hb hr)]
      · intro z; simp [stage, hl, hr', hv]
    · cases n with
      | zero => omega
      | succ n =>
        obtain ⟨hp, hp', hleg, hvio⟩ := interior (r := r) hb (show m ≤ n by omega)
        let L := value b r (n + 1) m
        let R := value b r (n + 1) (m + 1)
        let K := (b + 1) * r
        let g := R - L
        have hg : 0 ≤ g := sub_nonneg.mpr (more_budget hb hr _ _)
        have hK : 0 ≤ K := mul_nonneg (by linarith) hr
        let q := g / (g + K)
        have hq : q ∈ unitInterval := by
          refine ⟨div_nonneg hg (by positivity), ?_⟩
          by_cases hz : g + K = 0
          · simp [q, hz]
          · exact (div_le_one₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr (by linarith)
        have hbalance : q * (g + K) = g := by
          by_cases hz : g + K = 0
          · rw [hz, mul_zero]; linarith
          · exact div_mul_cancel₀ _ hz
        let p := inspectProb b (n + 2) (m + 1)
        have hpay (z : ℝ) : stage b r p z L R = value b r (n + 2) (m + 1) := by
          dsimp only [stage]; rw [show p * L + (1 - p) * R = _ from hleg, hvio]; ring
        refine ⟨⟨p, hp, hp'⟩, ⟨q, hq⟩, rfl, fun z => (hpay z).ge, fun z => ?_⟩
        change stage b r z.val q L R ≤ _
        rw [← hpay q]; apply le_of_eq
        dsimp only [stage]; dsimp only [g, K] at hbalance
        linear_combination (z.val - p) * hbalance

/-- **Inspection schedule at every continuation.** A behavioral plan for $n$ publicly observed
periods with $m$ available inspections follows the schedule if it uses `inspectProb` at each
live history. At $0<m<n$ the formula uses the binomial denominator with penalty factor $b\ge0$
and gives $s(n-1,m-1)/s(n,m)$; it is zero at zero budget and one at full coverage. If play was
legal, an inspection leaves budget $\max\{m-1,0\}$ and no inspection leaves $m$. There is no
choice at horizon zero or after the sole violation has used the reward.

Source: Bernhard von Stengel, [arXiv:1412.0129v2](https://arxiv.org/abs/1412.0129v2),
7 February 2016, §2, Theorem 1, equation (7). Optimality of the full plan is proved here. -/
def Follows (b : ℝ) : (n m : ℕ) → Plan n → Prop
  | 0, _, _ => True
  | n + 1, m, P => P.1.val = inspectProb b (n + 1) m ∧
    Follows b n (m - 1) P.2.1 ∧ Follows b n m P.2.2

/-- **Full-history security and optimal inspection probabilities.** For $n$ periods and $m$
inspections, suppose both players see all past actions but choose the current actions
simultaneously. One rewarding violation remains, with $r\ge0$ and $b\ge0$. It pays the inspector
$br$ if caught and $-r$ otherwise; legal play pays nothing immediately. There are plans securing
the inspector's value from below and above against every opposing behavioral plan. At a
live state with $0<m<n$ the inspector uses $s(n-1,m-1)/s(n,m)$, with zero at an empty budget
and one at full coverage. The value is $-r\binom{n-1}m/s(n,m)$ for $m<n$ and zero for $m\ge n$
or $n=0$. Here $s(u,v)=\sum_{j=0}^v\binom uj b^{v-j}$ with $0\le j\le v$, so $v-j$ is
nonnegative. No uniqueness of play is asserted at zero reward.

Source: Bernhard von Stengel, [arXiv:1412.0129v2](https://arxiv.org/abs/1412.0129v2),
7 February 2016, §2, Theorem 1, equations (4)–(8). The full-history security formulation for
one possible violation and nonnegative penalties is proved here. -/
theorem security_with_inspection_probability {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (n m : ℕ) :
    ∃ P Q : Plan n, Follows b n m P ∧ (∀ Y, value b r n m ≤ payoff b r n m P Y) ∧
      ∀ X, payoff b r n m X Q ≤ value b r n m := by
  induction n generalizing m with
  | zero => exact ⟨(), (), trivial, fun _ => le_rfl, fun _ => le_rfl⟩
  | succ k ih =>
    obtain ⟨PL, QL, hl, hPL, hQL⟩ := ih (m - 1)
    obtain ⟨PR, QR, hr', hPR, hQR⟩ := ih m
    obtain ⟨p, q, he, hp, hq⟩ := local_saddle hb hr k m
    have eff (z : unitInterval) : (if m = 0 then 0 else z.val) ∈ unitInterval := by
      split <;> simp [z.property]
    refine ⟨⟨p, PL, PR⟩, ⟨q, QL, QR⟩, ⟨he, hl, hr'⟩, ?_, ?_⟩
    · intro Y; exact (hp Y.1).trans (stage_mono (eff p) Y.1.property (hPL Y.2.1) (hPR Y.2.2))
    · intro X; exact (stage_mono (eff X.1) q.property (hQL X.2.1) (hQR X.2.2)).trans (hq X.1)

/-- **Saddle payoff for a single available violation.** With $n$ periods, $m$ inspections,
nonnegative penalty factor $b$, one reward $r\ge0$ and simultaneous current actions followed by
public observation, there is a pair of behavioral plans for which neither player benefits from
a unilateral change. Their expected inspector payoff is $-r\binom{n-1}m/s(n,m)$ for $0\le m<n$,
and zero for $m\ge n$ (including $n=0$). In $s(n,m)=\sum_{j=0}^m\binom nj b^{m-j}$ each
index satisfies $0\le j\le m$, so the exponent is nonnegative.

Source: Bernhard von Stengel, [arXiv:1412.0129v2](https://arxiv.org/abs/1412.0129v2),
7 February 2016, §2, Theorem 1, equations (1)–(6), restricted to $k=1$ and $b\ge0$. -/
theorem saddle_value {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (n m : ℕ) :
    ∃ P Q : Plan n, payoff b r n m P Q = value b r n m ∧
      (∀ X, payoff b r n m X Q ≤ payoff b r n m P Q) ∧
      ∀ Y, payoff b r n m P Q ≤ payoff b r n m P Y := by
  obtain ⟨P, Q, _, hl, hu⟩ := security_with_inspection_probability hb hr n m
  have he := le_antisymm (hu P) (hl Q)
  exact ⟨P, Q, he, fun X => (hu X).trans he.ge, fun Y => he.le.trans (hl Y)⟩

end MathlibExt.GameTheory.SingleRewardInspection
