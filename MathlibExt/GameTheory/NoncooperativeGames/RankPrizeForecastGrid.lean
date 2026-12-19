/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # A rank prize on a discrete probability forecast menu -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RankPrizeForecastGrid
open Finset

/-- **Expected score and closeness prize on a report grid.** Two forecasters assign
probability $p$ to event one, and the report at tick $i$ is $x=p+id$. Against rival tick
masses $w$, let $r=\sum_{j<i}w_j+w_i/2$ be the rival's mass below tick $i$ plus half the mass
at $i$. With bonus $B$, the payoff of tick $i$ is $-p(1-x)^2-(1-p)x^2+B(pr+(1-p)(1-r))$.
The event-zero share $1-r$ is the rival's chance of a higher report plus half a tie when the
masses sum to one; this is not assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
mixed play. The error charge and prize for forecast rank are defined here. -/
def pay (p d B : ℝ) (w : ℕ → ℝ) (i : ℕ) :=
  let x := p + i * d; let rank := (∑ j ∈ range i, w j) + w i / 2
  (-p) * (1 - x) ^ 2 - (1 - p) * x ^ 2 + B * (p * rank + (1 - p) * (1 - rank))

/-- **Full support alternates between a prize interval and a single prize.** Let
$p>1/2$, $d>0$, $B>0$, $n\ge1$ and $p+nd\le1$. Set $s=d^2/(B(2p-1))$ and $T=sn(n+1)$.
Every report $p+id$ with $i\le n$ lies in $[0,1]$. Call $w$ a full-support symmetric
equilibrium when $w_i>0$ for $i\le n$, $\sum_{i\le n}w_i=1$ and every tick $i\le n$ earns the
same payoff against $w$. Then $w$ is one if and only if, for some initial mass $a$ with
$0<a<2s$, $w_j=2js+(-1)^ja$ for $j\le n$, where $T+a=1$ for even $n$ and $T=1$ for odd $n$.
So for even $n$ an equilibrium exists if and only if $T<1<T+2s$, and then $a=1-T$. For odd
$n$ one exists if and only if $T=1$, and then every $a$ with $0<a<2s$ gives one. Off-menu
entries of $w$ are immaterial.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, uses unilateral payoff
comparison. The prize conditions and all positive equilibrium masses are derived here. -/
theorem parity (n : ℕ) (p d B : ℝ) (hn : 1 ≤ n) (hp : 1 / 2 < p) (hd : 0 < d)
    (prize : 0 < B) (valid : p + n * d ≤ 1) :
    let K := B * (2 * p - 1); let s := d ^ 2 / K; let T := s * n * (n + 1)
    let mass := fun (a : ℝ) (j : ℕ) => 2 * j * s + (if j % 2=0 then a else -a)
    let eq := fun w : ℕ → ℝ => (∀ i≤n, 0<w i) ∧ (∑ i ∈ range (n + 1), w i)=1 ∧
      ∀ i≤n,∀ j≤n, pay p d B w i≤pay p d B w j
    (∀ i≤n, p + i * d ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w, eq w ↔ ∃ a ∈ Set.Ioo (0 : ℝ) (2 * s), (∀ j≤n, w j=mass a j) ∧
        T + (if n % 2=0 then a else 0)=1) ∧
      ((∃ w, eq w) ↔ if n % 2=0 then T<1 ∧ 1<T + 2 * s else T=1) := by
  intro K s T mass eq
  have kp : 0<K := mul_pos prize (by linarith)
  have sp : 0<s := div_pos (sq_pos_of_pos hd) kp
  have sk : s * K=d ^ 2 := div_mul_cancel₀ _ kp.ne'
  have step a i : mass a i + mass a (i + 1)=2 * (2 * (i : ℝ) + 1) * s := by
    dsimp [mass]; push_cast; split_ifs <;> first | omega | ring
  have sum a m : (∑ i ∈ range (m + 1), mass a i)=s * m * (m + 1) + (if m % 2=0 then a else 0) := by
    induction m with
    | zero => simp [mass]
    | succ m ih =>
      rw [sum_range_succ, ih]; dsimp [mass]; push_cast; split_ifs <;> first | omega | ring
  have tie w i : pay p d B w (i + 1)=pay p d B w i ↔ w i + w (i + 1)=2 * (2 * (i : ℝ) + 1) * s := by
    have id : pay p d B w (i + 1) - pay p d B w i=
        K / 2 * (w i + w (i + 1)) - (2 * (i : ℝ) + 1) * d ^ 2 := by
      dsimp [pay, K]; rw [sum_range_succ]; push_cast; ring
    rw [← sk] at id; constructor
    · intro e; apply mul_right_cancel₀ kp.ne'; nlinarith only [e, id]
    · intro e; rw [e] at id; nlinarith only [id]
  have full w : eq w ↔ ∃ a ∈ Set.Ioo (0 : ℝ) (2 * s), (∀ j≤n, w j=mass a j) ∧
      T + (if n % 2=0 then a else 0)=1 := by
    constructor
    · rintro ⟨positive, norm, best⟩
      have shape j (hj : j≤n) : w j=mass (w 0) j := by
        induction j with
        | zero => simp [mass]
        | succ j ih =>
          have jn : j≤n := by omega
          have e := (tie w j).1 (le_antisymm (best _ hj _ jn) (best _ jn _ hj))
          linarith only [e, step (w 0) j, ih jn]
      have first := shape 1 hn; norm_num [mass] at first
      refine ⟨w 0,⟨positive 0 (by omega), by linarith [positive 1 hn]⟩, shape, ?_⟩
      have changeSum := sum_congr rfl fun i (hi : i ∈ range (n + 1)) => shape i (by simpa using hi)
      rw [changeSum, sum] at norm; exact norm
    · rintro ⟨a, ia, shape, total⟩
      have same j (hj : j≤n) : pay p d B w j=pay p d B w 0 := by
        induction j with
        | zero => rfl
        | succ j ih =>
          have h : j≤n := by omega
          exact ((tie w j).2 (by rw [shape _ h, shape _ hj, step])).trans (ih h)
      refine ⟨?_, ?_, fun i hi j hj => le_of_eq ((same _ hi).trans (same _ hj).symm)⟩
      · intro i hi; rw [shape _ hi]; dsimp [mass]; split_ifs with even
        · nlinarith only [ia.1, mul_nonneg (Nat.cast_nonneg i) sp.le]
        · have ni : 1 ≤ i := by omega
          have larger : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast ni
          nlinarith only [ia.2, mul_le_mul_of_nonneg_right larger sp.le]
      · have e := sum_congr rfl fun i (hi : i ∈ range (n + 1)) => shape i (by simpa using hi)
        rw [e, sum]; exact total
  refine ⟨?_, full, ?_⟩
  · intro i hi; have v : (i : ℝ)≤n := by exact_mod_cast hi
    exact ⟨by nlinarith only [hp, mul_nonneg (Nat.cast_nonneg i) hd.le],
      by linarith only [valid, mul_le_mul_of_nonneg_right v hd.le]⟩
  · constructor
    · rintro ⟨w, hw⟩; obtain ⟨a, ia, _, e⟩ := (full w).1 hw; split_ifs at e ⊢ <;> grind [ia.1, ia.2]
    · split_ifs with even
      · rintro ⟨l, u⟩; exact ⟨mass (1 - T), (full _).2 ⟨1 - T,⟨by linarith, by linarith⟩,
          fun _ _ => rfl, by simp [even]⟩⟩
      · intro h; exact ⟨mass s, (full _).2 ⟨s,⟨sp, by linarith⟩, fun _ _ => rfl, by simp [even, h]⟩⟩

end MathlibExt.GameTheory.RankPrizeForecastGrid
