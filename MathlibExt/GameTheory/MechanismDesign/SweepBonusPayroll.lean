/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Three-delivery bonuses and target payroll -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SweepBonusPayroll

/-- **Net return from preparing three independent deliveries at a common effort.**
At effort $z$ each delivery succeeds with probability $z$. The worker earns $a/3$
per successful delivery and a further $b$ if all three succeed. It pays $z^2/2$
once for preparation. Both rates are nonnegative, fixed wages are excluded, and
expected payroll before effort cost is $az+bz^3$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
returns. The three-delivery contract and effort technology are specified here. -/
def utility (a b z : ℝ) := a * z + b * z ^ 3 - z ^ 2 / 2

/-- **Minimum payroll at an interior target creates a tie with full effort.**
Prescribe a common success probability $0<x<1$ in all three deliveries. For any
nonnegative rates, $x$ maximizes net return over the closed unit interval exactly
when $a=x-3bx^2$ and $b≤K=1/[2(1+2x)]$. Among all such contracts, the one with
$b=K$ uniquely minimizes expected payroll evaluated at the target. It leaves exactly
two maximizing choices, $x$ and one. Every smaller feasible sweep bonus makes $x$
the only optimum, but pays strictly more at $x$. The same minimum payroll is the
infimum under unique implementation: every strictly higher budget allows a unique
implementation. This is not a promise that the worker chooses $x$ at the tie.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses best responses.
The payroll frontier and endpoint indifference are derived here. -/
theorem payroll (x : ℝ) (goal : x ∈ Set.Ioo 0 1) :
    let K := 1 / (2 * (1 + 2 * x)); let A := fun b : ℝ => x - 3 * b * x ^ 2
    let pay := fun a b : ℝ => a * x + b * x ^ 3
    let best := fun a b z : ℝ => z ∈ Set.Icc 0 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, utility a b t≤utility a b z
    let C := pay (A K) K
    (∀ a b : ℝ, 0≤a → 0≤b → (best a b x ↔ a=A b ∧ b≤K)) ∧
      (∀ b ∈ Set.Icc 0 K, 0≤A b ∧ ∀ z, best (A b) b z ↔ z=x ∨ (b=K ∧ z=1)) ∧
      (∀ b ∈ Set.Icc 0 K, C≤pay (A b) b ∧ (pay (A b) b=C ↔ b=K)) ∧
      ∀ D>C,∃ b ∈ Set.Ico 0 K, pay (A b) b<D := by
  intro K A pay best C
  have xp := goal.1; have xh := goal.2; have den : 0<2 * (1 + 2 * x) := by positivity
  have kp : 0<K := one_div_pos.mpr den
  have k : K * (2 * (1 + 2 * x))=1 := div_mul_cancel₀ _ den.ne'
  have effect b z : 2 * (utility (A b) b x - utility (A b) b z)=
      (z - x) ^ 2 * (1 - 2 * b * (z + 2 * x)) := by
    dsimp [utility, A]; ring
  have legal b (h : b ∈ Set.Icc (0 : ℝ) K) : 0≤A b := by
    have small := mul_le_mul_of_nonneg_right h.2 den.le
    dsimp [A]; nlinarith only [congrArg (fun t : ℝ => t * x) k,
      mul_nonneg (sub_nonneg.mpr h.2) (show 0≤3 * x ^ 2 by positivity),
      mul_nonneg kp.le (show 0≤x * (2 + x) by positivity)]
  have impl b (h : b ∈ Set.Icc (0 : ℝ) K) : best (A b) b x := by
    refine ⟨⟨xp.le, xh.le⟩, ?_⟩; intro t ht; have d := effect b t
    have small := mul_le_mul_of_nonneg_right h.2 den.le
    have term : 0≤1 - 2 * b * (t + 2 * x) := by
      nlinarith only [small, k, mul_nonneg h.1 (sub_nonneg.mpr ht.2)]
    nlinarith only [d, mul_nonneg (sq_nonneg (t - x)) term]
  have gap b : pay (A b) b - C=2 * (K - b) * x ^ 3 := by dsimp [pay, A, C]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b _ nn; constructor
    · intro opt; have loc : IsLocalMax (utility a b) x := Filter.eventually_of_mem
        (Ioo_mem_nhds xp xh) (fun z hz => opt.2 z ⟨hz.1.le, hz.2.le⟩)
      have id : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have der : HasDerivAt (utility a b) (a + 3 * b * x ^ 2 - x) x := by
        change HasDerivAt (fun z : ℝ => a * z + b * z ^ 3 - z ^ 2 / 2) _ x
        have g := (id.const_mul a).add ((id.pow 3).const_mul b)
        convert g.sub ((id.pow 2).div_const 2) using 1; ring
      have e := loc.deriv_eq_zero; rw [der.deriv] at e
      have tilt : a=A b := by dsimp [A]; linarith only [e]
      subst a; refine ⟨rfl, ?_⟩; have top := opt.2 1 ⟨zero_le_one, le_rfl⟩; have d := effect b 1
      have z := (mul_nonneg_iff_of_pos_left (sq_pos_of_pos (sub_pos.mpr xh))).mp
        (show 0≤(1 - x) ^ 2 * (1 - 2 * b * (1 + 2 * x)) by linarith only [d, top])
      exact (le_div_iff₀ den).2 (by nlinarith only [z])
    · rintro ⟨rfl, hi⟩; exact impl b ⟨nn, hi⟩
  · intro b hb; refine ⟨legal b hb, ?_⟩; intro z; constructor
    · intro opt; by_cases same : z=x
      · exact Or.inl same
      have d := effect b z; have up := opt.2 x ⟨xp.le, xh.le⟩; have low := (impl b hb).2 z opt.1
      have eq : (z - x) ^ 2 * (1 - 2 * b * (z + 2 * x))=0 := by linarith only [d, up, low]
      have zero := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr same))
      have m := mul_le_mul_of_nonneg_right hb.2 den.le
      have non := mul_nonneg hb.1 (sub_nonneg.mpr opt.1.2)
      have eq : b=K := by apply (eq_div_iff den.ne').2; nlinarith only [m, k, zero, non]
      refine Or.inr ⟨eq, ?_⟩; rw [eq] at zero
      by_contra ne; have strict := mul_pos kp (sub_pos.mpr (lt_of_le_of_ne opt.1.2 ne))
      nlinarith only [k, zero, strict]
    · rintro (rfl|⟨rfl, rfl⟩)
      · exact impl b hb
      · have d := effect K 1; have tie : utility (A K) K x=utility (A K) K 1 := by
          rw [show 1 - 2 * K * (1 + 2 * x)=0 by linarith only [k], mul_zero] at d; linarith only [d]
        exact ⟨⟨zero_le_one, le_rfl⟩, fun t ht => ((impl K ⟨kp.le, le_rfl⟩).2 t ht).trans tie.le⟩
  · intro b hb; have g := gap b; have pow : 0<x ^ 3 := by positivity
    refine ⟨by nlinarith only [g, mul_nonneg (sub_nonneg.mpr hb.2) pow.le], ?_, ?_⟩
    · intro eq; by_contra ne
      have d := mul_pos (sub_pos.mpr (lt_of_le_of_ne hb.2 ne)) pow; nlinarith only [eq, g, d]
    · rintro rfl; rfl
  · intro D lt; let δ := min (K / 2) ((D - C) / (4 * x ^ 3)); have pow : 0<x ^ 3 := by positivity
    have dn : 0<δ := lt_min (by positivity) (div_pos (sub_pos.mpr lt) (by positivity))
    have l : δ≤K / 2 := min_le_left ..
    have u := (le_div_iff₀ (show 0<4 * x ^ 3 by positivity)).1
      (min_le_right (K / 2) ((D - C) / (4 * x ^ 3)))
    refine ⟨K - δ,⟨by linarith only [l, kp], by linarith only [dn]⟩, ?_⟩
    nlinarith only [gap (K - δ), u, lt]

end MathlibExt.GameTheory.SweepBonusPayroll
