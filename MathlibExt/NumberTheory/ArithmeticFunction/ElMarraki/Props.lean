/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Monotone.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.NumberTheory.ArithmeticFunction.ElMarraki.Identities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# El Marraki (1995) Lemma 4 and Propositions 5, 7, 8, and 10

Formalizes the analytic induction engine of M. El Marraki,
*Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques effectives fortes*,
J. Théor. Nombres Bordeaux 7 (1995), 407–433:

* `el_marraki_lemma4`: Bilinear hyperbola bound (Section 3, eq. 3.6).
* `el_marraki_prop5` and `el_marraki_prop7`: Section 4 power-of-logarithm $N(x)$ step and
  Stieltjes $N(x) \to M(x)$ upgrade.
* `el_marraki_prop8` and `el_marraki_prop10`: Section 5 pure zero-free-region $N(x)$ step and
  Stieltjes $N(x) \to M(x)$ upgrade for arbitrary logarithmic powers.
-/

namespace MetaMathlibExt.ElMarraki

open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open MeasureTheory

private lemma measurable_natFloor : Measurable (fun u : ℝ => ⌊u⌋₊) := by
  intro s _
  have hpre : (fun u : ℝ => ⌊u⌋₊) ⁻¹' s = ⋃ n ∈ s, (fun u : ℝ => ⌊u⌋₊) ⁻¹' {n} := by
    ext u; simp
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · have hset : (fun u : ℝ => ⌊u⌋₊) ⁻¹' {0} = Set.Iio 1 := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio, Nat.floor_eq_zero]
    rw [hset]; exact measurableSet_Iio
  · have hset : (fun u : ℝ => ⌊u⌋₊) ⁻¹' {n} = Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · intro h; subst h
        have hu0 : 0 ≤ u := by
          by_contra hlt; push Not at hlt
          exact hn0 (Nat.floor_eq_zero.mpr (by linarith))
        exact ⟨Nat.floor_le hu0, by push_cast; exact Nat.lt_floor_add_one u⟩
      · rintro ⟨h1, h2⟩
        have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg n) h1
        exact (Nat.floor_eq_iff hu0).mpr ⟨h1, by push_cast at h2; exact h2⟩
    rw [hset]; exact measurableSet_Ico


/-! ### Part 1: El Marraki Lemma 4 (Versions 1 & 2) -/

/-- **Bilinear hyperbola bound for $|N(x)|$.** Let
$M(u) = \sum_{1 \le n \le \lfloor u \rfloor} \mu(n)$ (`M`),
$N(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n) \log n$ (`N`), and
$\rho(v) = \psi(v) - \lfloor v \rfloor$ (`rho`). Given real $x \ge 1$, $y \ge e^{20}$ with
$x/y \ge 1600$, constants $A, B > 0$, and positive nondecreasing functions $g$ on $[x/y, \infty)$
and $h$ on $[y, \infty)$ such that $|M(u)| \le A u / g(u)$ for $u \ge x/y$ and
$|\rho(v)| \le B v / h(v)$ for $v \ge y$, establishes El Marraki's explicit upper bound for
$|N(x)|$.

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Lemma 4, eq. (3.6). -/
public theorem el_marraki_lemma4 {x y A B : ℝ} {g h : ℝ → ℝ}
    (hx1 : 1 ≤ x) (hy20 : Real.exp 20 ≤ y) (hxy1600 : 1600 ≤ x / y)
    (hA : 0 < A) (hB : 0 < B)
    (hg_pos : ∀ u, x / y ≤ u → 0 < g u) (hg_mono : MonotoneOn g (Set.Ici (x / y)))
    (hh_pos : ∀ v, y ≤ v → 0 < h v) (hh_mono : MonotoneOn h (Set.Ici y))
    (hM : ∀ u, x / y ≤ u → |M u| ≤ A * u / g u)
    (hrho : ∀ v, y ≤ v → |rho v| ≤ B * v / h v) :
    |N x| < 2 * x * (A * Real.log y / g (x / y) +
      3 * B * Real.log (x / y) / (Real.pi ^ 2 * h y) -
      (A * Real.log (Real.log y) / g (x / y)) *
        (1 - (1 / Real.log (Real.log y)) *
          (0.583 * B * g (x / y) / (A * h y) + B / (2 * h y) + g (x / y) / (2 * A * x)))) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 20) hy20
  have hx_pos : 0 < x := by linarith
  have hlogy20 : 20 ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 20) hy20
    rwa [Real.log_exp] at this
  have hlogy_gt1 : 1 < Real.log y := by linarith
  have hloglogy_pos : 0 < Real.log (Real.log y) := Real.log_pos hlogy_gt1
  have hgxy_pos : 0 < g (x / y) := hg_pos (x / y) le_rfl
  have hhy_pos : 0 < h y := hh_pos y le_rfl
  have hlem3 := el_marraki_lemma3 hx1 hy_pos
  -- Bound `|N x|` via `|N x| ≤ |-N x - 1| + 1`
  have hN_tri : |N x| ≤
      |∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (Λ k - 1) * M (x / k)| +
      |∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, (μ j : ℝ) * rho (x / j)| +
      |rho y * M (x / y)| + 1 := by
    have h1 : N x = -(-N x - 1) - 1 := by ring
    have h2 : |N x| ≤ |-N x - 1| + 1 := by
      calc |N x| = |-(-N x - 1) - 1| := by conv_lhs => rw [h1]
        _ ≤ |-(-N x - 1)| + |1| := abs_sub _ _
        _ = |-N x - 1| + 1 := by rw [abs_neg, abs_one]
    rw [hlem3] at h2
    have h3 := abs_sub
      ((∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (Λ k - 1) * M (x / k)) +
        ∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, (μ j : ℝ) * rho (x / j))
      (rho y * M (x / y))
    have h4 := abs_add_le
      (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (Λ k - 1) * M (x / k))
      (∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, (μ j : ℝ) * rho (x / j))
    linarith
  -- Sum 1: `∑_{k ≤ y} (Λ k - 1) M(x/k)`
  have hS1 : |∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (Λ k - 1) * M (x / k)| ≤
      (A * x / g (x / y)) * ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, |Λ k - 1| / (k : ℝ) := by
    calc |∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (Λ k - 1) * M (x / k)|
        ≤ ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, |(Λ k - 1) * M (x / k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (A * x / g (x / y)) * (|Λ k - 1| / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
          have hky : (k : ℝ) ≤ y := (Nat.le_floor_iff hy_pos.le).mp (Finset.mem_Icc.mp hk).2
          have hxk_ge : x / y ≤ x / (k : ℝ) := div_le_div_of_nonneg_left hx_pos.le hk0 hky
          have hg_le : g (x / y) ≤ g (x / (k : ℝ)) :=
            hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxk_ge) hxk_ge
          have hMk : |M (x / k)| ≤ A * (x / k) / g (x / y) :=
            (hM (x / k) hxk_ge).trans
              (div_le_div_of_nonneg_left (by positivity) hgxy_pos hg_le)
          rw [abs_mul]
          calc |Λ k - 1| * |M (x / k)|
              ≤ |Λ k - 1| * (A * (x / k) / g (x / y)) :=
                mul_le_mul_of_nonneg_left hMk (abs_nonneg _)
            _ = (A * x / g (x / y)) * (|Λ k - 1| / (k : ℝ)) := by ring
      _ = (A * x / g (x / y)) * ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, |Λ k - 1| / (k : ℝ) := by
          rw [← Finset.mul_sum]
  -- Sum 2: `∑_{j ≤ x/y} μ(j) ρ(x/j)`
  have hS2 : |∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, (μ j : ℝ) * rho (x / j)| ≤
      (B * x / h y) * ∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, |(μ j : ℝ)| / (j : ℝ) := by
    calc |∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, (μ j : ℝ) * rho (x / j)|
        ≤ ∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, |(μ j : ℝ) * rho (x / j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, (B * x / h y) * (|(μ j : ℝ)| / (j : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
          have hjxy : (j : ℝ) ≤ x / y :=
            (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hj).2
          have hxj_ge : y ≤ x / (j : ℝ) := by
            rw [le_div_iff₀ hj0]
            have := (le_div_iff₀ hy_pos).mp hjxy
            linarith
          have hh_le : h y ≤ h (x / (j : ℝ)) :=
            hh_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxj_ge) hxj_ge
          have hrhoj : |rho (x / j)| ≤ B * (x / j) / h y :=
            (hrho (x / j) hxj_ge).trans
              (div_le_div_of_nonneg_left (by positivity) hhy_pos hh_le)
          rw [abs_mul]
          calc |(μ j : ℝ)| * |rho (x / j)|
              ≤ |(μ j : ℝ)| * (B * (x / j) / h y) :=
                mul_le_mul_of_nonneg_left hrhoj (abs_nonneg _)
            _ = (B * x / h y) * (|(μ j : ℝ)| / (j : ℝ)) := by ring
      _ = (B * x / h y) * ∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, |(μ j : ℝ)| / (j : ℝ) := by
          rw [← Finset.mul_sum]
  -- Cross term `|ρ(y) M(x/y)|`
  have hS3 : |rho y * M (x / y)| ≤ A * B * x / (h y * g (x / y)) := by
    rw [abs_mul]
    have h1 := hrho y le_rfl
    have h2 := hM (x / y) le_rfl
    calc |rho y| * |M (x / y)|
        ≤ (B * y / h y) * (A * (x / y) / g (x / y)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = A * B * x / (h y * g (x / y)) := by field_simp
  -- Plug in eq. (3.1) and Lemma 1 (2.1)
  have h31 := sum_abs_vonMangoldt_sub_one_div_le hy20
  have h21 := sum_abs_moebius_div_le hxy1600
  have hS1_lt : |∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (Λ k - 1) * M (x / k)| <
      (A * x / g (x / y)) * (2 * Real.log y - 2 * Real.log (Real.log y)) := by
    have hmul := mul_lt_mul_of_pos_left h31 (by positivity : 0 < A * x / g (x / y))
    exact lt_of_le_of_lt hS1 hmul
  have hS2_lt : |∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, (μ j : ℝ) * rho (x / j)| <
      (B * x / h y) * ((6 / Real.pi ^ 2) * Real.log (x / y) + 1.166) := by
    have hmul := mul_lt_mul_of_pos_left h21 (by positivity : 0 < B * x / h y)
    exact lt_of_le_of_lt hS2 hmul
  have halg : (A * x / g (x / y)) * (2 * Real.log y - 2 * Real.log (Real.log y)) +
      (B * x / h y) * ((6 / Real.pi ^ 2) * Real.log (x / y) + 1.166) +
      A * B * x / (h y * g (x / y)) + 1 =
      2 * x * (A * Real.log y / g (x / y) +
        3 * B * Real.log (x / y) / (Real.pi ^ 2 * h y) -
        (A * Real.log (Real.log y) / g (x / y)) *
          (1 - (1 / Real.log (Real.log y)) *
            (0.583 * B * g (x / y) / (A * h y) + B / (2 * h y) + g (x / y) / (2 * A * x)))) := by
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hA.ne', hx_pos.ne', hgxy_pos.ne', hhy_pos.ne', hloglogy_pos.ne', hpi0]
    ring
  linarith

private theorem el_marraki_lemma4_v2 {x y A B : ℝ} {g h : ℝ → ℝ}
    (hx1 : 1 ≤ x) (hy20 : Real.exp 20 ≤ y) (hxy1600 : 1600 ≤ x / y)
    (hA : 0 < A) (hB : 0 < B)
    (hg_pos : ∀ u, x / y ≤ u → 0 < g u) (hg_mono : MonotoneOn g (Set.Ici (x / y)))
    (hh_pos : ∀ v, y ≤ v → 0 < h v) (hh_mono : MonotoneOn h (Set.Ici y))
    (hM : ∀ u, x / y ≤ u → |M u| ≤ A * u / g u)
    (hrho : ∀ v, y ≤ v → |rho v| ≤ B * v / h v)
    (h1 : 1 / (2 * x) < 0.017 * B / h y)
    (h2 : 2.5 * A ≤ g (x / y)) :
    |N x| < 2 * x * (A * Real.log y / g (x / y) +
      3 * B * Real.log (x / y) / (Real.pi ^ 2 * h y) -
      (A * Real.log (Real.log y) / g (x / y)) *
        (1 - 0.8 * B * g (x / y) / (A * h y * Real.log (Real.log y)))) := by
  have hx_pos : 0 < x := by linarith
  have hlogy20 : 20 ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 20) hy20
    rwa [Real.log_exp] at this
  have hloglogy_pos : 0 < Real.log (Real.log y) := Real.log_pos (by linarith)
  have hgxy_pos : 0 < g (x / y) := hg_pos (x / y) le_rfl
  have hhy_pos : 0 < h y := hh_pos y le_rfl
  have hv1 := el_marraki_lemma4 hx1 hy20 hxy1600 hA hB hg_pos hg_mono hh_pos hh_mono hM hrho
  -- Compare the `k0` expressions
  have hk_bound : 0.583 * B * g (x / y) / (A * h y) + B / (2 * h y) + g (x / y) / (2 * A * x) <
      0.8 * B * g (x / y) / (A * h y) := by
    have hterm_x : g (x / y) / (2 * A * x) < 0.017 * B * g (x / y) / (A * h y) := by
      have hm := mul_lt_mul_of_pos_left h1 (by positivity : 0 < g (x / y) / A)
      have hlhs : g (x / y) / A * (1 / (2 * x)) = g (x / y) / (2 * A * x) := by ring
      have hrhs : g (x / y) / A * (0.017 * B / h y) = 0.017 * B * g (x / y) / (A * h y) := by ring
      linarith
    have hterm_B : B / (2 * h y) ≤ 0.2 * B * g (x / y) / (A * h y) := by
      have hm : 0.5 * A ≤ 0.2 * g (x / y) := by linarith
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ B / (A * h y))
      have hlhs : B / (A * h y) * (0.5 * A) = B / (2 * h y) := by field_simp; ring
      have hrhs : B / (A * h y) * (0.2 * g (x / y)) = 0.2 * B * g (x / y) / (A * h y) := by ring
      linarith
    have hsum_coef : 0.583 * B * g (x / y) / (A * h y) +
        0.017 * B * g (x / y) / (A * h y) + 0.2 * B * g (x / y) / (A * h y) =
        0.8 * B * g (x / y) / (A * h y) := by ring
    linarith
  have hfac_pos : 0 < 2 * x * (A * Real.log (Real.log y) / g (x / y)) := by positivity
  have hk0_le : 1 - 0.8 * B * g (x / y) / (A * h y * Real.log (Real.log y)) <
      1 - (1 / Real.log (Real.log y)) *
        (0.583 * B * g (x / y) / (A * h y) + B / (2 * h y) + g (x / y) / (2 * A * x)) := by
    have hdiv := div_lt_div_of_pos_right hk_bound hloglogy_pos
    have hrhs : 0.8 * B * g (x / y) / (A * h y) / Real.log (Real.log y) =
        0.8 * B * g (x / y) / (A * h y * Real.log (Real.log y)) := by ring
    have hlhs : (0.583 * B * g (x / y) / (A * h y) + B / (2 * h y) + g (x / y) / (2 * A * x)) /
        Real.log (Real.log y) =
        (1 / Real.log (Real.log y)) *
          (0.583 * B * g (x / y) / (A * h y) + B / (2 * h y) + g (x / y) / (2 * A * x)) := by ring
    linarith
  nlinarith

private theorem el_marraki_lemma4_drop_k0 {x y A B : ℝ} {g h : ℝ → ℝ}
    (hx1 : 1 ≤ x) (hy20 : Real.exp 20 ≤ y) (hxy1600 : 1600 ≤ x / y)
    (hA : 0 < A) (hB : 0 < B)
    (hg_pos : ∀ u, x / y ≤ u → 0 < g u) (hg_mono : MonotoneOn g (Set.Ici (x / y)))
    (hh_pos : ∀ v, y ≤ v → 0 < h v) (hh_mono : MonotoneOn h (Set.Ici y))
    (hM : ∀ u, x / y ≤ u → |M u| ≤ A * u / g u)
    (hrho : ∀ v, y ≤ v → |rho v| ≤ B * v / h v)
    (h1 : 1 / (2 * x) < 0.017 * B / h y)
    (h2 : 2.5 * A ≤ g (x / y))
    (hk0 : 0.8 * B * g (x / y) ≤ A * h y * Real.log (Real.log y)) :
    |N x| < 2 * x * (A * Real.log y / g (x / y) +
      3 * B * Real.log (x / y) / (Real.pi ^ 2 * h y)) := by
  have hx_pos : 0 < x := by linarith
  have hlogy20 : 20 ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 20) hy20
    rwa [Real.log_exp] at this
  have hloglogy_pos : 0 < Real.log (Real.log y) := Real.log_pos (by linarith)
  have hgxy_pos : 0 < g (x / y) := hg_pos (x / y) le_rfl
  have hhy_pos : 0 < h y := hh_pos y le_rfl
  have hv2 :=
    el_marraki_lemma4_v2 hx1 hy20 hxy1600 hA hB hg_pos hg_mono hh_pos hh_mono hM hrho h1 h2
  have hk0_nn : 0 ≤ 1 - 0.8 * B * g (x / y) / (A * h y * Real.log (Real.log y)) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hk0
  have hfac_nn : 0 ≤ 2 * x * (A * Real.log (Real.log y) / g (x / y)) := by positivity
  nlinarith

/-! ### Part 2: Proposition 5 & Lemma 6 (Power-of-log `N(x)` step) -/

/-- **Auxiliary envelope function in El Marraki's Proposition 5.** For real parameters
$A, B, \alpha, \beta, D, q$, defines
$$f(q) = \frac{2 A D}{(1 - q)^\alpha} + \frac{6 B}{\pi^2 D^\beta} (1 - q).$$ -/
@[expose] public noncomputable def elMarrakiF (A B α β D q : ℝ) : ℝ :=
  2 * A * D / (1 - q) ^ α + (6 * B / (Real.pi ^ 2 * D ^ β)) * (1 - q)

private lemma elMarrakiF_le_max {A B α β D q0 q : ℝ}
    (hα : 0 ≤ α) (hA : 0 < A) (hD : 0 < D)
    (hq_nn : 0 ≤ q) (hqq0 : q ≤ q0) (hq0_lt : q0 < 1) :
    elMarrakiF A B α β D q ≤ max (elMarrakiF A B α β D 0) (elMarrakiF A B α β D q0) := by
  by_cases hq_eq0 : q = 0
  · subst hq_eq0; exact le_max_left _ _
  by_cases hq_eqq0 : q = q0
  · subst hq_eqq0; exact le_max_right _ _
  have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq_eq0)
  have hq_lt : q < q0 := lt_of_le_of_ne hqq0 hq_eqq0
  let f : ℝ → ℝ := elMarrakiF A B α β D
  let f' : ℝ → ℝ := fun t =>
    2 * α * A * D / (1 - t) ^ (α + 1) - 6 * B / (Real.pi ^ 2 * D ^ β)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) q0, HasDerivAt f (f' t) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_id t).const_sub 1).congr_deriv (by ring)
    have hrpow : HasDerivAt (fun s : ℝ => (1 - s) ^ (-α))
        ((-α) * (1 - t) ^ (-α - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl h1mt.ne') (p := -α)).comp t hsub
    have hpart1 : HasDerivAt (fun s : ℝ => 2 * A * D / (1 - s) ^ α)
        (2 * α * A * D / (1 - t) ^ (α + 1)) t := by
      have hcm := hrpow.const_mul (2 * A * D)
      have hev : (fun s : ℝ => 2 * A * D / (1 - s) ^ α) =ᶠ[nhds t]
          (fun s : ℝ => 2 * A * D * (1 - s) ^ (-α)) := by
        filter_upwards [eventually_lt_nhds (lt_of_le_of_lt ht.2 hq0_lt)] with s hs
        rw [Real.rpow_neg (by linarith : 0 ≤ 1 - s), div_eq_mul_inv]
      have hneg : (1 - t) ^ (-α - 1) = ((1 - t) ^ (α + 1))⁻¹ := by
        rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg h1mt.le]
      exact (hcm.congr_of_eventuallyEq hev).congr_deriv (by rw [hneg]; ring)
    have hpart2 : HasDerivAt (fun s : ℝ => (6 * B / (Real.pi ^ 2 * D ^ β)) * (1 - s))
        (-(6 * B / (Real.pi ^ 2 * D ^ β))) t :=
      (hsub.const_mul (6 * B / (Real.pi ^ 2 * D ^ β))).congr_deriv (by ring)
    exact (hpart1.add hpart2).congr_deriv (by ring)
  have hf_cont_left : ContinuousOn f (Set.Icc 0 q) := fun t ht =>
    (hderiv t ⟨ht.1, ht.2.trans hq_lt.le⟩).continuousAt.continuousWithinAt
  have hf_cont_right : ContinuousOn f (Set.Icc q q0) := fun t ht =>
    (hderiv t ⟨hq_pos.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope f f' hq_pos hf_cont_left
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le.trans hq_lt.le⟩)
  obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope f f' hq_lt hf_cont_right
    (fun t ht => hderiv t ⟨hq_pos.le.trans ht.1.le, ht.2.le⟩)
  have hc1_le_c2 : c1 ≤ c2 := le_trans hc1.2.le hc2.1.le
  have h1mc2_pos : 0 < 1 - c2 := by linarith [hc2.2]
  have h1mc_le : 1 - c2 ≤ 1 - c1 := by linarith
  have hpow_le : (1 - c2) ^ (α + 1) ≤ (1 - c1) ^ (α + 1) :=
    Real.rpow_le_rpow h1mc2_pos.le h1mc_le (by linarith)
  have hf'_le : f' c1 ≤ f' c2 := by
    simp only [f']
    have hdiv : 2 * α * A * D / (1 - c1) ^ (α + 1) ≤ 2 * α * A * D / (1 - c2) ^ (α + 1) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos h1mc2_pos _) hpow_le
    linarith
  rw [hslope1, hslope2, sub_zero] at hf'_le
  have hq0_pos : 0 < q0 := by linarith
  have hdiff_pos : 0 < q0 - q := by linarith
  have hcross : (f q - f 0) * (q0 - q) ≤ (f q0 - f q) * q := by
    rwa [div_le_div_iff₀ hq_pos hdiff_pos] at hf'_le
  have hcomb : q0 * f q ≤ (q0 - q) * f 0 + q * f q0 := by linarith
  have hmax : (q0 - q) * f 0 + q * f q0 ≤ q0 * max (f 0) (f q0) := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (f 0) (f q0)) hdiff_pos.le
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (f 0) (f q0)) hq_pos.le
    linarith
  have hfinal : q0 * f q ≤ q0 * max (f 0) (f q0) := le_trans hcomb hmax
  exact le_of_mul_le_mul_left hfinal hq0_pos

/-- **El Marraki's power-of-logarithm step for $|N(x)|$.** Let $M$, $N$, $\rho$ be as in
`ElMarraki.Identities` and let `elMarrakiF` be the auxiliary function $f(q)$. Given
$0 \le \alpha < \beta$, $A, B > 0$, $D > 1$, $T > e$ with $\beta \le T$, $x \ge e^T$, and
bounds $|M(u)| \le A u / (\log u)^\alpha$ for $u \ge u_0$ and
$|\rho(v)| \le B v / (\log v)^\beta$ for $v \ge v_0$, together with the explicit threshold
conditions at $y = \exp(D (\log x)^{(\alpha+1)/(\beta+1)})$, we have
$|N(x)| < \max(f(0), f(D / T^{(\beta-\alpha)/(\beta+1)})) \cdot
  x / (\log x)^{(\alpha\beta-1)/(\beta+1)}$.

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Proposition 5 and Lemma 6, eq. (4.1). -/
public theorem el_marraki_prop5 {α β A B D u0 v0 T x : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α < β)
    (hA : 0 < A) (hB : 0 < B) (hD1 : 1 < D)
    (hM : ∀ u, u0 ≤ u → |M u| ≤ A * u / (Real.log u) ^ α)
    (hrho : ∀ v, v0 ≤ v → |rho v| ≤ B * v / (Real.log v) ^ β)
    (hTe : Real.exp 1 < T)
    (hTmin : 0.8 * B ≤ A * D ^ β * Real.log D * T ^ ((β - α) / (β + 1)))
    (hq0_lt : D / T ^ ((β - α) / (β + 1)) < 1)
    (hxT : Real.exp T ≤ x)
    (hy20 : Real.exp 20 ≤ Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1))))
    (hxy1600 : 1600 ≤ x / Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1))))
    (hu0 : u0 ≤ x / Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1))))
    (hv0 : v0 ≤ Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1))))
    (h1 : 1 / (2 * x) < 0.017 * B / (D * (Real.log x) ^ ((α + 1) / (β + 1))) ^ β)
    (h2 : 2.5 * A ≤ (Real.log (x / Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1))))) ^ α) :
    |N x| < max (elMarrakiF A B α β D 0) (elMarrakiF A B α β D (D / T ^ ((β - α) / (β + 1)))) *
      x / (Real.log x) ^ ((α * β - 1) / (β + 1)) := by
  set y : ℝ := Real.exp (D * (Real.log x) ^ ((α + 1) / (β + 1)))
  have hT_pos : 0 < T := lt_trans (Real.exp_pos 1) hTe
  have hD_pos : 0 < D := by linarith
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD1
  have hx_gt_e : Real.exp 1 < x :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (lt_trans (by linarith [Real.exp_one_gt_d9]) hTe)) hxT
  have hx1 : 1 ≤ x := by linarith [Real.exp_one_gt_d9]
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := Real.exp_pos _
  have hlogx_ge : T ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos T) hxT
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hT_pos hlogx_ge
  have hlogx_gt_e : Real.exp 1 < Real.log x := lt_of_lt_of_le hTe hlogx_ge
  have hlogy_eq : Real.log y = D * (Real.log x) ^ ((α + 1) / (β + 1)) := Real.log_exp _
  have hlogy_pos : 0 < Real.log y := by
    rw [hlogy_eq]; exact mul_pos hD_pos (Real.rpow_pos_of_pos hlogx_pos _)
  set q0 : ℝ := D / T ^ ((β - α) / (β + 1))
  set q : ℝ := Real.log y / Real.log x
  have hq_eq : q = D / (Real.log x) ^ ((β - α) / (β + 1)) := by
    simp only [q, hlogy_eq]
    have hexp : ((α + 1) / (β + 1) : ℝ) - 1 = -((β - α) / (β + 1)) := by field_simp; ring
    calc D * (Real.log x) ^ ((α + 1) / (β + 1)) / Real.log x
        = D * ((Real.log x) ^ ((α + 1) / (β + 1)) / (Real.log x) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = D * (Real.log x) ^ (((α + 1) / (β + 1)) - 1) := by rw [← Real.rpow_sub hlogx_pos]
      _ = D * (Real.log x) ^ (-((β - α) / (β + 1))) := by rw [hexp]
      _ = D / (Real.log x) ^ ((β - α) / (β + 1)) := by
        rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv]
  have hq_pos : 0 < q := div_pos hlogy_pos hlogx_pos
  have hq_le_q0 : q ≤ q0 := by
    rw [hq_eq]
    refine div_le_div_of_nonneg_left hD_pos.le (Real.rpow_pos_of_pos hT_pos _) ?_
    exact Real.rpow_le_rpow hT_pos.le hlogx_ge (by positivity)
  have h1mq_pos : 0 < 1 - q := by linarith
  have hlogxy_eq : Real.log (x / y) = (1 - q) * Real.log x := by
    rw [Real.log_div hx_pos.ne' hy_pos.ne']
    have hqy : Real.log y = q * Real.log x := by simp only [q]; field_simp
    linarith
  have hlogxy_pos : 0 < Real.log (x / y) := by rw [hlogxy_eq]; exact mul_pos h1mq_pos hlogx_pos
  -- Check `k0(x, y) ≥ 0` (Lemma 6)
  have hk0 : 0.8 * B * (Real.log (x / y)) ^ α ≤
      A * (Real.log y) ^ β * Real.log (Real.log y) := by
    have hloglogy_ge : Real.log D < Real.log (Real.log y) := by
      rw [hlogy_eq, Real.log_mul hD_pos.ne' (Real.rpow_pos_of_pos hlogx_pos _).ne',
          Real.log_rpow hlogx_pos]
      have hllx : 1 < Real.log (Real.log x) := by
        have := Real.log_lt_log (Real.exp_pos 1) hlogx_gt_e
        rwa [Real.log_exp] at this
      have hpos : 0 < (α + 1) / (β + 1) * Real.log (Real.log x) := by positivity
      linarith
    have h1mq_pow : (1 - q) ^ α ≤ 1 :=
      Real.rpow_le_one h1mq_pos.le (by linarith) hα
    have hlogxy_pow : (Real.log (x / y)) ^ α ≤ (Real.log x) ^ α := by
      rw [hlogxy_eq, Real.mul_rpow h1mq_pos.le hlogx_pos.le]
      nlinarith [Real.rpow_pos_of_pos hlogx_pos α]
    have hlogy_pow : (Real.log y) ^ β =
        D ^ β * (Real.log x) ^ (β * ((α + 1) / (β + 1))) := by
      rw [hlogy_eq, Real.mul_rpow hD_pos.le (Real.rpow_pos_of_pos hlogx_pos _).le,
          ← Real.rpow_mul hlogx_pos.le]
      congr 2; ring
    have hexp_diff : β * ((α + 1) / (β + 1)) = α + (β - α) / (β + 1) := by field_simp; ring
    have hlogx_split : (Real.log x) ^ (β * ((α + 1) / (β + 1))) =
        (Real.log x) ^ α * (Real.log x) ^ ((β - α) / (β + 1)) := by
      rw [hexp_diff, Real.rpow_add hlogx_pos]
    have hT_pow_le : T ^ ((β - α) / (β + 1)) ≤ (Real.log x) ^ ((β - α) / (β + 1)) :=
      Real.rpow_le_rpow hT_pos.le hlogx_ge (by positivity)
    have hRHS_ge : A * D ^ β * Real.log D * T ^ ((β - α) / (β + 1)) * (Real.log x) ^ α ≤
        A * (Real.log y) ^ β * Real.log (Real.log y) := by
      rw [hlogy_pow, hlogx_split]
      have h1 : A * D ^ β * Real.log D * T ^ ((β - α) / (β + 1)) ≤
          A * D ^ β * Real.log (Real.log y) * (Real.log x) ^ ((β - α) / (β + 1)) := by
        have hll_pos : 0 < Real.log (Real.log y) := lt_trans hlogD_pos hloglogy_ge
        have hp1 : A * D ^ β * Real.log D ≤ A * D ^ β * Real.log (Real.log y) := by
          nlinarith [mul_pos hA (Real.rpow_pos_of_pos hD_pos β)]
        exact mul_le_mul hp1 hT_pow_le (Real.rpow_pos_of_pos hT_pos _).le
          (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hlogx_pos α).le
      linarith
    calc 0.8 * B * (Real.log (x / y)) ^ α
        ≤ 0.8 * B * (Real.log x) ^ α := by nlinarith
      _ ≤ (A * D ^ β * Real.log D * T ^ ((β - α) / (β + 1))) * (Real.log x) ^ α := by
          exact mul_le_mul_of_nonneg_right hTmin (Real.rpow_pos_of_pos hlogx_pos α).le
      _ ≤ A * (Real.log y) ^ β * Real.log (Real.log y) := hRHS_ge
  -- Apply Lemma 4 (drop k0) with `g(u) = (log u)^α` and `h(v) = (log v)^β`
  have hlem4 := el_marraki_lemma4_drop_k0 (g := fun u => (Real.log u) ^ α)
    (h := fun v => (Real.log v) ^ β) hx1 hy20 hxy1600 hA hB
    (fun u hu => Real.rpow_pos_of_pos (Real.log_pos (by linarith)) α)
    (fun u₁ hu₁ u₂ hu₂ hle => Real.rpow_le_rpow (Real.log_pos (by linarith [Set.mem_Ici.mp hu₁])).le
      (Real.log_le_log (by linarith [Set.mem_Ici.mp hu₁]) hle) hα)
    (fun v hv => Real.rpow_pos_of_pos (Real.log_pos (by
      have : Real.exp 1 < Real.exp 20 := Real.exp_lt_exp.mpr (by norm_num)
      linarith [Real.exp_one_gt_d9])) β)
    (fun v₁ hv₁ v₂ hv₂ hle => Real.rpow_le_rpow
      (Real.log_pos (by
        have : Real.exp 1 < Real.exp 20 := Real.exp_lt_exp.mpr (by norm_num)
        linarith [Real.exp_one_gt_d9, Set.mem_Ici.mp hv₁])).le
      (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 20) (hy20.trans (Set.mem_Ici.mp hv₁))) hle)
      hβ.le)
    (fun u hu => hM u (hu0.trans hu))
    (fun v hv => hrho v (hv0.trans hv))
    (by rwa [hlogy_eq]) h2 hk0
  -- Rewrite the RHS of Lemma 4 in terms of `elMarrakiF A B α β D q`
  set a : ℝ := (α * β - 1) / (β + 1)
  have hterm1_eq : 2 * A * Real.log y / (Real.log (x / y)) ^ α =
      (2 * A * D / (1 - q) ^ α) / (Real.log x) ^ a := by
    rw [hlogy_eq, hlogxy_eq, Real.mul_rpow h1mq_pos.le hlogx_pos.le]
    have hexp : (α + 1) / (β + 1) - α = -a := by simp only [a]; field_simp; ring
    have hpow : (Real.log x) ^ ((α + 1) / (β + 1)) / (Real.log x) ^ α = ((Real.log x) ^ a)⁻¹ := by
      rw [← Real.rpow_sub hlogx_pos, hexp, Real.rpow_neg hlogx_pos.le]
    calc 2 * A * (D * (Real.log x) ^ ((α + 1) / (β + 1))) / ((1 - q) ^ α * (Real.log x) ^ α)
        = (2 * A * D / (1 - q) ^ α) * ((Real.log x) ^ ((α + 1) / (β + 1)) / (Real.log x) ^ α) := by
          ring
      _ = (2 * A * D / (1 - q) ^ α) / (Real.log x) ^ a := by rw [hpow, ← div_eq_mul_inv]
  have hterm2_eq : 2 * (3 * B * Real.log (x / y) / (Real.pi ^ 2 * (Real.log y) ^ β)) =
      ((6 * B / (Real.pi ^ 2 * D ^ β)) * (1 - q)) / (Real.log x) ^ a := by
    rw [hlogxy_eq, hlogy_eq, Real.mul_rpow hD_pos.le (Real.rpow_pos_of_pos hlogx_pos _).le,
        ← Real.rpow_mul hlogx_pos.le]
    have hexp : 1 - (α + 1) / (β + 1) * β = -a := by simp only [a]; field_simp; ring
    have hpow : Real.log x / (Real.log x) ^ ((α + 1) / (β + 1) * β) = ((Real.log x) ^ a)⁻¹ := by
      rw [← Real.rpow_neg hlogx_pos.le, ← hexp, Real.rpow_sub hlogx_pos, Real.rpow_one]
    calc 2 * (3 * B * ((1 - q) * Real.log x) /
            (Real.pi ^ 2 * (D ^ β * (Real.log x) ^ ((α + 1) / (β + 1) * β))))
        = ((6 * B / (Real.pi ^ 2 * D ^ β)) * (1 - q)) *
            (Real.log x / (Real.log x) ^ ((α + 1) / (β + 1) * β)) := by ring
      _ = ((6 * B / (Real.pi ^ 2 * D ^ β)) * (1 - q)) / (Real.log x) ^ a := by
          rw [hpow, ← div_eq_mul_inv]
  have hrhs_eq : 2 * x * (A * Real.log y / (Real.log (x / y)) ^ α +
      3 * B * Real.log (x / y) / (Real.pi ^ 2 * (Real.log y) ^ β)) =
      elMarrakiF A B α β D q * x / (Real.log x) ^ a := by
    have hcomb : 2 * A * Real.log y / (Real.log (x / y)) ^ α +
        2 * (3 * B * Real.log (x / y) / (Real.pi ^ 2 * (Real.log y) ^ β)) =
        elMarrakiF A B α β D q / (Real.log x) ^ a := by
      rw [hterm1_eq, hterm2_eq, ← add_div]; rfl
    calc 2 * x * (A * Real.log y / (Real.log (x / y)) ^ α +
            3 * B * Real.log (x / y) / (Real.pi ^ 2 * (Real.log y) ^ β))
        = x * (2 * A * Real.log y / (Real.log (x / y)) ^ α +
            2 * (3 * B * Real.log (x / y) / (Real.pi ^ 2 * (Real.log y) ^ β))) := by ring
      _ = x * (elMarrakiF A B α β D q / (Real.log x) ^ a) := by rw [hcomb]
      _ = elMarrakiF A B α β D q * x / (Real.log x) ^ a := by ring
  rw [hrhs_eq] at hlem4
  have hfle := elMarrakiF_le_max (B := B) (β := β) hα hA hD_pos hq_pos.le hq_le_q0 hq0_lt
  have hscale : elMarrakiF A B α β D q * x / (Real.log x) ^ a ≤
      max (elMarrakiF A B α β D 0) (elMarrakiF A B α β D q0) * x / (Real.log x) ^ a :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfle hx_pos.le)
      (Real.rpow_pos_of_pos hlogx_pos a).le
  exact lt_of_lt_of_le hlem4 hscale

/-! ### Part 3: Proposition 7 (Stieltjes `N(x) → M(x)` upgrade) -/

-- Helper: `u ↦ (log u)^p / u^c` is antitone on `[exp T, ∞)` for `0 < p`, `0 < c`, `p ≤ c * T`.
public lemma antitoneOn_log_rpow_div_rpow {p c T : ℝ} (hp : 0 < p) (hc : 0 < c) (hT : p ≤ c * T) :
    AntitoneOn (fun u : ℝ => (Real.log u) ^ p / u ^ c) (Set.Ici (Real.exp T)) := by
  have hT_pos : 0 < T := by nlinarith
  have hder : ∀ u : ℝ, Real.exp T < u →
      HasDerivAt (fun t : ℝ => (Real.log t) ^ p / t ^ c)
        (((Real.log u) ^ (p - 1) * u ^ (-c - 1)) * (p - c * Real.log u)) u := by
    intro u hu
    have hu_pos : 0 < u := lt_trans (Real.exp_pos T) hu
    have hlogu_gt : T < Real.log u := by
      have := Real.log_lt_log (Real.exp_pos T) hu
      rwa [Real.log_exp] at this
    have hlogu_pos : 0 < Real.log u := lt_trans hT_pos hlogu_gt
    have h1 : HasDerivAt (fun t : ℝ => (Real.log t) ^ p)
        (p * (Real.log u) ^ (p - 1) * u⁻¹) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hlogu_pos.ne') (p := p)).comp u
        (Real.hasDerivAt_log hu_pos.ne')
    have h2 : HasDerivAt (fun t : ℝ => t ^ (-c)) ((-c) * u ^ (-c - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne') (p := -c)
    have hmul := h1.mul h2
    have hev : (fun t : ℝ => (Real.log t) ^ p / t ^ c) =ᶠ[nhds u]
        (fun t : ℝ => (Real.log t) ^ p * t ^ (-c)) := by
      filter_upwards [eventually_gt_nhds hu_pos] with t ht
      rw [Real.rpow_neg ht.le, div_eq_mul_inv]
    have hu_split : u⁻¹ * u ^ (-c) = u ^ (-c - 1) := by
      rw [show u⁻¹ = u ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hu_pos]
      congr 1; ring
    have hl_split : (Real.log u) ^ p = (Real.log u) ^ (p - 1) * Real.log u := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hlogu_pos, Real.rpow_one]
    refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
    calc p * (Real.log u) ^ (p - 1) * u⁻¹ * u ^ (-c) +
            (Real.log u) ^ p * ((-c) * u ^ (-c - 1))
        = p * (Real.log u) ^ (p - 1) * (u⁻¹ * u ^ (-c)) +
            ((Real.log u) ^ (p - 1) * Real.log u) * ((-c) * u ^ (-c - 1)) := by
          rw [← hl_split]; ring
      _ = ((Real.log u) ^ (p - 1) * u ^ (-c - 1)) * (p - c * Real.log u) := by
          rw [hu_split]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp T)) ?_ ?_ ?_
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos T) (Set.mem_Ici.mp hu)
    have hlogu_pos : 0 < Real.log u := by
      have := Real.log_le_log (Real.exp_pos T) (Set.mem_Ici.mp hu)
      rw [Real.log_exp] at this; linarith
    have h1 : ContinuousAt (fun t : ℝ => (Real.log t) ^ p) u :=
      (Real.continuousAt_rpow_const (Real.log u) p (Or.inl hlogu_pos.ne')).comp
        (Real.continuousAt_log hu_pos.ne')
    have h2 : ContinuousAt (fun t : ℝ => t ^ c) u :=
      Real.continuousAt_rpow_const u c (Or.inl hu_pos.ne')
    exact (h1.div h2 (Real.rpow_pos_of_pos hu_pos c).ne').continuousWithinAt
  · intro u hu
    exact (hder u (by simpa [interior_Ici] using hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu_gt : Real.exp T < u := by simpa [interior_Ici] using hu
    have hu_pos : 0 < u := lt_trans (Real.exp_pos T) hu_gt
    have hlogu_gt : T < Real.log u := by
      have := Real.log_lt_log (Real.exp_pos T) hu_gt
      rwa [Real.log_exp] at this
    have hlogu_pos : 0 < Real.log u := lt_trans hT_pos hlogu_gt
    rw [(hder u hu_gt).deriv]
    have hfac_pos : 0 < (Real.log u) ^ (p - 1) * u ^ (-c - 1) :=
      mul_pos (Real.rpow_pos_of_pos hlogu_pos _) (Real.rpow_pos_of_pos hu_pos _)
    have hneg : p - c * Real.log u ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos hfac_pos.le hneg

/-- **Stieltjes upgrade from $|N(u)|$ to $|M(x)|$ (power-of-logarithm form).** Let $M$ and $N$
be as in `ElMarraki.Identities`. For real $a > -1$, $C > 1$, $K_C \ge 0$,
$\varepsilon_0, \varepsilon > 0$, $T$ with $\log C \le 0.9 T$ and $10(a + 1) \le T$, and
$x \ge e^T$, assuming $|M(C)| \le K_C C$, $|N(u)| \le \varepsilon_0 u / (\log u)^a$ for
$u \ge C$, and $|N(u)| \le \varepsilon u / (\log u)^a$ for $u \ge e^T$, bounds $|M(x)|$ by an
explicit multiple of $x / (\log x)^{a + 1}$.

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Proposition 7, eq. (4.4). -/
public theorem el_marraki_prop7 {a C K_C eps0 eps T x : ℝ}
    (ha : -1 < a) (hC : 1 < C) (hKC : 0 ≤ K_C) (heps0 : 0 < eps0) (_heps : 0 < eps)
    (hCT : Real.log C ≤ 0.9 * T) (haT : 10 * (a + 1) ≤ T)
    (hMC : |M C| ≤ K_C * C)
    (hN_C : ∀ u, C ≤ u → |N u| ≤ eps0 * u / (Real.log u) ^ a)
    (hN_T : ∀ u, Real.exp T ≤ u → |N u| ≤ eps * u / (Real.log u) ^ a)
    (hxT : Real.exp T ≤ x) :
    |M x| ≤
      (eps + (K_C + eps0 / (Real.log C) ^ (a + 1)) * (C * T ^ (a + 1) / Real.exp T) +
        eps0 * T ^ (a + 1) / ((Real.log C) ^ (a + 2) * Real.exp (T / 10)) +
        eps0 / (T * (0.9 : ℝ) ^ (a + 2))) * x / (Real.log x) ^ (a + 1) := by
  have ha1 : 0 < a + 1 := by linarith
  have ha2 : 0 < a + 2 := by linarith
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC
  have hT_pos : 0 < T := by linarith
  have hlogx_ge : T ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos T) hxT
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hT_pos hlogx_ge
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos T) hxT
  have hx_gt1 : 1 < x := by
    have h1 : Real.exp 0 < Real.exp T := Real.exp_lt_exp.mpr hT_pos
    rw [Real.exp_zero] at h1
    exact lt_of_lt_of_le h1 hxT
  set x9 : ℝ := x ^ (9 / 10 : ℝ)
  have hC_le_x9 : C ≤ x9 := by
    have h1 : Real.log C ≤ Real.log x9 := by
      simp only [x9]; rw [Real.log_rpow hx_pos]; linarith
    have hC0 : 0 < C := by linarith
    have hx9_pos : 0 < x9 := Real.rpow_pos_of_pos hx_pos _
    rw [← Real.exp_log hC0, ← Real.exp_log hx9_pos]
    exact Real.exp_le_exp.mpr h1
  have hx9_le_x : x9 ≤ x := by
    simpa [x9] using Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by norm_num : (9 / 10 : ℝ) ≤ 1)
  have hCx : C ≤ x := le_trans hC_le_x9 hx9_le_x
  -- Apply eq. (3.5)
  have heq35 := el_marraki_eq35 hC hCx
  have hN_meas : Measurable N :=
    (measurable_of_countable (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, (μ n : ℝ) * Real.log n)).comp
      measurable_natFloor
  have hcont_ub : ContinuousOn (fun u : ℝ => eps0 / (Real.log u) ^ (a + 2)) (Set.Icc C x) := by
    intro u hu
    have hu1 : 1 < u := lt_of_lt_of_le hC hu.1
    have hu0 : 0 < u := by linarith
    have hlogu : 0 < Real.log u := Real.log_pos hu1
    have hden : ContinuousAt (fun t : ℝ => (Real.log t) ^ (a + 2)) u :=
      (Real.continuousAt_rpow_const (Real.log u) (a + 2) (Or.inl hlogu.ne')).comp
        (Real.continuousAt_log hu0.ne')
    exact (continuousAt_const.div hden (Real.rpow_pos_of_pos hlogu _).ne').continuousWithinAt
  have hint_ub : IntegrableOn (fun u : ℝ => eps0 / (Real.log u) ^ (a + 2)) (Set.Ioc C x) :=
    hcont_ub.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_N : IntegrableOn (fun u : ℝ => N u / (u * (Real.log u) ^ 2)) (Set.Ioc C x) := by
    refine hint_ub.mono'
      (hN_meas.div (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huC : C ≤ u := hu.1.le
    have hu1 : 1 < u := lt_of_lt_of_le hC huC
    have hu0 : 0 < u := by linarith
    have hlogu : 0 < Real.log u := Real.log_pos hu1
    have hden_pos : 0 < u * (Real.log u) ^ 2 := mul_pos hu0 (sq_pos_of_pos hlogu)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have hNu := hN_C u huC
    have hpow : (Real.log u) ^ a * (Real.log u) ^ 2 = (Real.log u) ^ (a + 2) := by
      rw [show (Real.log u) ^ 2 = (Real.log u) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hlogu]
    calc |N u| / (u * (Real.log u) ^ 2)
        ≤ (eps0 * u / (Real.log u) ^ a) / (u * (Real.log u) ^ 2) :=
          div_le_div_of_nonneg_right hNu hden_pos.le
      _ = eps0 / ((Real.log u) ^ a * (Real.log u) ^ 2) := by field_simp
      _ = eps0 / (Real.log u) ^ (a + 2) := by rw [hpow]
  have hint_abs_le : |∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2)| ≤
      ∫ u in Set.Ioc C x, eps0 / (Real.log u) ^ (a + 2) := by
    calc |∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2)|
        = ‖∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Set.Ioc C x, ‖N u / (u * (Real.log u) ^ 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioc C x, eps0 / (Real.log u) ^ (a + 2) := by
          refine setIntegral_mono_on hint_N.norm hint_ub measurableSet_Ioc fun u hu => ?_
          have huC : C ≤ u := hu.1.le
          have hu1 : 1 < u := lt_of_lt_of_le hC huC
          have hu0 : 0 < u := by linarith
          have hlogu : 0 < Real.log u := Real.log_pos hu1
          have hden_pos : 0 < u * (Real.log u) ^ 2 := mul_pos hu0 (sq_pos_of_pos hlogu)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
          have hpow : (Real.log u) ^ a * (Real.log u) ^ 2 = (Real.log u) ^ (a + 2) := by
            rw [show (Real.log u) ^ 2 = (Real.log u) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hlogu]
          calc |N u| / (u * (Real.log u) ^ 2)
              ≤ (eps0 * u / (Real.log u) ^ a) / (u * (Real.log u) ^ 2) :=
                div_le_div_of_nonneg_right (hN_C u huC) hden_pos.le
            _ = eps0 / ((Real.log u) ^ a * (Real.log u) ^ 2) := by field_simp
            _ = eps0 / (Real.log u) ^ (a + 2) := by rw [hpow]
  -- Split `∫_C^x eps0 / (log u)^{a+2} du` at `x9 = x^{9/10}`
  have hint_split : ∫ u in Set.Ioc C x, eps0 / (Real.log u) ^ (a + 2) ≤
      eps0 * x9 / (Real.log C) ^ (a + 2) + eps0 * x / (0.9 * Real.log x) ^ (a + 2) := by
    have hunion : Set.Ioc C x = Set.Ioc C x9 ∪ Set.Ioc x9 x :=
      (Set.Ioc_union_Ioc_eq_Ioc hC_le_x9 hx9_le_x).symm
    have hdisj : Disjoint (Set.Ioc C x9) (Set.Ioc x9 x) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hint1 : IntegrableOn (fun u : ℝ => eps0 / (Real.log u) ^ (a + 2)) (Set.Ioc C x9) :=
      hint_ub.mono_set (Set.Ioc_subset_Ioc_right hx9_le_x)
    have hint2 : IntegrableOn (fun u : ℝ => eps0 / (Real.log u) ^ (a + 2)) (Set.Ioc x9 x) :=
      hint_ub.mono_set (Set.Ioc_subset_Ioc_left hC_le_x9)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
    have hpart1 : ∫ u in Set.Ioc C x9, eps0 / (Real.log u) ^ (a + 2) ≤
        eps0 * x9 / (Real.log C) ^ (a + 2) := by
      have hc_int : IntegrableOn (fun _ : ℝ => eps0 / (Real.log C) ^ (a + 2)) (Set.Ioc C x9) :=
        integrableOn_const (by simp)
      have hle : ∫ u in Set.Ioc C x9, eps0 / (Real.log u) ^ (a + 2) ≤
          ∫ _u in Set.Ioc C x9, eps0 / (Real.log C) ^ (a + 2) := by
        refine setIntegral_mono_on hint1 hc_int measurableSet_Ioc fun u hu => ?_
        refine div_le_div_of_nonneg_left heps0.le (Real.rpow_pos_of_pos hlogC_pos _) ?_
        exact Real.rpow_le_rpow hlogC_pos.le (Real.log_le_log (by linarith) hu.1.le) ha2.le
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hC_le_x9] at hle
      have hpos : 0 ≤ eps0 / (Real.log C) ^ (a + 2) := by positivity
      have hsub : x9 - C ≤ x9 := by linarith
      calc ∫ u in Set.Ioc C x9, eps0 / (Real.log u) ^ (a + 2)
          ≤ (x9 - C) * (eps0 / (Real.log C) ^ (a + 2)) := hle
        _ ≤ x9 * (eps0 / (Real.log C) ^ (a + 2)) := mul_le_mul_of_nonneg_right hsub hpos
        _ = eps0 * x9 / (Real.log C) ^ (a + 2) := by ring
    have hpart2 : ∫ u in Set.Ioc x9 x, eps0 / (Real.log u) ^ (a + 2) ≤
        eps0 * x / (0.9 * Real.log x) ^ (a + 2) := by
      have hlogx9 : Real.log x9 = 0.9 * Real.log x := by
        simp only [x9]; rw [Real.log_rpow hx_pos]; norm_num
      have hlogx9_pos : 0 < 0.9 * Real.log x := by linarith
      have hc_int : IntegrableOn (fun _ : ℝ => eps0 / (0.9 * Real.log x) ^ (a +
        2)) (Set.Ioc x9 x) :=
        integrableOn_const (by simp)
      have hle : ∫ u in Set.Ioc x9 x, eps0 / (Real.log u) ^ (a + 2) ≤
          ∫ _u in Set.Ioc x9 x, eps0 / (0.9 * Real.log x) ^ (a + 2) := by
        refine setIntegral_mono_on hint2 hc_int measurableSet_Ioc fun u hu => ?_
        refine div_le_div_of_nonneg_left heps0.le (Real.rpow_pos_of_pos hlogx9_pos _) ?_
        rw [← hlogx9]
        exact Real.rpow_le_rpow (by linarith)
          (Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hu.1.le) ha2.le
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx9_le_x] at hle
      have hpos : 0 ≤ eps0 / (0.9 * Real.log x) ^ (a + 2) := by positivity
      have hsub : x - x9 ≤ x := by linarith [Real.rpow_pos_of_pos hx_pos (9 / 10 : ℝ)]
      calc ∫ u in Set.Ioc x9 x, eps0 / (Real.log u) ^ (a + 2)
          ≤ (x - x9) * (eps0 / (0.9 * Real.log x) ^ (a + 2)) := hle
        _ ≤ x * (eps0 / (0.9 * Real.log x) ^ (a + 2)) := mul_le_mul_of_nonneg_right hsub hpos
        _ = eps0 * x / (0.9 * Real.log x) ^ (a + 2) := by ring
    linarith
  -- Assemble `|M x|` bound before factoring out `x / (log x)^{a+1}`
  have hNC_div : |N C| / Real.log C ≤ (eps0 / (Real.log C) ^ (a + 1)) * C := by
    have h1 := hN_C C le_rfl
    have hpow : (Real.log C) ^ a * Real.log C = (Real.log C) ^ (a + 1) := by
      rw [Real.rpow_add hlogC_pos, Real.rpow_one]
    calc |N C| / Real.log C
        ≤ (eps0 * C / (Real.log C) ^ a) / Real.log C :=
          div_le_div_of_nonneg_right h1 hlogC_pos.le
      _ = (eps0 / ((Real.log C) ^ a * Real.log C)) * C := by ring
      _ = (eps0 / (Real.log C) ^ (a + 1)) * C := by rw [hpow]
  have hNx_div : |N x| / Real.log x ≤ eps * x / (Real.log x) ^ (a + 1) := by
    have h1 := hN_T x hxT
    have hpow : (Real.log x) ^ a * Real.log x = (Real.log x) ^ (a + 1) := by
      rw [Real.rpow_add hlogx_pos, Real.rpow_one]
    calc |N x| / Real.log x
        ≤ (eps * x / (Real.log x) ^ a) / Real.log x :=
          div_le_div_of_nonneg_right h1 hlogx_pos.le
      _ = eps * x / ((Real.log x) ^ a * Real.log x) := by ring
      _ = eps * x / (Real.log x) ^ (a + 1) := by rw [hpow]
  have hM_bound : |M x| ≤ (K_C + eps0 / (Real.log C) ^ (a + 1)) * C +
      eps * x / (Real.log x) ^ (a + 1) +
      eps0 * x9 / (Real.log C) ^ (a + 2) +
      eps0 * x / (0.9 * Real.log x) ^ (a + 2) := by
    have htri : |M x| ≤ |M C| + |N C| / Real.log C + |N x| / Real.log x +
        |∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2)| := by
      rw [heq35]
      have h1 := abs_add_le (M C - N C / Real.log C + N x / Real.log x)
        (∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2))
      have h2 := abs_add_le (M C - N C / Real.log C) (N x / Real.log x)
      have h3 := abs_sub (M C) (N C / Real.log C)
      rw [abs_div, abs_of_pos hlogC_pos] at h3
      rw [abs_div, abs_of_pos hlogx_pos] at h2
      linarith
    linarith
  -- Apply antitone bounds at `x ≥ exp T`
  have hanti1 : (Real.log x) ^ (a + 1) / x ≤ T ^ (a + 1) / Real.exp T := by
    have h := antitoneOn_log_rpow_div_rpow ha1 one_pos (by linarith)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxT) hxT
    simpa [Real.log_exp, Real.rpow_one] using h
  have hanti2 : (Real.log x) ^ (a + 1) / x ^ (1 / 10 : ℝ) ≤ T ^ (a + 1) / Real.exp (T / 10) := by
    have h := antitoneOn_log_rpow_div_rpow ha1 (by norm_num : (0 : ℝ) < 1 / 10) (by linarith)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxT) hxT
    have hexp : (Real.exp T) ^ (1 / 10 : ℝ) = Real.exp (T / 10) := by
      rw [← Real.exp_mul]; ring_nf
    dsimp only at h
    rw [Real.log_exp, hexp] at h
    exact h
  have hfac_pos : 0 < x / (Real.log x) ^ (a + 1) :=
    div_pos hx_pos (Real.rpow_pos_of_pos hlogx_pos _)
  -- Compare each of the 4 terms with `(x / (log x)^{a+1}) * (...)`
  have hB1 : (K_C + eps0 / (Real.log C) ^ (a + 1)) * C ≤
      ((K_C + eps0 / (Real.log C) ^ (a + 1)) * (C * T ^ (a + 1) / Real.exp T)) *
        x / (Real.log x) ^ (a + 1) := by
    have hcoef_nn : 0 ≤ (K_C + eps0 / (Real.log C) ^ (a + 1)) * C := by positivity
    have h1 := mul_le_mul_of_nonneg_left hanti1 hcoef_nn
    have h2 := mul_le_mul_of_nonneg_right h1 hfac_pos.le
    have hlhs : ((K_C + eps0 / (Real.log C) ^ (a + 1)) * C) * ((Real.log x) ^ (a + 1) / x) *
        (x / (Real.log x) ^ (a + 1)) = (K_C + eps0 / (Real.log C) ^ (a + 1)) * C := by
      have hlp : (Real.log x) ^ (a + 1) ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos _).ne'
      field_simp
    have hrhs : ((K_C + eps0 / (Real.log C) ^ (a + 1)) * C) * (T ^ (a + 1) / Real.exp T) *
        (x / (Real.log x) ^ (a + 1)) =
        ((K_C + eps0 / (Real.log C) ^ (a + 1)) * (C * T ^ (a + 1) / Real.exp T)) *
          x / (Real.log x) ^ (a + 1) := by ring
    linarith
  have hB2 : eps0 * x9 / (Real.log C) ^ (a + 2) ≤
      (eps0 * T ^ (a + 1) / ((Real.log C) ^ (a + 2) * Real.exp (T / 10))) *
        x / (Real.log x) ^ (a + 1) := by
    have hcoef_nn : 0 ≤ eps0 / (Real.log C) ^ (a + 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hanti2 hcoef_nn
    have h2 := mul_le_mul_of_nonneg_right h1 hfac_pos.le
    have hx9_eq : x / x ^ (1 / 10 : ℝ) = x9 := by
      have hm : x9 * x ^ (1 / 10 : ℝ) = x := by
        simp only [x9]; rw [← Real.rpow_add hx_pos]; norm_num
      exact (eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne').mpr hm |>.symm
    have hlhs : (eps0 / (Real.log C) ^ (a + 2)) * ((Real.log x) ^ (a + 1) / x ^ (1 / 10 : ℝ)) *
        (x / (Real.log x) ^ (a + 1)) = eps0 * x9 / (Real.log C) ^ (a + 2) := by
      have hlp : (Real.log x) ^ (a + 1) ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos _).ne'
      rw [← hx9_eq]
      field_simp
    have hrhs : (eps0 / (Real.log C) ^ (a + 2)) * (T ^ (a + 1) / Real.exp (T / 10)) *
        (x / (Real.log x) ^ (a + 1)) =
        (eps0 * T ^ (a + 1) / ((Real.log C) ^ (a + 2) * Real.exp (T / 10))) *
          x / (Real.log x) ^ (a + 1) := by ring
    linarith
  have hB3 : eps0 * x / (0.9 * Real.log x) ^ (a + 2) ≤
      (eps0 / (T * (0.9 : ℝ) ^ (a + 2))) * x / (Real.log x) ^ (a + 1) := by
    have hpow : (0.9 * Real.log x) ^ (a + 2) =
        (0.9 : ℝ) ^ (a + 2) * (Real.log x) ^ (a + 1) * Real.log x := by
      rw [Real.mul_rpow (by norm_num) hlogx_pos.le,
          show a + 2 = (a + 1) + 1 by ring, Real.rpow_add hlogx_pos, Real.rpow_one]
      ring
    rw [hpow]
    have hinv : 1 / Real.log x ≤ 1 / T := one_div_le_one_div_of_le hT_pos hlogx_ge
    have hc_nn : 0 ≤ eps0 * x / ((0.9 : ℝ) ^ (a + 2) * (Real.log x) ^ (a + 1)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hinv hc_nn
    have hlhs : eps0 * x / ((0.9 : ℝ) ^ (a + 2) * (Real.log x) ^ (a + 1)) * (1 / Real.log x) =
        eps0 * x / ((0.9 : ℝ) ^ (a + 2) * (Real.log x) ^ (a + 1) * Real.log x) := by ring
    have hrhs : eps0 * x / ((0.9 : ℝ) ^ (a + 2) * (Real.log x) ^ (a + 1)) * (1 / T) =
        (eps0 / (T * (0.9 : ℝ) ^ (a + 2))) * x / (Real.log x) ^ (a + 1) := by ring
    linarith
  calc |M x|
      ≤ (K_C + eps0 / (Real.log C) ^ (a + 1)) * C +
          eps * x / (Real.log x) ^ (a + 1) +
          eps0 * x9 / (Real.log C) ^ (a + 2) +
          eps0 * x / (0.9 * Real.log x) ^ (a + 2) := hM_bound
    _ ≤ ((K_C + eps0 / (Real.log C) ^ (a + 1)) * (C * T ^ (a + 1) / Real.exp T)) *
          x / (Real.log x) ^ (a + 1) +
          eps * x / (Real.log x) ^ (a + 1) +
          (eps0 * T ^ (a + 1) / ((Real.log C) ^ (a + 2) * Real.exp (T / 10))) *
            x / (Real.log x) ^ (a + 1) +
          (eps0 / (T * (0.9 : ℝ) ^ (a + 2))) * x / (Real.log x) ^ (a + 1) := by linarith
    _ = (eps + (K_C + eps0 / (Real.log C) ^ (a + 1)) * (C * T ^ (a + 1) / Real.exp T) +
          eps0 * T ^ (a + 1) / ((Real.log C) ^ (a + 2) * Real.exp (T / 10)) +
          eps0 / (T * (0.9 : ℝ) ^ (a + 2))) * x / (Real.log x) ^ (a + 1) := by ring

/-! ### Part 4: Section 5 Pure-ZFR Transfer (Propositions 8, 9, 10) -/

private lemma two_mul_log_lt {t : ℝ} (ht : 0 < t) : 2 * Real.log t < t := by
  have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < t / 2)
  rw [Real.log_div ht.ne' (by norm_num)] at h1
  linarith [Real.log_two_lt_d9]

private lemma log_lt_rpow_two_fifths {t : ℝ} (ht : 0 < t) :
    Real.log t < t ^ (2 / 5 : ℝ) := by
  set u : ℝ := t ^ (2 / 5 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hlogu : Real.log t = (5 / 2 : ℝ) * Real.log u := by
    simp only [u]; rw [Real.log_rpow ht]; ring
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (2 / 5 : ℝ) * u)
  rw [Real.log_mul (by norm_num) hu.ne'] at h1
  have hlog25 : -1 < Real.log (2 / 5 : ℝ) := by
    have he : (1 : ℝ) / Real.exp 1 < 2 / 5 := by
      rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hlt := Real.log_lt_log (by positivity) he
    rw [Real.log_div one_ne_zero (Real.exp_pos 1).ne', Real.log_one, Real.log_exp] at hlt
    linarith
  linarith

private lemma log_ge_pade {s : ℝ} (hs : 1 ≤ s) :
    2 * (s - 1) / (s + 1) ≤ Real.log s := by
  let g : ℝ → ℝ := fun u => Real.log u - 2 * (u - 1) / (u + 1)
  have hder : ∀ u : ℝ, 0 < u → HasDerivAt g (1 / u - 4 / (u + 1) ^ 2) u := by
    intro u hu
    have hu1 : u + 1 ≠ 0 := by linarith
    have h1 : HasDerivAt Real.log (1 / u) u := by
      simpa [one_div] using Real.hasDerivAt_log hu.ne'
    have h2 : HasDerivAt (fun x : ℝ => 2 * (x - 1) / (x + 1)) (4 / (u + 1) ^ 2) u := by
      have hnum : HasDerivAt (fun x : ℝ => 2 * (x - 1)) 2 u := by
        simpa using ((hasDerivAt_id u).sub_const 1).const_mul 2
      have hden : HasDerivAt (fun x : ℝ => x + 1) 1 u := (hasDerivAt_id u).add_const 1
      convert hnum.div hden hu1 using 1; ring
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro u hu
      have hu1 : 1 ≤ u := Set.mem_Ici.mp hu
      have hu0 : 0 < u := by linarith
      have hden_ne : u + 1 ≠ 0 := by linarith
      exact ((Real.continuousAt_log hu0.ne').sub
        ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
          (continuousAt_id.add continuousAt_const) hden_ne)).continuousWithinAt
    · intro u hu
      have hu1 : 1 < u := by simpa [interior_Ici] using hu
      exact (hder u (by linarith)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu1 : 1 < u := by simpa [interior_Ici] using hu
      rw [(hder u (by linarith)).deriv]
      have hpos : 0 < u * (u + 1) ^ 2 := by positivity
      have heq : 1 / u - 4 / (u + 1) ^ 2 = (u - 1) ^ 2 / (u * (u + 1) ^ 2) := by
        field_simp; ring
      rw [heq]; positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  simp only [g, Real.log_one, sub_self, mul_zero, zero_div] at h0
  linarith

private lemma sub_log_sq_lt_exp_half {s : ℝ} (hs : 1 ≤ s) :
    (s - Real.log s) ^ 2 < Real.exp (s / 2) := by
  have hs0 : 0 < s := by linarith
  have hsub_pos : 0 < s - Real.log s := by
    have := Real.log_le_sub_one_of_pos hs0; linarith
  suffices hmain : s - Real.log s < Real.exp (s / 4) by
    have hsq := mul_lt_mul hmain hmain.le hsub_pos (Real.exp_pos _).le
    rw [← sq, ← Real.exp_add] at hsq
    simpa [show s / 4 + s / 4 = s / 2 by ring] using hsq
  -- Helper: degree-4 Taylor lower bound on `exp (u / 4)` for `u ≥ 0`
  have hexp_deg4 : ∀ u : ℝ, 0 ≤ u →
      1 + u / 4 + u ^ 2 / 32 + u ^ 3 / 384 + u ^ 4 / 6144 ≤ Real.exp (u / 4) := by
    intro u hu
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u / 4) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, zero_add] at hsum
    linarith
  by_cases hs3 : s ≤ 3
  · -- Case 1: `s ∈ [1, 3]` via Padé `log s ≥ 2(s-1)/(s+1)` + degree-4 Taylor
    have hpade := log_ge_pade hs
    have htay := hexp_deg4 s hs0.le
    set t : ℝ := s - 1
    have ht0 : 0 ≤ t := by linarith
    have ht2 : t ≤ 2 := by linarith
    have hsp1 : 0 < s + 1 := by linarith
    have hpoly : 0 < (1 + s / 4 + s ^ 2 / 32 + s ^ 3 / 384 + s ^ 4 / 6144 +
        2 * (s - 1) / (s + 1) - s) * (6144 * (s + 1)) := by
      have hid : (1 + s / 4 + s ^ 2 / 32 + s ^ 3 / 384 + s ^ 4 / 6144 +
          2 * (s - 1) / (s + 1) - s) * (6144 * (s + 1)) =
          (3490 * (1 - t / 2) + 148 * (t / 2) + 3680 * t * (2 - t)) +
          286 * t ^ 3 + 22 * t ^ 4 + t ^ 5 := by
        have hs_eq : s = 1 + t := by simp [t]
        field_simp [hsp1.ne']; rw [hs_eq]; ring
      rw [hid]
      have hquad : 0 < 3490 * (1 - t / 2) + 148 * (t / 2) + 3680 * t * (2 - t) := by nlinarith
      have hhigh : 0 ≤ 286 * t ^ 3 + 22 * t ^ 4 + t ^ 5 := by positivity
      linarith
    have hpos_diff : 0 < 1 + s / 4 + s ^ 2 / 32 + s ^ 3 / 384 + s ^ 4 / 6144 +
        2 * (s - 1) / (s + 1) - s := by nlinarith
    linarith
  · -- Case 2: `s > 3`, split on `[3, 4.5]`, `[4.5, 4.6]`, `[4.6, ∞)` via convexity of `h`
    push Not at hs3
    let h : ℝ → ℝ := fun u => Real.exp (u / 4) - u + Real.log u
    let h' : ℝ → ℝ := fun u => Real.exp (u / 4) / 4 - 1 + 1 / u
    have hder : ∀ u : ℝ, 0 < u → HasDerivAt h (h' u) u := by
      intro u hu
      have hdiv : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) u := (hasDerivAt_id u).div_const 4
      have he : HasDerivAt (fun x : ℝ => Real.exp (x / 4)) (Real.exp (u / 4) / 4) u := by
        have hc := (Real.hasDerivAt_exp (u / 4)).comp u hdiv
        exact hc.congr_deriv (by ring)
      have hl : HasDerivAt Real.log (1 / u) u :=
        (Real.hasDerivAt_log hu.ne').congr_deriv (by simp [one_div])
      exact (he.sub (hasDerivAt_id u)).add hl
    have hder' : ∀ u : ℝ, 0 < u → HasDerivAt h' (Real.exp (u / 4) / 16 - 1 / u ^ 2) u := by
      intro u hu
      have hdiv : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) u := (hasDerivAt_id u).div_const 4
      have he : HasDerivAt (fun x : ℝ => Real.exp (x / 4) / 4) (Real.exp (u / 4) / 16) u := by
        have hc := ((Real.hasDerivAt_exp (u / 4)).comp u hdiv).div_const 4
        exact hc.congr_deriv (by ring)
      have hi : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / u ^ 2)) u := by
        have hinv := (hasDerivAt_inv hu.ne').congr_deriv (by rw [← one_div])
        have hfun : (fun x : ℝ => 1 / x) = fun x => x⁻¹ := by funext x; exact one_div x
        rw [hfun]; exact hinv
      exact ((he.sub_const 1).add hi).congr_deriv (by ring)
    have hh'_mono : MonotoneOn h' (Set.Ici 3) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 3) ?_ ?_ ?_
      · intro u hu
        have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu]
        exact (hder' u hu0).continuousAt.continuousWithinAt
      · intro u hu
        have hu3 : 3 < u := by simpa [interior_Ici] using hu
        exact (hder' u (by linarith)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu3 : 3 < u := by simpa [interior_Ici] using hu
        rw [(hder' u (by linarith)).deriv]
        have hexp2 : 2 ≤ Real.exp (u / 4) := by
          have h1 := hexp_deg4 3 (by norm_num)
          have h2 : Real.exp (3 / 4 : ℝ) ≤ Real.exp (u / 4) := Real.exp_le_exp.mpr (by linarith)
          linarith
        have hinv : 1 / u ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith
    have hlog45 : 1.503 < Real.log 4.5 := by
      have heq : (4.5 : ℝ) = 2 ^ 2 * (9 / 8 : ℝ) := by norm_num
      rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      have h2 := Real.log_two_gt_d9
      have h1 := log_ge_pade (by norm_num : (1 : ℝ) ≤ 9 / 8)
      norm_num at h1
      push_cast; linarith
    have hlog46 : 1.525 < Real.log 4.6 := by
      have heq : (4.6 : ℝ) = 2 ^ 2 * (23 / 20 : ℝ) := by norm_num
      rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      have h2 := Real.log_two_gt_d9
      have h1 := log_ge_pade (by norm_num : (1 : ℝ) ≤ 23 / 20)
      norm_num at h1
      push_cast; linarith
    have hexp45_gt : 3.079 < Real.exp (4.5 / 4) := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4.5 / 4) 7
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, zero_add] at h1
      norm_num at h1 ⊢; linarith
    have hexp46_gt : 3.157 < Real.exp (4.6 / 4) := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4.6 / 4) 7
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, zero_add] at h1
      norm_num at h1 ⊢; linarith
    by_cases hs45 : s ≤ 4.5
    · -- On `[3, 4.5]`, `h'(4.5) < 0` so `h` is decreasing, hence `h s ≥ h 4.5 > 0`
      have hexp45_lt : Real.exp (4.5 / 4) < 3.09 := by
-- `exp(9/8) = exp(1) * exp(1/8) < 2.718282 * (1 / (1 - 1/8))`? Better: `1/(1 - 1/8) = 8/7 =
        -- 1.1428` -> `3.106`.
-- Tighter: `exp(1/8) < 1 + 1/8 + (1/8)^2 = 73/64`, since `exp x ≤ 1 + x + x^2` for `x ∈ [0, 1]`!
        have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have he18 : Real.exp (1 / 8 : ℝ) < 1.135 := by
          have hb := Real.exp_bound (x := (1 / 8 : ℝ)) (by norm_num) (n := 4) (by norm_num)
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            pow_zero, zero_add] at hb
          rw [abs_le] at hb; norm_num at hb; linarith
        have hsplit : Real.exp (4.5 / 4 : ℝ) = Real.exp 1 * Real.exp (1 / 8 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        rw [hsplit]; nlinarith [Real.exp_pos 1]
      have hh'45_neg : h' 4.5 < 0 := by simp only [h']; linarith
      have hanti : AntitoneOn h (Set.Icc 3 4.5) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 3 4.5) ?_ ?_ ?_
        · intro u hu; exact (hder u (by linarith [hu.1])).continuousAt.continuousWithinAt
        · intro u hu
          have hu' : 3 < u ∧ u < 4.5 := by simpa [interior_Icc] using hu
          exact (hder u (by linarith)).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' : 3 < u ∧ u < 4.5 := by simpa [interior_Icc] using hu
          rw [(hder u (by linarith)).deriv]
          have hle := hh'_mono (Set.mem_Ici.mpr hu'.1.le) (Set.mem_Ici.mpr (by norm_num)) hu'.2.le
          linarith
      have hge := hanti ⟨hs3.le, hs45⟩ ⟨by norm_num, le_rfl⟩ hs45
      have hh45_pos : 0 < h 4.5 := by simp only [h]; linarith
      simp only [h] at hge; linarith
    · push Not at hs45
      by_cases hs46 : s ≤ 4.6
      · -- On `[4.5, 4.6]`, both `exp(u/4)` and `u - log u` are monotone
        have hexp_ge : Real.exp (4.5 / 4) ≤ Real.exp (s / 4) := Real.exp_le_exp.mpr (by linarith)
        have hsub_mono : MonotoneOn (fun u : ℝ => u - Real.log u) (Set.Ici 1) := by
          have hsd : ∀ u : ℝ, 0 < u → HasDerivAt (fun x : ℝ => x - Real.log x) (1 - u⁻¹) u :=
            fun u hu => (hasDerivAt_id u).sub (Real.hasDerivAt_log hu.ne')
          refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
          · intro u hu
            exact (hsd u (by linarith [Set.mem_Ici.mp hu])).continuousAt.continuousWithinAt
          · intro u hu
            have hu1 : 1 < u := by simpa [interior_Ici] using hu
            exact (hsd u (by linarith)).differentiableAt.differentiableWithinAt
          · intro u hu
            have hu1 : 1 < u := by simpa [interior_Ici] using hu
            rw [(hsd u (by linarith)).deriv]
            have : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1.le
            linarith
        have hsub_le :=
          hsub_mono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by norm_num)) hs46
        linarith
      · -- On `[4.6, ∞)`, `h'(4.6) > 0` so `h` is increasing, hence `h s ≥ h 4.6 > 0`
        push Not at hs46
        have hh'46_pos : 0 < h' 4.6 := by simp only [h']; linarith
        have hmono : MonotoneOn h (Set.Ici 4.6) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 4.6) ?_ ?_ ?_
          · intro u hu
            have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu]
            exact (hder u hu0).continuousAt.continuousWithinAt
          · intro u hu
            have hu46 : 4.6 < u := by simpa [interior_Ici] using hu
            exact (hder u (by linarith)).differentiableAt.differentiableWithinAt
          · intro u hu
            have hu46 : 4.6 < u := by simpa [interior_Ici] using hu
            rw [(hder u (by linarith)).deriv]
            have hle := hh'_mono (Set.mem_Ici.mpr (by norm_num))
              (Set.mem_Ici.mpr (by linarith)) hu46.le
            linarith
        have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs46.le) hs46.le
        have hh46_pos : 0 < h 4.6 := by simp only [h]; linarith
        simp only [h] at hge; linarith

private lemma monotoneOn_log_div_loglog_sq :
    MonotoneOn (fun t : ℝ => Real.log t / (Real.log (Real.log t)) ^ 2)
      (Set.Ici (Real.exp (Real.exp 2))) := by
  have he2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hbase_mono : MonotoneOn (fun s : ℝ => s / (Real.log s) ^ 2) (Set.Ici (Real.exp 2)) := by
    have hbd : ∀ s : ℝ, Real.exp 2 < s →
        HasDerivAt (fun x : ℝ => x / (Real.log x) ^ 2) ((Real.log s - 2) / (Real.log s) ^ 3) s := by
      intro s hs_gt
      have hs_pos : 0 < s := lt_trans he2_pos hs_gt
      have hlogs_gt : 2 < Real.log s := by
        have := Real.log_lt_log he2_pos hs_gt; rwa [Real.log_exp] at this
      have hden : HasDerivAt (fun x : ℝ => (Real.log x) ^ 2) (2 * Real.log s * s⁻¹) s :=
        ((Real.hasDerivAt_log hs_pos.ne').pow 2).congr_deriv (by ring)
      have hd := (hasDerivAt_id s).div hden (sq_pos_of_pos (by linarith : 0 < Real.log s)).ne'
      refine hd.congr_deriv ?_
      have hl0 : Real.log s ≠ 0 := by linarith
      simp only [id_eq]
      field_simp [hs_pos.ne', hl0]
    refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 2)) ?_ ?_ ?_
    · intro s hs
      have hs_ge : Real.exp 2 ≤ s := Set.mem_Ici.mp hs
      have hs_pos : 0 < s := lt_of_lt_of_le he2_pos hs_ge
      have hlogs_ge : 2 ≤ Real.log s := by
        have := Real.log_le_log he2_pos hs_ge; rwa [Real.log_exp] at this
      exact (continuousAt_id.div ((Real.continuousAt_log hs_pos.ne').pow 2)
        (sq_pos_of_pos (by linarith : 0 < Real.log s)).ne').continuousWithinAt
    · intro s hs
      have hs_gt : Real.exp 2 < s := by simpa [interior_Ici] using hs
      exact (hbd s hs_gt).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_gt : Real.exp 2 < s := by simpa [interior_Ici] using hs
      have hlogs_gt : 2 < Real.log s := by
        have := Real.log_lt_log he2_pos hs_gt; rwa [Real.log_exp] at this
      rw [(hbd s hs_gt).deriv]
      exact div_nonneg (by linarith) (pow_nonneg (by linarith) 3)
  intro t₁ ht₁ t₂ ht₂ hle
  have h1 : Real.exp 2 ≤ Real.log t₁ := by
    have := Real.log_le_log (Real.exp_pos _) (Set.mem_Ici.mp ht₁); rwa [Real.log_exp] at this
  have h2 : Real.exp 2 ≤ Real.log t₂ := by
    have := Real.log_le_log (Real.exp_pos _) (Set.mem_Ici.mp ht₂); rwa [Real.log_exp] at this
  have hlog_le : Real.log t₁ ≤ Real.log t₂ :=
    Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (Set.mem_Ici.mp ht₁)) hle
  exact hbase_mono (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr h2) hlog_le

set_option maxHeartbeats 400000 in
-- Multi-term algebraic and real-power verification for Proposition 8.
/-- **El Marraki's zero-free-region induction step for $|N(x)|$.** Let $M$, $N$, $\rho$ be as
in `ElMarraki.Identities`. Given $\alpha \in \mathbb{N}$, $A, B > 0$, $R > 1$, $T \ge 2e^2$, and
$x \ge e^T$, assuming $|M(u)| \le A u (\log \log u)^{2\alpha} / (\log u)^\alpha$ for $u \ge u_0$
and $|\rho(v)| \le B v (\log v / R)^{1/4} / \exp(\sqrt{\log v / R})$ for $v \ge v_0$, together
with the explicit threshold conditions at $y = \exp(R w^2)$, proves
$$|N(x)| < \Bigl(2^{\alpha+1} A R (\alpha+1)^2 +
  \frac{6 B \sqrt{\alpha+1}}{\pi^2 (\log T)^{3/2}}\Bigr)
  \frac{x (\log \log x)^{2\alpha+2}}{(\log x)^\alpha}.$$

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Proposition 8 and Lemma 9, eq. (5.2). -/
public theorem el_marraki_prop8 {α : ℕ} {A B R u0 v0 T x : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hR : 1 < R)
    (hM : ∀ u, u0 ≤ u → |M u| ≤ A * u * (Real.log (Real.log u)) ^ (2 * α) / (Real.log u) ^ α)
    (hrho : ∀ v, v0 ≤ v →
      |rho v| ≤ B * v * (Real.log v / R) ^ (1 / 4 : ℝ) / Real.exp (Real.sqrt (Real.log v / R)))
    (hT1 : 4 * R ^ 2 * ((α : ℝ) + 1) ^ 4 ≤ T)
    (hT2 : (0.8 * B * Real.sqrt ((α : ℝ) + 1) / (A * Real.log R)) ^ (5 / 4 : ℝ) ≤ T)
    (hxT : Real.exp T ≤ x)
    (hTe2 : 2 * Real.exp 2 ≤ T)
    (hy20 : Real.exp 20 ≤
      Real.exp (R * (((α : ℝ) + 1) * Real.log (Real.log x) -
        2 * (α : ℝ) * Real.log (Real.log (Real.log x))) ^ 2))
    (hxy1600 : 1600 ≤
      x / Real.exp (R * (((α : ℝ) + 1) * Real.log (Real.log x) -
        2 * (α : ℝ) * Real.log (Real.log (Real.log x))) ^ 2))
    (hu0 : u0 ≤
      x / Real.exp (R * (((α : ℝ) + 1) * Real.log (Real.log x) -
        2 * (α : ℝ) * Real.log (Real.log (Real.log x))) ^ 2))
    (hv0 : v0 ≤
      Real.exp (R * (((α : ℝ) + 1) * Real.log (Real.log x) -
        2 * (α : ℝ) * Real.log (Real.log (Real.log x))) ^ 2))
    (h1 : 1 / (2 * x) <
      0.017 * B *
        (((α : ℝ) + 1) * Real.log (Real.log x) -
          2 * (α : ℝ) * Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ) /
        Real.exp (((α : ℝ) + 1) * Real.log (Real.log x) -
          2 * (α : ℝ) * Real.log (Real.log (Real.log x))))
    (h2 : 2.5 * A ≤
      (Real.log (x / Real.exp (R * (((α : ℝ) + 1) * Real.log (Real.log x) -
        2 * (α : ℝ) * Real.log (Real.log (Real.log x))) ^ 2))) ^ α /
      (Real.log (Real.log (x / Real.exp (R * (((α : ℝ) + 1) * Real.log (Real.log x) -
        2 * (α : ℝ) * Real.log (Real.log (Real.log x))) ^ 2)))) ^ (2 * α)) :
    |N x| <
      ((2 : ℝ) ^ (α + 1) * A * R * ((α : ℝ) + 1) ^ 2 +
        6 * B * Real.sqrt ((α : ℝ) + 1) / (Real.pi ^ 2 * (Real.log T) ^ (3 / 2 : ℝ))) *
      x * (Real.log (Real.log x)) ^ (2 * α + 2) / (Real.log x) ^ α := by
  set s : ℝ := Real.log (Real.log x)
  set w : ℝ := ((α : ℝ) + 1) * s - 2 * (α : ℝ) * Real.log s
  set y : ℝ := Real.exp (R * w ^ 2)
  have hR_pos : 0 < R := by linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR
  have hT_gt_e2 : Real.exp 2 < T := by linarith [Real.exp_pos 2]
  have hT_gt_e : Real.exp 1 < T := lt_trans (Real.exp_lt_exp.mpr (by norm_num)) hT_gt_e2
  have hT_pos : 0 < T := lt_trans (Real.exp_pos 1) hT_gt_e
  have hlogx_ge : T ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos T) hxT; rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hT_pos hlogx_ge
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos T) hxT
  have hx1 : 1 ≤ x := by
    have h1 : Real.exp 0 < Real.exp T := Real.exp_lt_exp.mpr hT_pos
    rw [Real.exp_zero] at h1; linarith
  have hy_pos : 0 < y := Real.exp_pos _
  have hs_ge_logT : Real.log T ≤ s := Real.log_le_log hT_pos hlogx_ge
  have hlogT_gt2 : 2 < Real.log T := by
    have := Real.log_lt_log (Real.exp_pos 2) hT_gt_e2; rwa [Real.log_exp] at this
  have hs_gt2 : 2 < s := lt_of_lt_of_le hlogT_gt2 hs_ge_logT
  have hs_pos : 0 < s := by linarith
  have hlogs_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have h2logs_lt_s : 2 * Real.log s < s := two_mul_log_lt hs_pos
  have hw_pos : 0 < w := by
    have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
    simp only [w]; nlinarith
  have hw_le : w ≤ ((α : ℝ) + 1) * s := by
    have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
    simp only [w]; nlinarith
  have hlogy_eq : Real.log y = R * w ^ 2 := Real.log_exp _
  have hlogy_div_R : Real.log y / R = w ^ 2 := by rw [hlogy_eq]; field_simp
  have hsqrt_eq : Real.sqrt (Real.log y / R) = w := by
    rw [hlogy_div_R, Real.sqrt_sq hw_pos.le]
  have hexpw : Real.exp w = (Real.log x) ^ (α + 1) / s ^ (2 * α) := by
    simp only [w]
    rw [Real.exp_sub, mul_comm ((α : ℝ) + 1) s, mul_comm (2 * (α : ℝ)) (Real.log s),
        Real.exp_mul, Real.exp_mul, Real.exp_log hlogx_pos, Real.exp_log hs_pos]
    rw [show (α : ℝ) + 1 = ((α + 1 : ℕ) : ℝ) by push_cast; ring,
        show 2 * (α : ℝ) = ((2 * α : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast]
  have hpow14 : (Real.log y / R) ^ (1 / 4 : ℝ) = Real.sqrt w := by
    rw [hlogy_div_R, ← Real.rpow_natCast w 2, ← Real.rpow_mul hw_pos.le, Real.sqrt_eq_rpow]
    norm_num
  have hlogxy_le_logx : Real.log (x / y) ≤ Real.log x := by
    rw [Real.log_div hx_pos.ne' hy_pos.ne']
    have : 0 < Real.log y := by rw [hlogy_eq]; positivity
    linarith
  -- Define `g(u)` and `h(v)` and verify positivity + monotonicity
  let g : ℝ → ℝ := fun u => (Real.log u) ^ α / (Real.log (Real.log u)) ^ (2 * α)
  let h : ℝ → ℝ := fun v => Real.exp (Real.sqrt (Real.log v / R)) / (Real.log v / R) ^ (1 / 4 : ℝ)
  have hxy_ge_ee2_of_pos : 1 ≤ α → Real.exp (Real.exp 2) ≤ x / y ∧
      (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / y) := by
    intro hα1
    have hα_ge1 : (1 : ℝ) ≤ α := by exact_mod_cast hα1
    have hs_sub_nn : 0 ≤ s - Real.log s := by linarith
    have hsub_le : w ≤ ((α : ℝ) + 1) * (s - Real.log s) := by
      simp only [w]; nlinarith
    have hw_sq_le : w ^ 2 ≤ ((α : ℝ) + 1) ^ 2 * (s - Real.log s) ^ 2 := by
      have h1 := mul_le_mul hsub_le hsub_le hw_pos.le (mul_nonneg (by positivity) hs_sub_nn)
      calc w ^ 2 = w * w := sq w
        _ ≤ (((α : ℝ) + 1) * (s - Real.log s)) * (((α : ℝ) + 1) * (s - Real.log s)) := h1
        _ = ((α : ℝ) + 1) ^ 2 * (s - Real.log s) ^ 2 := by ring
    have hsub_lt : (s - Real.log s) ^ 2 < Real.sqrt (Real.log x) := by
      have h1 := sub_log_sq_lt_exp_half (by linarith : 1 ≤ s)
      have h2 : Real.exp (s / 2) = Real.sqrt (Real.log x) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_log hlogx_pos, ← Real.exp_mul]
        simp only [s]; ring_nf
      linarith
    have hsqrt_le : R * ((α : ℝ) + 1) ^ 2 * Real.sqrt (Real.log x) ≤ (1 / 2 : ℝ) * Real.log x := by
      have hsq : 4 * R ^ 2 * ((α : ℝ) + 1) ^ 4 ≤ Real.log x := le_trans hT1 hlogx_ge
      have hsq_eq : (2 * R * ((α : ℝ) + 1) ^ 2) ^ 2 = 4 * R ^ 2 * ((α : ℝ) + 1) ^ 4 := by ring
      have h1 : 2 * R * ((α : ℝ) + 1) ^ 2 ≤ Real.sqrt (Real.log x) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * R * ((α : ℝ) + 1) ^ 2), hsq_eq]
        exact Real.sqrt_le_sqrt hsq
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log x))
      rw [Real.mul_self_sqrt hlogx_pos.le] at h2
      linarith
    have hlogy_le_half : Real.log y ≤ (1 / 2 : ℝ) * Real.log x := by
      rw [hlogy_eq]
      have h0 : 0 ≤ R * ((α : ℝ) + 1) ^ 2 := by positivity
      have h3 : R * w ^ 2 ≤ R * (((α : ℝ) + 1) ^ 2 * (s - Real.log s) ^ 2) :=
        mul_le_mul_of_nonneg_left hw_sq_le hR_pos.le
      have h4 : R * ((α : ℝ) + 1) ^ 2 * (s - Real.log s) ^ 2 ≤
          R * ((α : ℝ) + 1) ^ 2 * Real.sqrt (Real.log x) := mul_le_mul_of_nonneg_left hsub_lt.le h0
      linarith
    have hlogxy_ge_half : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / y) := by
      rw [Real.log_div hx_pos.ne' hy_pos.ne']; linarith
    have hlogxy_ge_e2 : Real.exp 2 ≤ Real.log (x / y) := by linarith
    have hxy_ge_ee2 : Real.exp (Real.exp 2) ≤ x / y := by
      rw [← Real.exp_log (div_pos hx_pos hy_pos)]
      exact Real.exp_le_exp.mpr hlogxy_ge_e2
    exact ⟨hxy_ge_ee2, hlogxy_ge_half⟩
  have hg_pos : ∀ u, x / y ≤ u → 0 < g u := by
    intro u hu
    rcases Nat.eq_zero_or_pos α with rfl | hα1
    · simp [g]
    · have hu_ee2 : Real.exp (Real.exp 2) ≤ u := le_trans (hxy_ge_ee2_of_pos hα1).1 hu
      have hlogu : Real.exp 2 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos _) hu_ee2; rwa [Real.log_exp] at this
      have hll : 2 ≤ Real.log (Real.log u) := by
        have := Real.log_le_log (Real.exp_pos 2) hlogu; rwa [Real.log_exp] at this
      exact div_pos (pow_pos (lt_of_lt_of_le (Real.exp_pos 2) hlogu) α) (pow_pos (by linarith) (2
        * α))
  have hg_mono : MonotoneOn g (Set.Ici (x / y)) := by
    rcases Nat.eq_zero_or_pos α with rfl | hα1
    · intro u₁ _ u₂ _ _; simp [g]
    · intro u₁ hu₁ u₂ hu₂ hle
      have hxy_ee2 := (hxy_ge_ee2_of_pos hα1).1
      have hbase := monotoneOn_log_div_loglog_sq
        (Set.mem_Ici.mpr (le_trans hxy_ee2 (Set.mem_Ici.mp hu₁)))
        (Set.mem_Ici.mpr (le_trans hxy_ee2 (Set.mem_Ici.mp hu₂))) hle
      have hpos1 : 0 ≤ Real.log u₁ / (Real.log (Real.log u₁)) ^ 2 := by
        have hu1_ee2 : Real.exp (Real.exp 2) ≤ u₁ := le_trans hxy_ee2 (Set.mem_Ici.mp hu₁)
        have hlogu1 : 0 < Real.log u₁ := by
          have := Real.log_le_log (Real.exp_pos _) hu1_ee2
          rw [Real.log_exp] at this; exact lt_of_lt_of_le (Real.exp_pos 2) this
        positivity
      have hpow := pow_le_pow_left₀ hpos1 hbase α
      simpa only [g, div_pow, ← pow_mul, mul_comm 2 α] using hpow
  have hh_pos : ∀ v, y ≤ v → 0 < h v := by
    intro v hv
    have hlogv : 20 ≤ Real.log v := by
      have := Real.log_le_log (Real.exp_pos 20) (le_trans hy20 hv); rwa [Real.log_exp] at this
    exact div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (div_pos (by linarith) hR_pos) _)
  have hh_mono : MonotoneOn h (Set.Ici y) := by
    have hw_ge_half : 1 / 2 ≤ w := by
      have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
      have hsw : s ≤ w := by
        simp only [w]
        nlinarith only [hα_nn, h2logs_lt_s]
      linarith only [hs_gt2, hsw]
    have hbase_mono : MonotoneOn (fun t : ℝ => Real.exp (Real.sqrt t) / t ^ (1 / 4 : ℝ))
        (Set.Ici (1 / 4 : ℝ)) := by
      have hhd : ∀ t : ℝ, 0 < t →
          HasDerivAt (fun z : ℝ => Real.exp (Real.sqrt z) / z ^ (1 / 4 : ℝ))
            (Real.exp (Real.sqrt t) * ((2 * Real.sqrt t - 1) * (1 / 4 * t ^ (-(5 / 4 : ℝ))))) t :=
              by
        intro t ht0
        have h1 : HasDerivAt (fun z : ℝ => Real.exp (Real.sqrt z))
            (Real.exp (Real.sqrt t) * (1 / (2 * Real.sqrt t))) t :=
          (Real.hasDerivAt_exp (Real.sqrt t)).comp t (Real.hasDerivAt_sqrt ht0.ne')
        have h2 : HasDerivAt (fun z : ℝ => z ^ (-(1 / 4 : ℝ)))
            (-(1 / 4 : ℝ) * t ^ (-(5 / 4 : ℝ))) t := by
          have := Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -(1 / 4 : ℝ))
          exact this.congr_deriv (by norm_num)
        have hev : (fun z : ℝ => Real.exp (Real.sqrt z) / z ^ (1 / 4 : ℝ)) =ᶠ[nhds t]
            (fun z : ℝ => Real.exp (Real.sqrt z) * z ^ (-(1 / 4 : ℝ))) := by
          filter_upwards [eventually_gt_nhds ht0] with z hz
          rw [Real.rpow_neg hz.le, div_eq_mul_inv]
        have hpow_rel : (1 / (2 * Real.sqrt t)) * t ^ (-(1 / 4 : ℝ)) =
            (2 * Real.sqrt t) * (1 / 4 * t ^ (-(5 / 4 : ℝ))) := by
          have hmul : t ^ (-(1 / 4 : ℝ)) = Real.sqrt t * Real.sqrt t * t ^ (-(5 / 4 : ℝ)) := by
            have hadd : (1 : ℝ) + -(5 / 4 : ℝ) = -(1 / 4 : ℝ) := by norm_num
            rw [Real.mul_self_sqrt ht0.le, ← hadd, Real.rpow_add ht0, Real.rpow_one]
          rw [hmul]
          have hsn : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
          field_simp; ring
        refine ((h1.mul h2).congr_of_eventuallyEq hev).congr_deriv ?_
        linear_combination Real.exp (Real.sqrt t) * hpow_rel
      refine monotoneOn_of_deriv_nonneg (convex_Ici (1 / 4 : ℝ)) ?_ ?_ ?_
      · intro t ht
        exact (hhd t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
      · intro t ht
        have ht14 : 1 / 4 < t := by simpa [interior_Ici] using ht
        exact (hhd t (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht14 : 1 / 4 < t := by simpa [interior_Ici] using ht
        have ht0 : 0 < t := by linarith
        rw [(hhd t ht0).deriv]
        have hsqrt_gt : 1 / 2 < Real.sqrt t := by
          rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_lt_sqrt (by norm_num) ht14
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (by linarith) (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos ht0 _).le))
    intro v₁ hv₁ v₂ hv₂ hle
    have hv1_pos : 0 < v₁ := lt_of_lt_of_le hy_pos (Set.mem_Ici.mp hv₁)
    have ht1 : 1 / 4 ≤ Real.log v₁ / R := by
      have h1 : w ^ 2 ≤ Real.log v₁ / R := by
        rw [← hlogy_div_R]
        exact div_le_div_of_nonneg_right (Real.log_le_log hy_pos (Set.mem_Ici.mp hv₁)) hR_pos.le
      nlinarith only [hw_ge_half, h1]
    have ht_le : Real.log v₁ / R ≤ Real.log v₂ / R :=
      div_le_div_of_nonneg_right (Real.log_le_log hv1_pos hle) hR_pos.le
    exact hbase_mono (Set.mem_Ici.mpr ht1) (Set.mem_Ici.mpr (ht1.trans ht_le)) ht_le
  -- Verify Lemma 9(b): `k0(x, y) ≥ 0`
  have hk0 : 0.8 * B * g (x / y) ≤ A * h y * Real.log (Real.log y) := by
    have hhy_eq : h y = (Real.log x) ^ (α + 1) / (s ^ (2 * α) * Real.sqrt w) := by
      simp only [h, hsqrt_eq, hpow14, hexpw]; ring
    have hg_le : g (x / y) ≤ g x :=
      hg_mono (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (div_le_self hx_pos.le (by
          have h20 : (1 : ℝ) ≤ Real.exp 20 := by
            rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
          linarith)))
        (div_le_self hx_pos.le (by
          have h20 : (1 : ℝ) ≤ Real.exp 20 := by
            rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
          linarith))
    have hloglogy_ge : Real.log R < Real.log (Real.log y) := by
      rw [hlogy_eq, Real.log_mul hR_pos.ne' (sq_pos_of_pos hw_pos).ne']
      have hw_gt1 : 1 < w := by
        have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
        have hsw : s ≤ w := by simp only [w]; nlinarith only [hα_nn, h2logs_lt_s]
        linarith only [hs_gt2, hsw]
      have : 0 < Real.log (w ^ 2) := Real.log_pos (by nlinarith only [hw_gt1])
      linarith only [this]
    have hsqrt_w_le : Real.sqrt w ≤ Real.sqrt ((α : ℝ) + 1) * Real.sqrt s := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hw_le
    have hlogs_lt : Real.sqrt s / Real.log x < 1 / (Real.log x) ^ (4 / 5 : ℝ) := by
      have hlt := log_lt_rpow_two_fifths hlogx_pos
      have hsq : Real.sqrt s < (Real.log x) ^ (1 / 5 : ℝ) := by
        have h1 : Real.sqrt s < Real.sqrt ((Real.log x) ^ (2 / 5 : ℝ)) :=
          Real.sqrt_lt_sqrt hs_pos.le hlt
        have h2 : Real.sqrt ((Real.log x) ^ (2 / 5 : ℝ)) = (Real.log x) ^ (1 / 5 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlogx_pos.le]; norm_num
        linarith only [h1, h2]
      rw [div_lt_div_iff₀ hlogx_pos (Real.rpow_pos_of_pos hlogx_pos _), one_mul]
      calc Real.sqrt s * (Real.log x) ^ (4 / 5 : ℝ)
          < (Real.log x) ^ (1 / 5 : ℝ) * (Real.log x) ^ (4 / 5 : ℝ) :=
            mul_lt_mul_of_pos_right hsq (Real.rpow_pos_of_pos hlogx_pos _)
        _ = Real.log x := by
            rw [← Real.rpow_add hlogx_pos]; norm_num
    have hT_pow : 0.8 * B * Real.sqrt ((α : ℝ) + 1) / (A * Real.log R) ≤
        (Real.log x) ^ (4 / 5 : ℝ) := by
      have h1 : (0.8 * B * Real.sqrt ((α : ℝ) + 1) / (A * Real.log R)) ^ (5 / 4 : ℝ) ≤
          Real.log x := le_trans hT2 hlogx_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 4 / 5)
      rw [← Real.rpow_mul (by positivity)] at h2
      simpa [show (5 / 4 : ℝ) * (4 / 5) = 1 by norm_num] using h2
    have hratio : 0.8 * B * g x ≤ A * h y * Real.log R := by
      rw [hhy_eq]
      simp only [g]
      suffices hcore : 0.8 * B * Real.sqrt w ≤ A * Real.log x * Real.log R by
        have h1 : 0.8 * B * ((Real.log x) ^ α / s ^ (2 * α)) =
            (0.8 * B * Real.sqrt w) * ((Real.log x) ^ α / (s ^ (2 * α) * Real.sqrt w)) := by
          have hsw : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
          field_simp
        have h2 : A * ((Real.log x) ^ (α + 1) / (s ^ (2 * α) * Real.sqrt w)) * Real.log R =
            (A * Real.log x * Real.log R) * ((Real.log x) ^ α / (s ^ (2 * α) * Real.sqrt w)) := by
          rw [pow_succ]; ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_right hcore (by positivity)
      have hstep1 : 0.8 * B * Real.sqrt w ≤ 0.8 * B * Real.sqrt ((α : ℝ) + 1) * Real.sqrt s := by
        have hm := mul_le_mul_of_nonneg_left hsqrt_w_le (by positivity : 0 ≤ 0.8 * B)
        linarith only [hm]
      have hstep2 : 0.8 * B * Real.sqrt ((α : ℝ) + 1) / (A * Real.log R) *
          (Real.sqrt s / Real.log x) ≤ 1 := by
        calc 0.8 * B * Real.sqrt ((α : ℝ) + 1) / (A * Real.log R) * (Real.sqrt s / Real.log x)
            ≤ (Real.log x) ^ (4 / 5 : ℝ) * (1 / (Real.log x) ^ (4 / 5 : ℝ)) :=
              mul_le_mul hT_pow hlogs_lt.le (by positivity) (Real.rpow_pos_of_pos hlogx_pos _).le
          _ = 1 := by
              have hp0 : (Real.log x) ^ (4 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos _).ne'
              field_simp
      have hstep3 : 0.8 * B * Real.sqrt ((α : ℝ) + 1) * Real.sqrt s ≤
        A * Real.log x * Real.log R := by
        have hpos : 0 < A * Real.log R * Real.log x := by positivity
        have hm := mul_le_mul_of_nonneg_right hstep2 hpos.le
        have hlhs : 0.8 * B * Real.sqrt ((α : ℝ) + 1) / (A * Real.log R) *
            (Real.sqrt s / Real.log x) * (A * Real.log R * Real.log x) =
            0.8 * B * Real.sqrt ((α : ℝ) + 1) * Real.sqrt s := by
          field_simp [hA.ne', hlogR_pos.ne', hlogx_pos.ne']
        linarith only [hm, hlhs]
      linarith only [hstep1, hstep3]
    calc 0.8 * B * g (x / y) ≤ 0.8 * B * g x :=
          mul_le_mul_of_nonneg_left hg_le (by positivity)
      _ ≤ A * h y * Real.log R := hratio
      _ ≤ A * h y * Real.log (Real.log y) :=
          mul_le_mul_of_nonneg_left hloglogy_ge.le (mul_pos hA (hh_pos y le_rfl)).le
  -- Apply Lemma 4 (drop k0)
  have h1' : 1 / (2 * x) < 0.017 * B / h y := by
    have hhy_eq : h y = Real.exp w / w ^ (1 / 2 : ℝ) := by
      simp only [h]; rw [hsqrt_eq, hpow14, Real.sqrt_eq_rpow]
    rw [hhy_eq, div_div_eq_mul_div]
    exact h1
  have hM' : ∀ u, x / y ≤ u → |M u| ≤ A * u / g u := by
    intro u hu
    have hMu := hM u (hu0.trans hu)
    simpa only [g, div_div_eq_mul_div, mul_assoc] using hMu
  have hrho' : ∀ v, y ≤ v → |rho v| ≤ B * v / h v := by
    intro v hv
    have hrv := hrho v (hv0.trans hv)
    simpa only [h, div_div_eq_mul_div, mul_assoc] using hrv
  have hlem4 := el_marraki_lemma4_drop_k0 hx1 hy20 hxy1600 hA hB hg_pos hg_mono hh_pos hh_mono
    hM' hrho' h1' h2 hk0
  -- Bound the two terms inside Lemma 4
  have hterm1 : 2 * x * (A * Real.log y / g (x / y)) ≤
      (2 : ℝ) ^ (α + 1) * A * R * ((α : ℝ) + 1) ^ 2 * x * s ^ (2 * α + 2) / (Real.log x) ^ α := by
    have hlogy_le : Real.log y ≤ R * ((α : ℝ) + 1) ^ 2 * s ^ 2 := by
      rw [hlogy_eq]
      have hsq : w ^ 2 ≤ (((α : ℝ) + 1) * s) ^ 2 := pow_le_pow_left₀ hw_pos.le hw_le 2
      have hm := mul_le_mul_of_nonneg_left hsq hR_pos.le
      calc R * w ^ 2 ≤ R * (((α : ℝ) + 1) * s) ^ 2 := hm
        _ = R * ((α : ℝ) + 1) ^ 2 * s ^ 2 := by ring
    rcases Nat.eq_zero_or_pos α with rfl | hα1
    · simp only [g, Nat.cast_zero, zero_add, mul_zero, pow_zero, div_one, one_pow, mul_one,
        pow_one]
      have hm := mul_le_mul_of_nonneg_left hlogy_le (by positivity : 0 ≤ 2 * x * A)
      calc 2 * x * (A * Real.log y) = 2 * x * A * Real.log y := by ring
        _ ≤ 2 * x * A * (R * s ^ 2) := by
            simpa only [Nat.cast_zero, zero_add, one_pow, mul_one] using hm
        _ = 2 * A * R * x * s ^ 2 := by ring
    · have hlogxy_ge_half := (hxy_ge_ee2_of_pos hα1).2
      have hlogxy_ge_e2 : Real.exp 2 ≤ Real.log (x / y) := by
        linarith only [hTe2, hlogx_ge, hlogxy_ge_half]
      have hloglogxy_ge2 : 2 ≤ Real.log (Real.log (x / y)) := by
        have := Real.log_le_log (Real.exp_pos 2) hlogxy_ge_e2; rwa [Real.log_exp] at this
      have hloglogxy_le_s : Real.log (Real.log (x / y)) ≤ s :=
        Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 2) hlogxy_ge_e2) hlogxy_le_logx
      have hgxy_ge : ((Real.log x / 2) ^ α) / s ^ (2 * α) ≤ g (x / y) := by
        simp only [g]
        have hnum : (Real.log x / 2) ^ α ≤ (Real.log (x / y)) ^ α :=
          pow_le_pow_left₀ (by linarith only [hlogx_pos]) (by linarith only [hlogxy_ge_half]) α
        have hden : (Real.log (Real.log (x / y))) ^ (2 * α) ≤ s ^ (2 * α) :=
          pow_le_pow_left₀ (by linarith only [hloglogxy_ge2]) hloglogxy_le_s (2 * α)
        exact div_le_div₀ (pow_nonneg (by linarith only [hlogxy_ge_e2, Real.exp_pos 2]) α)
          hnum (pow_pos (by linarith only [hloglogxy_ge2]) _) hden
      have hdiv_le : A * Real.log y / g (x / y) ≤
          A * (R * ((α : ℝ) + 1) ^ 2 * s ^ 2) / ((Real.log x / 2) ^ α / s ^ (2 * α)) :=
        div_le_div₀
          (mul_nonneg hA.le (mul_nonneg (mul_nonneg hR_pos.le (sq_nonneg _)) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left hlogy_le hA.le)
          (div_pos (pow_pos (by linarith only [hlogx_pos]) α) (pow_pos hs_pos (2 * α))) hgxy_ge
      have hrhs_eq : 2 * x * (A * (R * ((α : ℝ) + 1) ^ 2 * s ^ 2) /
          ((Real.log x / 2) ^ α / s ^ (2 * α))) =
          (2 : ℝ) ^ (α + 1) * A * R * ((α : ℝ) + 1) ^ 2 * x * s ^ (2 * α + 2) / (Real.log x) ^ α :=
            by
        rw [div_div_eq_mul_div, div_pow, div_div_eq_mul_div, pow_succ (2 : ℝ) α, pow_add s (2 *
          α) 2]
        ring
      have hm := mul_le_mul_of_nonneg_left hdiv_le (by linarith only [hx_pos] : 0 ≤ 2 * x)
      linarith only [hm, hrhs_eq]
  have hterm2 : 2 * x * (3 * B * Real.log (x / y) / (Real.pi ^ 2 * h y)) ≤
      (6 * B * Real.sqrt ((α : ℝ) + 1) / (Real.pi ^ 2 * (Real.log T) ^ (3 / 2 : ℝ))) *
        x * s ^ (2 * α + 2) / (Real.log x) ^ α := by
    have hhy_eq : h y = (Real.log x) ^ (α + 1) / (s ^ (2 * α) * Real.sqrt w) := by
      simp only [h, hsqrt_eq, hpow14, hexpw]; ring
    have hsqrt_w_le : Real.sqrt w ≤ Real.sqrt ((α : ℝ) + 1) * Real.sqrt s := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hw_le
    have hrewrite : 2 * x * (3 * B * Real.log (x / y) / (Real.pi ^ 2 * h y)) =
        (6 * B / Real.pi ^ 2) * x * (Real.log (x / y) / Real.log x) * Real.sqrt w *
          (s ^ (2 * α) / (Real.log x) ^ α) := by
      rw [hhy_eq, pow_succ (Real.log x) α]
      field_simp [hlogx_pos.ne', Real.pi_ne_zero, hs_pos.ne']; ring
    have hratio_le : Real.log (x / y) / Real.log x ≤ 1 :=
      (div_le_one hlogx_pos).mpr hlogxy_le_logx
    have hs_pow : Real.sqrt s * s ^ (2 * α) = s ^ (2 * α + 2) / s ^ (3 / 2 : ℝ) := by
      rw [pow_add s (2 * α) 2, Real.sqrt_eq_rpow]
      have h1 : s ^ (2 : ℕ) / s ^ (3 / 2 : ℝ) = s ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_sub hs_pos]; norm_num
      calc s ^ (1 / 2 : ℝ) * s ^ (2 * α) = s ^ (2 * α) * (s ^ (2 : ℕ) / s ^ (3 / 2 : ℝ)) := by
            rw [h1]; ring
        _ = s ^ (2 * α) * s ^ 2 / s ^ (3 / 2 : ℝ) := by ring
    have hs32_ge : (Real.log T) ^ (3 / 2 : ℝ) ≤ s ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith only [hlogT_gt2]) hs_ge_logT (by norm_num)
    have hdiv32 : 1 / s ^ (3 / 2 : ℝ) ≤ 1 / (Real.log T) ^ (3 / 2 : ℝ) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith only [hlogT_gt2]) _) hs32_ge
    rw [hrewrite]
    calc (6 * B / Real.pi ^ 2) * x * (Real.log (x / y) / Real.log x) * Real.sqrt w *
            (s ^ (2 * α) / (Real.log x) ^ α)
        ≤ (6 * B / Real.pi ^ 2) * x * 1 * (Real.sqrt ((α : ℝ) + 1) * Real.sqrt s) *
            (s ^ (2 * α) / (Real.log x) ^ α) := by
          have h1 : (Real.log (x / y) / Real.log x) * Real.sqrt w ≤
              1 * (Real.sqrt ((α : ℝ) + 1) * Real.sqrt s) :=
            mul_le_mul hratio_le hsqrt_w_le (Real.sqrt_nonneg _) zero_le_one
          have h2 : 0 ≤ (6 * B / Real.pi ^ 2) * x := by positivity
          have h3 : 0 ≤ s ^ (2 * α) / (Real.log x) ^ α := by positivity
          have hm1 := mul_le_mul_of_nonneg_left h1 h2
          have hm2 := mul_le_mul_of_nonneg_right hm1 h3
          linarith only [hm2]
      _ = (6 * B * Real.sqrt ((α : ℝ) + 1) / Real.pi ^ 2) * x *
            (Real.sqrt s * s ^ (2 * α)) / (Real.log x) ^ α := by ring
      _ = (6 * B * Real.sqrt ((α : ℝ) + 1) / Real.pi ^ 2) * x *
            (s ^ (2 * α + 2) / (Real.log x) ^ α) * (1 / s ^ (3 / 2 : ℝ)) := by
          rw [hs_pow]; ring
      _ ≤ (6 * B * Real.sqrt ((α : ℝ) + 1) / Real.pi ^ 2) * x *
            (s ^ (2 * α + 2) / (Real.log x) ^ α) * (1 / (Real.log T) ^ (3 / 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hdiv32 (by positivity)
      _ = (6 * B * Real.sqrt ((α : ℝ) + 1) / (Real.pi ^ 2 * (Real.log T) ^ (3 / 2 : ℝ))) *
            x * s ^ (2 * α + 2) / (Real.log x) ^ α := by ring
  have hsum : 2 * x * (A * Real.log y / g (x / y) +
    3 * B * Real.log (x / y) / (Real.pi ^ 2 * h y)) ≤
      ((2 : ℝ) ^ (α + 1) * A * R * ((α : ℝ) + 1) ^ 2 +
        6 * B * Real.sqrt ((α : ℝ) + 1) / (Real.pi ^ 2 * (Real.log T) ^ (3 / 2 : ℝ))) *
      x * s ^ (2 * α + 2) / (Real.log x) ^ α := by
    have h1 : 2 * x * (A * Real.log y / g (x / y) +
      3 * B * Real.log (x / y) / (Real.pi ^ 2 * h y)) =
        2 * x * (A * Real.log y / g (x / y)) +
        2 * x * (3 * B * Real.log (x / y) / (Real.pi ^ 2 * h y)) := by ring
    have h2 : ((2 : ℝ) ^ (α + 1) * A * R * ((α : ℝ) + 1) ^ 2 +
        6 * B * Real.sqrt ((α : ℝ) + 1) / (Real.pi ^ 2 * (Real.log T) ^ (3 / 2 : ℝ))) *
        x * s ^ (2 * α + 2) / (Real.log x) ^ α =
        (2 : ℝ) ^ (α + 1) * A * R * ((α : ℝ) + 1) ^ 2 * x * s ^ (2 * α + 2) / (Real.log x) ^ α +
        (6 * B * Real.sqrt ((α : ℝ) + 1) / (Real.pi ^ 2 * (Real.log T) ^ (3 / 2 : ℝ))) *
        x * s ^ (2 * α + 2) / (Real.log x) ^ α := by ring
    linarith only [hterm1, hterm2, h1, h2]
  exact lt_of_lt_of_le hlem4 hsum

/-- **Stieltjes upgrade from $|N(u)|$ to $|M(x)|$ (Section 5 zero-free-region form).** Let $M$
and $N$ be as in `ElMarraki.Identities`. Given $\alpha \in \mathbb{N}$, $C \ge e^{e^2}$,
$K_C \ge 0$, $\varepsilon_0, \varepsilon > 0$, $T$ with $\log C \le 0.9 T$ and $10(\alpha+1) \le T$,
and $x \ge e^T$, assuming $|M(C)| \le K_C C$,
$|N(u)| \le \varepsilon_0 u (\log \log u)^{2\alpha+2} / (\log u)^\alpha$ for $u \ge C$, and
$|N(u)| \le \varepsilon u (\log \log u)^{2\alpha+2} / (\log u)^\alpha$ for $u \ge e^T$, bounds
$|M(x)|$ by an explicit multiple of $x (\log \log x)^{2\alpha+2} / (\log x)^{\alpha+1}$.

Source: M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques
effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Proposition 10, eq. (5.4). -/
public theorem el_marraki_prop10 {α : ℕ} {C K_C eps0 eps T x : ℝ}
    (hC : Real.exp (Real.exp 2) ≤ C) (hKC : 0 ≤ K_C) (heps0 : 0 < eps0) (_heps : 0 < eps)
    (hCT : Real.log C ≤ 0.9 * T) (haT : 10 * ((α : ℝ) + 1) ≤ T)
    (hMC : |M C| ≤ K_C * C)
    (hN_C : ∀ u, C ≤ u → |N u| ≤
      eps0 * u * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ α)
    (hN_T : ∀ u, Real.exp T ≤ u →
      |N u| ≤ eps * u * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ α)
    (hxT : Real.exp T ≤ x) :
    |M x| ≤
      (eps + (K_C + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 1)) *
          (C * T ^ (α + 1) / (Real.exp T * (Real.log T) ^ (2 * α + 2))) +
        eps0 * T ^ (α + 1) * (Real.log (Real.log C)) ^ (2 * α + 2) /
          ((Real.log C) ^ (α + 2) * Real.exp (T / 10) * (Real.log T) ^ (2 * α + 2)) +
        eps0 / ((0.9 : ℝ) ^ (α + 2) * T)) *
      x * (Real.log (Real.log x)) ^ (2 * α + 2) / (Real.log x) ^ (α + 1) := by
  have hlogC_ge_e2 : Real.exp 2 ≤ Real.log C := by
    have := Real.log_le_log (Real.exp_pos _) hC; rwa [Real.log_exp] at this
  have hlogC_pos : 0 < Real.log C := lt_of_lt_of_le (Real.exp_pos 2) hlogC_ge_e2
  have hllC_ge2 : 2 ≤ Real.log (Real.log C) := by
    have := Real.log_le_log (Real.exp_pos 2) hlogC_ge_e2; rwa [Real.log_exp] at this
  have hC1 : 1 < C := by
    have h1 : Real.exp 0 < Real.exp (Real.exp 2) := Real.exp_lt_exp.mpr (Real.exp_pos 2)
    rw [Real.exp_zero] at h1; linarith
  have hT_pos : 0 < T := by linarith
  have hT_gt_e2 : Real.exp 2 < T := by linarith
  have hlogT_gt2 : 2 < Real.log T := by
    have := Real.log_lt_log (Real.exp_pos 2) hT_gt_e2; rwa [Real.log_exp] at this
  have hlogx_ge : T ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos T) hxT; rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hT_pos hlogx_ge
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos T) hxT
  have hx_gt1 : 1 < x := by
    have h1 : Real.exp 0 < Real.exp T := Real.exp_lt_exp.mpr hT_pos
    rw [Real.exp_zero] at h1; linarith
  have hllx_ge : Real.log T ≤ Real.log (Real.log x) := Real.log_le_log hT_pos hlogx_ge
  have hllx_pos : 0 < Real.log (Real.log x) := by linarith
  set x9 : ℝ := x ^ (9 / 10 : ℝ)
  have hC_le_x9 : C ≤ x9 := by
    have h1 : Real.log C ≤ Real.log x9 := by simp only [x9]; rw [Real.log_rpow hx_pos]; linarith
    have hx9_pos : 0 < x9 := Real.rpow_pos_of_pos hx_pos _
    rw [← Real.exp_log (by linarith : 0 < C), ← Real.exp_log hx9_pos]
    exact Real.exp_le_exp.mpr h1
  have hx9_le_x : x9 ≤ x := by
    simpa [x9] using Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by norm_num : (9 / 10 : ℝ) ≤ 1)
  have hCx : C ≤ x := le_trans hC_le_x9 hx9_le_x
  -- Monotonicity of `u ↦ (log log u)^{2α+2} / (log u)^{α+2}` on `[C, ∞)`
  have hanti_int : AntitoneOn (fun u : ℝ => (Real.log (Real.log u)) ^ (2 * α +
    2) / (Real.log u) ^ (α + 2))
      (Set.Ici C) := by
    have hp : (0 : ℝ) < (2 * α + 2 : ℕ) := by positivity
    have hq : (0 : ℝ) < (α + 2 : ℕ) := by positivity
    have hratio : ((2 * α + 2 : ℕ) : ℝ) ≤ ((α + 2 : ℕ) : ℝ) * 2 := by push_cast; linarith
    have hbase := antitoneOn_log_rpow_div_rpow hp hq hratio
    intro u₁ hu₁ u₂ hu₂ hle
    have hl1 : Real.exp 2 ≤ Real.log u₁ :=
      le_trans hlogC_ge_e2 (Real.log_le_log (by linarith) (Set.mem_Ici.mp hu₁))
    have hl2 : Real.exp 2 ≤ Real.log u₂ :=
      le_trans hlogC_ge_e2 (Real.log_le_log (by linarith) (Set.mem_Ici.mp hu₂))
    have hll : Real.log u₁ ≤ Real.log u₂ :=
      Real.log_le_log (by linarith [Set.mem_Ici.mp hu₁]) hle
    have hstep := hbase (Set.mem_Ici.mpr hl1) (Set.mem_Ici.mpr hl2) hll
    simpa only [Real.rpow_natCast] using hstep
  have heq35 := el_marraki_eq35 hC1 hCx
  have hN_meas : Measurable N :=
    (measurable_of_countable (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, (μ n : ℝ) * Real.log n)).comp
      measurable_natFloor
  have hcont_ub : ContinuousOn
      (fun u : ℝ => eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α + 2))
      (Set.Icc C x) := by
    intro u hu
    have huC : C ≤ u := hu.1
    have hlogu : Real.exp 2 ≤ Real.log u := le_trans hlogC_ge_e2 (Real.log_le_log (by linarith) huC)
    have hu0 : 0 < u := by linarith
    have hlogu_pos : 0 < Real.log u := lt_of_lt_of_le (Real.exp_pos 2) hlogu
    have hnum : ContinuousAt (fun t : ℝ => eps0 * (Real.log (Real.log t)) ^ (2 * α + 2)) u :=
      continuousAt_const.mul
        (((Real.continuousAt_log hlogu_pos.ne').comp (Real.continuousAt_log hu0.ne')).pow _)
    exact (hnum.div ((Real.continuousAt_log hu0.ne').pow _) (pow_pos hlogu_pos
      _).ne').continuousWithinAt
  have hint_ub : IntegrableOn
      (fun u : ℝ => eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α + 2))
      (Set.Ioc C x) := hcont_ub.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_N : IntegrableOn (fun u : ℝ => N u / (u * (Real.log u) ^ 2)) (Set.Ioc C x) := by
    refine hint_ub.mono'
      (hN_meas.div (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huC : C ≤ u := hu.1.le
    have hu1 : 1 < u := lt_of_lt_of_le hC1 huC
    have hu0 : 0 < u := by linarith
    have hlogu : 0 < Real.log u := Real.log_pos hu1
    have hden_pos : 0 < u * (Real.log u) ^ 2 := mul_pos hu0 (sq_pos_of_pos hlogu)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc |N u| / (u * (Real.log u) ^ 2)
        ≤ (eps0 * u * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ α) /
            (u * (Real.log u) ^ 2) := div_le_div_of_nonneg_right (hN_C u huC) hden_pos.le
      _ = eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α + 2) := by
          rw [pow_add]; field_simp [hu0.ne', hlogu.ne']; ring
  have hint_abs_le : |∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2)| ≤
      ∫ u in Set.Ioc C x, eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α + 2) :=
        by
    calc |∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2)|
        = ‖∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Set.Ioc C x, ‖N u / (u * (Real.log u) ^ 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioc C x, eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α +
        2) := by
          refine setIntegral_mono_on hint_N.norm hint_ub measurableSet_Ioc fun u hu => ?_
          have huC : C ≤ u := hu.1.le
          have hu1 : 1 < u := lt_of_lt_of_le hC1 huC
          have hu0 : 0 < u := by linarith
          have hlogu : 0 < Real.log u := Real.log_pos hu1
          have hden_pos : 0 < u * (Real.log u) ^ 2 := mul_pos hu0 (sq_pos_of_pos hlogu)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
          calc |N u| / (u * (Real.log u) ^ 2)
              ≤ (eps0 * u * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ α) /
                  (u * (Real.log u) ^ 2) := div_le_div_of_nonneg_right (hN_C u huC) hden_pos.le
            _ = eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α + 2) := by
                rw [pow_add]; field_simp [hu0.ne', hlogu.ne']; ring
  -- Split the integral at `x9`
  have hint_split :
      ∫ u in Set.Ioc C x, eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α + 2) ≤
      eps0 * x9 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2) +
      eps0 * x * (Real.log (Real.log x)) ^ (2 * α + 2) / (0.9 * Real.log x) ^ (α + 2) := by
    have hunion : Set.Ioc C x = Set.Ioc C x9 ∪ Set.Ioc x9 x :=
      (Set.Ioc_union_Ioc_eq_Ioc hC_le_x9 hx9_le_x).symm
    have hdisj : Disjoint (Set.Ioc C x9) (Set.Ioc x9 x) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hint1 := hint_ub.mono_set (Set.Ioc_subset_Ioc_right hx9_le_x)
    have hint2 := hint_ub.mono_set (Set.Ioc_subset_Ioc_left hC_le_x9)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
    have hpart1 : ∫ u in Set.Ioc C x9,
        eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α + 2) ≤
        eps0 * x9 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2) := by
      have hc_int : IntegrableOn
          (fun _ : ℝ => eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2))
          (Set.Ioc C x9) := integrableOn_const (by simp)
      have hle : ∫ u in Set.Ioc C x9,
          eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α + 2) ≤
          ∫ _u in Set.Ioc C x9,
            eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2) := by
        refine setIntegral_mono_on hint1 hc_int measurableSet_Ioc fun u hu => ?_
        have hstep := hanti_int (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.1.le) hu.1.le
        have := mul_le_mul_of_nonneg_left hstep heps0.le
        simpa [mul_div_assoc] using this
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hC_le_x9] at hle
      have hpos : 0 ≤ eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2) := by
        positivity
      have hsub : x9 - C ≤ x9 := by linarith
      calc _ ≤ (x9 - C) * (eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α +
        2)) := hle
        _ ≤ x9 * (eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2)) :=
          mul_le_mul_of_nonneg_right hsub hpos
        _ = eps0 * x9 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2) := by ring
    have hpart2 : ∫ u in Set.Ioc x9 x,
        eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α + 2) ≤
        eps0 * x * (Real.log (Real.log x)) ^ (2 * α + 2) / (0.9 * Real.log x) ^ (α + 2) := by
      have hlogx9 : Real.log x9 = 0.9 * Real.log x := by
        simp only [x9]; rw [Real.log_rpow hx_pos]; norm_num
      have hllx9_le : Real.log (Real.log x9) ≤ Real.log (Real.log x) :=
        Real.log_le_log (by rw [hlogx9]; linarith) (by rw [hlogx9]; linarith)
      have hllx9_pos : 0 < Real.log (Real.log x9) := by
        have h1 : Real.exp 2 ≤ Real.log x9 :=
          le_trans hlogC_ge_e2 (Real.log_le_log (by linarith) hC_le_x9)
        have h2 := Real.log_le_log (Real.exp_pos 2) h1; rw [Real.log_exp] at h2; linarith
      have hc_int : IntegrableOn
          (fun _ : ℝ => eps0 * (Real.log (Real.log x)) ^ (2 * α + 2) / (0.9 * Real.log x) ^ (α + 2))
          (Set.Ioc x9 x) := integrableOn_const (by simp)
      have hle : ∫ u in Set.Ioc x9 x,
          eps0 * (Real.log (Real.log u)) ^ (2 * α + 2) / (Real.log u) ^ (α + 2) ≤
          ∫ _u in Set.Ioc x9 x,
            eps0 * (Real.log (Real.log x)) ^ (2 * α + 2) / (0.9 * Real.log x) ^ (α + 2) := by
        refine setIntegral_mono_on hint2 hc_int measurableSet_Ioc fun u hu => ?_
        have hstep :=
          hanti_int (Set.mem_Ici.mpr hC_le_x9) (Set.mem_Ici.mpr (hC_le_x9.trans hu.1.le)) hu.1.le
        have hnum : (Real.log (Real.log x9)) ^ (2 * α + 2) ≤
          (Real.log (Real.log x)) ^ (2 * α + 2) :=
          pow_le_pow_left₀ hllx9_pos.le hllx9_le _
        have hstep2 : (Real.log (Real.log x9)) ^ (2 * α + 2) / (Real.log x9) ^ (α + 2) ≤
            (Real.log (Real.log x)) ^ (2 * α + 2) / (0.9 * Real.log x) ^ (α + 2) := by
          calc (Real.log (Real.log x9)) ^ (2 * α + 2) / (Real.log x9) ^ (α + 2)
              ≤ (Real.log (Real.log x)) ^ (2 * α + 2) / (Real.log x9) ^ (α + 2) :=
                div_le_div_of_nonneg_right hnum (pow_nonneg (by rw [hlogx9]; linarith) _)
            _ = (Real.log (Real.log x)) ^ (2 * α + 2) / (0.9 * Real.log x) ^ (α + 2) := by
                rw [hlogx9]
        have hcomb := le_trans hstep hstep2
        have := mul_le_mul_of_nonneg_left hcomb heps0.le
        simpa [mul_div_assoc] using this
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx9_le_x] at hle
      have hpos : 0 ≤
        eps0 * (Real.log (Real.log x)) ^ (2 * α + 2) / (0.9 * Real.log x) ^ (α + 2) := by
        positivity
      have hsub : x - x9 ≤ x := by linarith [Real.rpow_pos_of_pos hx_pos (9 / 10 : ℝ)]
      calc _ ≤ (x - x9) * (eps0 * (Real.log (Real.log x)) ^ (2 * α +
        2) / (0.9 * Real.log x) ^ (α + 2)) := hle
        _ ≤ x * (eps0 * (Real.log (Real.log x)) ^ (2 * α + 2) / (0.9 * Real.log x) ^ (α + 2)) :=
          mul_le_mul_of_nonneg_right hsub hpos
        _ = eps0 * x * (Real.log (Real.log x)) ^ (2 * α + 2) / (0.9 * Real.log x) ^ (α + 2) := by
          ring
    linarith
  -- Assemble `|M x|` and apply antitone bounds at `x ≥ exp T`
  have hanti1 : (Real.log x) ^ (α + 1) / x ≤ T ^ (α + 1) / Real.exp T := by
    have h := antitoneOn_log_rpow_div_rpow (by positivity : (0 : ℝ) < (α + 1 : ℕ)) one_pos
      (by push_cast; linarith) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxT) hxT
    simpa only [Real.log_exp, Real.rpow_one, Real.rpow_natCast] using h
  have hanti2 : (Real.log x) ^ (α + 1) / x ^ (1 / 10 : ℝ) ≤ T ^ (α + 1) / Real.exp (T / 10) := by
    have h := antitoneOn_log_rpow_div_rpow (by positivity : (0 : ℝ) < (α + 1 : ℕ))
      (by norm_num : (0 : ℝ) < 1 / 10) (by push_cast; linarith)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxT) hxT
    have hexp : (Real.exp T) ^ (1 / 10 : ℝ) = Real.exp (T / 10) := by
      rw [← Real.exp_mul]; ring_nf
    dsimp only at h
    rw [Real.log_exp, hexp, Real.rpow_natCast, Real.rpow_natCast] at h
    exact h
  have hll_inv : 1 / (Real.log (Real.log x)) ^ (2 * α + 2) ≤ 1 / (Real.log T) ^ (2 * α + 2) :=
    one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hllx_ge _)
  have hNC_div : |N C| / Real.log C ≤
      (eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 1)) * C := by
    have h1 := hN_C C le_rfl
    calc |N C| / Real.log C
        ≤ (eps0 * C * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ α) / Real.log C :=
          div_le_div_of_nonneg_right h1 hlogC_pos.le
      _ = (eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 1)) * C := by
          rw [pow_succ]; ring
  have hNx_div : |N x| / Real.log x ≤
      eps * x * (Real.log (Real.log x)) ^ (2 * α + 2) / (Real.log x) ^ (α + 1) := by
    have h1 := hN_T x hxT
    calc |N x| / Real.log x
        ≤ (eps * x * (Real.log (Real.log x)) ^ (2 * α + 2) / (Real.log x) ^ α) / Real.log x :=
          div_le_div_of_nonneg_right h1 hlogx_pos.le
      _ = eps * x * (Real.log (Real.log x)) ^ (2 * α + 2) / (Real.log x) ^ (α + 1) := by
          rw [pow_succ]; ring
  have htri : |M x| ≤ |M C| + |N C| / Real.log C + |N x| / Real.log x +
      |∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2)| := by
    rw [heq35]
    have h1 := abs_add_le (M C - N C / Real.log C + N x / Real.log x)
      (∫ u in Set.Ioc C x, N u / (u * (Real.log u) ^ 2))
    have h2 := abs_add_le (M C - N C / Real.log C) (N x / Real.log x)
    have h3 := abs_sub (M C) (N C / Real.log C)
    rw [abs_div, abs_of_pos hlogC_pos] at h3
    rw [abs_div, abs_of_pos hlogx_pos] at h2
    linarith
  set W : ℝ := x * (Real.log (Real.log x)) ^ (2 * α + 2) / (Real.log x) ^ (α + 1)
  have hW_pos : 0 < W := by positivity
  have hB1 : (K_C + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 1)) * C ≤
      ((K_C + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 1)) *
        (C * T ^ (α + 1) / (Real.exp T * (Real.log T) ^ (2 * α + 2)))) * W := by
    have hm : ((Real.log x) ^ (α + 1) / x) * (1 / (Real.log (Real.log x)) ^ (2 * α + 2)) ≤
        (T ^ (α + 1) / Real.exp T) * (1 / (Real.log T) ^ (2 * α + 2)) :=
      mul_le_mul hanti1 hll_inv (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ (K_C + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) /
        (Real.log C) ^ (α + 1)) * C)
    have h2 := mul_le_mul_of_nonneg_right h1 hW_pos.le
    have hlhs : ((K_C + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α +
      1)) * C) *
        (((Real.log x) ^ (α + 1) / x) * (1 / (Real.log (Real.log x)) ^ (2 * α + 2))) * W =
        (K_C + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 1)) * C := by
      simp only [W]
      field_simp [hx_pos.ne', hlogx_pos.ne', hllx_pos.ne']
    have hrhs : ((K_C + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α +
      1)) * C) *
        ((T ^ (α + 1) / Real.exp T) * (1 / (Real.log T) ^ (2 * α + 2))) * W =
        ((K_C + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 1)) *
          (C * T ^ (α + 1) / (Real.exp T * (Real.log T) ^ (2 * α + 2)))) * W := by ring
    linarith
  have hB2 : eps0 * x9 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2) ≤
      (eps0 * T ^ (α + 1) * (Real.log (Real.log C)) ^ (2 * α + 2) /
        ((Real.log C) ^ (α + 2) * Real.exp (T / 10) * (Real.log T) ^ (2 * α + 2))) * W := by
    have hm : ((Real.log x) ^ (α +
      1) / x ^ (1 / 10 : ℝ)) * (1 / (Real.log (Real.log x)) ^ (2 * α + 2)) ≤
        (T ^ (α + 1) / Real.exp (T / 10)) * (1 / (Real.log T) ^ (2 * α + 2)) :=
      mul_le_mul hanti2 hll_inv (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2))
    have h2 := mul_le_mul_of_nonneg_right h1 hW_pos.le
    have hx9_eq : x / x ^ (1 / 10 : ℝ) = x9 := by
      have hm : x9 * x ^ (1 / 10 : ℝ) = x := by
        simp only [x9]; rw [← Real.rpow_add hx_pos]; norm_num
      exact (eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne').mpr hm |>.symm
    have hlhs : (eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2)) *
        (((Real.log x) ^ (α + 1) / x ^ (1 / 10 : ℝ)) * (1 / (Real.log (Real.log x)) ^ (2 * α +
          2))) * W =
        eps0 * x9 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2) := by
      simp only [W]
      rw [← hx9_eq]
      field_simp [hlogx_pos.ne', hllx_pos.ne', (Real.rpow_pos_of_pos hx_pos (1 / 10 : ℝ)).ne']
    have hrhs : (eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 2)) *
        ((T ^ (α + 1) / Real.exp (T / 10)) * (1 / (Real.log T) ^ (2 * α + 2))) * W =
        (eps0 * T ^ (α + 1) * (Real.log (Real.log C)) ^ (2 * α + 2) /
          ((Real.log C) ^ (α + 2) * Real.exp (T / 10) * (Real.log T) ^ (2 * α + 2))) * W := by ring
    linarith
  have hB3 : eps0 * x * (Real.log (Real.log x)) ^ (2 * α + 2) / (0.9 * Real.log x) ^ (α + 2) ≤
      (eps0 / ((0.9 : ℝ) ^ (α + 2) * T)) * W := by
    have hpow : (0.9 * Real.log x) ^ (α + 2) =
        (0.9 : ℝ) ^ (α + 2) * (Real.log x) ^ (α + 1) * Real.log x := by
      rw [mul_pow, pow_succ (Real.log x) (α + 1)]; ring
    rw [hpow]
    have hinv : 1 / Real.log x ≤ 1 / T := one_div_le_one_div_of_le hT_pos hlogx_ge
    have h1 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (eps0 / (0.9 : ℝ) ^ (α + 2)) * W)
    have hlhs : (eps0 / (0.9 : ℝ) ^ (α + 2)) * W * (1 / Real.log x) =
        eps0 * x * (Real.log (Real.log x)) ^ (2 * α + 2) /
          ((0.9 : ℝ) ^ (α + 2) * (Real.log x) ^ (α + 1) * Real.log x) := by
      simp only [W]; ring
    have hrhs : (eps0 / (0.9 : ℝ) ^ (α + 2)) * W * (1 / T) =
        (eps0 / ((0.9 : ℝ) ^ (α + 2) * T)) * W := by ring
    linarith
  have hfinal : |M x| ≤
      (eps + (K_C + eps0 * (Real.log (Real.log C)) ^ (2 * α + 2) / (Real.log C) ^ (α + 1)) *
          (C * T ^ (α + 1) / (Real.exp T * (Real.log T) ^ (2 * α + 2))) +
        eps0 * T ^ (α + 1) * (Real.log (Real.log C)) ^ (2 * α + 2) /
          ((Real.log C) ^ (α + 2) * Real.exp (T / 10) * (Real.log T) ^ (2 * α + 2)) +
        eps0 / ((0.9 : ℝ) ^ (α + 2) * T)) * W := by
    have hNxW : |N x| / Real.log x ≤ eps * W := by
      simpa only [W, mul_div_assoc, mul_assoc] using hNx_div
    linarith
  simpa only [W, mul_div_assoc, mul_assoc] using hfinal


end MetaMathlibExt.ElMarraki
