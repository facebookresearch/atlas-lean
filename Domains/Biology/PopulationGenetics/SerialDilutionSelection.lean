/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Selection on growth traits under serial dilution

Lin, Manhart and Amir (2020) model asexual microbial strains `k` that grow in a well-mixed batch
culture on a single limiting resource. Strain `k` has lag time `L_k`, exponential growth rate
`r_k` and yield `Y_k` (cells per unit resource). A cycle starts with `N₀` cells, a fraction `x_k`
of them of strain `k`, and an amount `R` of resource; strain `k` then has
`N₀ x_k e^{r_k (t - L_k)}` cells at times `t ≥ L_k`, and growth stops at the saturation time `t_c`
at which the resource is used up, `∑_k N₀ x_k e^{r_k (t_c - L_k)} / Y_k = R` (their Eq. (1)),
assumed longer than every lag time. The culture is then diluted by a factor `D` into fresh medium
with resource `R`. The selection coefficient of strain `i` against strain `j` is the change of
their log-ratio over a cycle (their Eq. (2)).

## Main definitions

* `GrowthTraits`: the lag time, growth rate and yield of a strain.
* `cellCount g n₀ t`: the count `n₀ e^{r (t - L)}`.
* `IsSaturationTime R N₀ g x t`: `t` exceeds every lag time and solves Eq. (1).
* `selectionCoeff a b i j`: `log (b_i / b_j) - log (a_i / a_j)`.
* `effectiveYield g x`: the effective yield `Ȳ = (∑_k x_k / Y_k)⁻¹`.

## Main results

* `selectionCoeff_cellCount`: for initial counts `n_i, n_j > 0` and final counts
  `n_k e^{r_k (t - L_k)}`, the selection coefficient of `i` against `j` is
  `r_i (t - L_i) - r_j (t - L_j)` (Eq. (2)).
* `IsSaturationTime.unique`: for `N₀ > 0`, positive growth rates and yields, and frequencies
  `x_k ≥ 0` not all zero, two saturation times are equal.
* `sum_cellCount_div_eq_mul_effectiveYield_div`: for `R ≠ 0`, nonzero yields and a saturation time
  with a nonzero total final count `F`, the next cycle's initial population `F / D` is `R Ȳ / D`,
  with `Ȳ` the effective yield of the next cycle's frequencies (Eq. (4)).
* `selectionCoeff_two_strains`: for a wild type `0` and a mutant `1` with `R > 0`, `D > 0`,
  positive yields, `r_0 ≠ 0`, `x_0, x_1 > 0`, the bottleneck `N₀ = R Ȳ / D` and a saturation
  time, the selection coefficient `s` of the mutant against the wild type satisfies
  `s = γ (log D - log (w_0 + w_1 e^s)) - (1 + γ) ω`, where `γ = (r_1 - r_0) / r_0`,
  `ω = (L_1 - L_0) r_0` and the weights `w_k = Ȳ x_k / Y_k` are positive with `w_0 + w_1 = 1`.
  Hence `|s - (γ log D - ω)| ≤ |γ| (|ω| + |s|)`; if moreover `D ≥ 1` and `|γ| ≤ 1/2`, then
  `|s - (γ log D - ω)| ≤ |γ| (4 |ω| + 2 |γ| log D)`; and `s = -ω` when `γ = 0`. This is an
  exact form of the approximation `s ≈ γ ln D - ω` of Eq. (3).

## Implementation notes

The traits are the fields of a structure, with no sign built in; each statement assumes the signs
it needs. `cellCount` is the formula `n₀ e^{r (t - L)}` at every real `t`; the source uses it at
times after the lag time, and `IsSaturationTime` asks for a saturation time after every lag time.
Strains are indexed by a finite type. The two-strain result uses `Fin 2`, with `0` the wild type
(the source's strain 1) and `1` the mutant (its strain 2).

For Eq. (3), substituting the bottleneck `N₀ = R Ȳ / D` into Eq. (1) gives
`∑_k w_k e^{r_k (t_c - L_k)} = D`. For two strains this reads
`e^{r_0 (t_c - L_0)} (w_0 + w_1 e^s) = D`, and `r_1 (t_c - L_1) = (1 + γ) (r_0 (t_c - L_0) - ω)`
gives the identity. Since `w_0 + w_1 e^s` lies between `1` and `e^s`, its logarithm lies between
`0` and `s`. The yields enter the identity only through the weights `w_k`, in a term multiplied by
`γ`.

## References

* J. Lin, M. Manhart and A. Amir, *Evolution of microbial growth traits under serial dilution*,
  Genetics 215 (2020), no. 3, 767–777 (PMC7337084, the version read): Materials and Methods,
  "Model of population dynamics", Eqs. (1)–(4).
-/

@[expose] public noncomputable section

open Real

namespace Domains.Biology.PopulationGenetics.SerialDilutionSelection

variable {ι : Type*}

/-- **Serial dilution: growth traits.** A structure of three reals: `lag`, `rate` and `yield`,
written $L$, $r$ and $Y$.

Source: introduced here, for the lag time $L_k$, growth rate $r_k$ and yield $Y_k$ of a strain $k$
of J. Lin, M. Manhart and A. Amir, Genetics 215 (2020), 767–777 (PMC7337084, the version read),
where the yield is the number of cells per unit resource (Materials and Methods, "Model of
population dynamics"). -/
structure GrowthTraits where
  /-- The lag time `L`. -/
  lag : ℝ
  /-- The exponential growth rate `r`. -/
  rate : ℝ
  /-- The yield `Y`. -/
  yield : ℝ

/-- **Serial dilution: cell count.** For traits `g` and reals $n_0$ and $t$, `cellCount g n₀ t`
is $n_0 e^{r (t - L)}$, where $r$ is the growth rate and $L$ the lag time of `g`.

Source: introduced here, for the count $N_0 x_k e^{r_k (t_c - L_k)}$ of strain $k$ in Eq. (1) of
J. Lin, M. Manhart and A. Amir, Genetics 215 (2020), 767–777 (PMC7337084, the version read), which
is written there at the saturation time $t_c$, assumed longer than every lag time, with
$n_0 = N_0 x_k$ (Materials and Methods, "Model of population dynamics"). -/
def cellCount (g : GrowthTraits) (n₀ t : ℝ) : ℝ :=
  n₀ * exp (g.rate * (t - g.lag))

/-- **Serial dilution: saturation time.** For reals $R$ and $N_0$, and traits `g k` and reals
`x k` indexed by a finite type, a real $t$ is a saturation time when $t$ exceeds every lag time
`(g k).lag` and $\sum_k N_k(t) / Y_k = R$, where $N_k(t)$ is `cellCount (g k) (N₀ * x k) t`
and $Y_k$ is the yield of `g k`.

Source: introduced here, for the saturation time $t_c$ of Eq. (1) of J. Lin, M. Manhart and
A. Amir, Genetics 215 (2020), 767–777 (PMC7337084, the version read), which is defined there by
$\sum_k N_0 x_k e^{r_k (t_c - L_k)} / Y_k = R$ for an initial amount $R$ of resource, a total
initial population $N_0$ and initial frequencies $x_k$, and assumed longer than every lag time
(Materials and Methods, "Model of population dynamics"). -/
def IsSaturationTime [Fintype ι] (R N₀ : ℝ) (g : ι → GrowthTraits) (x : ι → ℝ) (t : ℝ) : Prop :=
  (∀ k, (g k).lag < t) ∧ ∑ k, cellCount (g k) (N₀ * x k) t / (g k).yield = R

/-- **Serial dilution: selection coefficient.** For reals `a k` and `b k` indexed by a type, and
indices $i$ and $j$, `selectionCoeff a b i j` is $\log (b_i / b_j) - \log (a_i / a_j)$, where
$\log y$ is read as $\log |y|$ for $y \ne 0$ and as $0$ for $y = 0$, and a quotient by $0$ as $0$.

Source: introduced here, for the selection coefficient
$s_{ij} = \ln(N_i^{\text{fin}} / N_j^{\text{fin}}) - \ln(N_i^{\text{init}} / N_j^{\text{init}})$
of Eq. (2) of J. Lin, M. Manhart and A. Amir, Genetics 215 (2020), 767–777 (PMC7337084, the
version read), which is defined there for the final and initial population sizes of strains $i$
and $j$, at the end and at the beginning of a growth cycle (Materials and Methods, "Model of
population dynamics"). -/
def selectionCoeff (a b : ι → ℝ) (i j : ι) : ℝ :=
  log (b i / b j) - log (a i / a j)

/-- **Serial dilution: effective yield.** For traits `g k` and reals `x k` indexed by a finite
type, `effectiveYield g x` is $(\sum_k x_k / Y_k)^{-1}$, where $Y_k$ is the yield of `g k`, with
a quotient by $0$ and $0^{-1}$ read as $0$.

Source: introduced here, for the effective yield $\bar{Y} = (\sum_k x_k / Y_k)^{-1}$ of Eq. (4) of
J. Lin, M. Manhart and A. Amir, Genetics 215 (2020), 767–777 (PMC7337084, the version read), which
is defined there for the frequencies $x_k$ of the strains in the current growth cycle (Materials
and Methods, "Model of population dynamics"). -/
def effectiveYield [Fintype ι] (g : ι → GrowthTraits) (x : ι → ℝ) : ℝ :=
  (∑ k, x k / (g k).yield)⁻¹

/-- **Selection coefficient over a growth cycle.** For traits `g k` and reals `n k` indexed by a
type, a real $t$, and indices $i$ and $j$ with $n_i > 0$ and $n_j > 0$, the selection coefficient
of the counts `n k` and `cellCount (g k) (n k) t` of $i$ against $j$ is
$r_i (t - L_i) - r_j (t - L_j)$, where $r_k$ is the growth rate and $L_k$ the lag time of `g k`.

Source: J. Lin, M. Manhart and A. Amir, Genetics 215 (2020), 767–777 (PMC7337084, the version
read), Materials and Methods, "Model of population dynamics", Eq. (2), stated there for the
initial counts $N_0 x_i$ and $N_0 x_j$ of a growth cycle and the saturation time $t_c$, assumed
longer than every lag time. Derived here for any positive counts $n_i$ and $n_j$ and every real
$t$. -/
theorem selectionCoeff_cellCount (g : ι → GrowthTraits) (n : ι → ℝ) (t : ℝ) {i j : ι}
    (hi : 0 < n i) (hj : 0 < n j) :
    selectionCoeff n (fun k => cellCount (g k) (n k) t) i j =
      (g i).rate * (t - (g i).lag) - (g j).rate * (t - (g j).lag) := by
  have h : cellCount (g i) (n i) t / cellCount (g j) (n j) t =
      n i / n j * exp ((g i).rate * (t - (g i).lag) - (g j).rate * (t - (g j).lag)) := by
    have hj' : n j ≠ 0 := hj.ne'
    have he : exp ((g j).rate * (t - (g j).lag)) ≠ 0 := (exp_pos _).ne'
    simp only [cellCount, exp_sub]
    field_simp
  simp only [selectionCoeff]
  rw [h, log_mul (div_pos hi hj).ne' (exp_pos _).ne', log_exp]
  ring

/-- **Uniqueness of the saturation time.** For a real $N_0 > 0$, traits `g k` with positive growth
rates and yields and reals $x_k \ge 0$, not all $0$, indexed by a finite type, and reals $R$, $t$
and $t'$: if $t$ and $t'$ are saturation times for $R$, $N_0$, `g` and `x`, then $t = t'$.

Source: derived here, from the strict monotonicity in $t$ of the left side of Eq. (1) of J. Lin,
M. Manhart and A. Amir, Genetics 215 (2020), 767–777 (PMC7337084, the version read), which
defines the saturation time there (Materials and Methods, "Model of population dynamics"). -/
theorem IsSaturationTime.unique [Fintype ι] {R N₀ t t' : ℝ} {g : ι → GrowthTraits} {x : ι → ℝ}
    (hN₀ : 0 < N₀) (hr : ∀ k, 0 < (g k).rate) (hY : ∀ k, 0 < (g k).yield)
    (hx : ∀ k, 0 ≤ x k) (hx₀ : ∃ k, x k ≠ 0) (ht : IsSaturationTime R N₀ g x t)
    (ht' : IsSaturationTime R N₀ g x t') : t = t' := by
  have key : ∀ {a b : ℝ}, a < b →
      ∑ k, cellCount (g k) (N₀ * x k) a / (g k).yield <
        ∑ k, cellCount (g k) (N₀ * x k) b / (g k).yield := by
    intro a b hab
    obtain ⟨k₀, hk₀⟩ := hx₀
    apply Finset.sum_lt_sum
    · intro k _
      have hle : cellCount (g k) (N₀ * x k) a ≤ cellCount (g k) (N₀ * x k) b := by
        unfold cellCount
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_nonneg hN₀.le (hx k))
        nlinarith [hr k]
      exact div_le_div_of_nonneg_right hle (hY k).le
    · refine ⟨k₀, Finset.mem_univ _, ?_⟩
      have hpos : 0 < N₀ * x k₀ := mul_pos hN₀ (lt_of_le_of_ne (hx k₀) (Ne.symm hk₀))
      have hlt : cellCount (g k₀) (N₀ * x k₀) a < cellCount (g k₀) (N₀ * x k₀) b := by
        unfold cellCount
        refine mul_lt_mul_of_pos_left (exp_lt_exp.mpr ?_) hpos
        nlinarith [hr k₀]
      exact div_lt_div_of_pos_right hlt (hY k₀)
  rcases lt_trichotomy t t' with h | h | h
  · have := key h
    rw [ht.2, ht'.2] at this
    exact absurd this (lt_irrefl R)
  · exact h
  · have := key h
    rw [ht.2, ht'.2] at this
    exact absurd this (lt_irrefl R)

/-- **Bottleneck under serial dilution.** For reals $R \ne 0$, $N_0$, $D$ and $t$, and traits
`g k` with nonzero yields and reals `x k` indexed by a finite type: let $t$ be a saturation time
for $R$, $N_0$, `g` and `x`, write $F_k$ for `cellCount (g k) (N₀ * x k) t` and
$F = \sum_k F_k$. If $F \ne 0$, then $F / D = R \bar{Y}' / D$, where $\bar{Y}'$ is
`effectiveYield g` applied to the frequencies $F_k / F$.

Source: J. Lin, M. Manhart and A. Amir, Genetics 215 (2020), 767–777 (PMC7337084, the version
read), Materials and Methods, "Model of population dynamics", Eq. (4), $N_0 = R \bar{Y} / D$,
stated there for the population size $N_0$ at the beginning of each growth cycle with a fixed
dilution factor $D$, with $\bar{Y}$ the effective yield of the strains' frequencies in that cycle
(derived in their Supplemental Methods, section I). Derived here for any reals with $R \ne 0$,
nonzero yields and $F \ne 0$. -/
theorem sum_cellCount_div_eq_mul_effectiveYield_div [Fintype ι] {R N₀ D t : ℝ}
    {g : ι → GrowthTraits} {x : ι → ℝ} (hR : R ≠ 0) (hY : ∀ k, (g k).yield ≠ 0)
    (ht : IsSaturationTime R N₀ g x t) (hF : ∑ k, cellCount (g k) (N₀ * x k) t ≠ 0) :
    (∑ k, cellCount (g k) (N₀ * x k) t) / D =
      R * effectiveYield g (fun k => cellCount (g k) (N₀ * x k) t /
        ∑ l, cellCount (g l) (N₀ * x l) t) / D := by
  set F := ∑ l, cellCount (g l) (N₀ * x l) t with hFdef
  have h1 : ∑ k, cellCount (g k) (N₀ * x k) t / F / (g k).yield = R / F := by
    rw [← ht.2, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hY' := hY
  simp only [effectiveYield, h1, inv_div]
  field_simp

/-- The logarithm of a convex combination of `1` and `e^s` has absolute value at most `|s|`. -/
private theorem abs_log_add_mul_exp_le {w₀ w₁ s : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw : w₀ + w₁ = 1) : |log (w₀ + w₁ * exp s)| ≤ |s| := by
  rcases le_or_gt 0 s with hs | hs
  · have h1 : 1 ≤ exp s := one_le_exp hs
    have hlo : 1 ≤ w₀ + w₁ * exp s := by nlinarith
    have hhi : w₀ + w₁ * exp s ≤ exp s := by nlinarith
    have hl0 : 0 ≤ log (w₀ + w₁ * exp s) := log_nonneg hlo
    have hls : log (w₀ + w₁ * exp s) ≤ s := by
      calc log (w₀ + w₁ * exp s) ≤ log (exp s) := log_le_log (by linarith) hhi
        _ = s := log_exp s
    rw [abs_of_nonneg hl0, abs_of_nonneg hs]
    exact hls
  · have h1 : exp s < 1 := exp_lt_one_iff.mpr hs
    have hpos : 0 < exp s := exp_pos s
    have hlo : exp s ≤ w₀ + w₁ * exp s := by nlinarith
    have hhi : w₀ + w₁ * exp s ≤ 1 := by nlinarith
    have hl0 : log (w₀ + w₁ * exp s) ≤ 0 := log_nonpos (by linarith) hhi
    have hls : s ≤ log (w₀ + w₁ * exp s) := by
      calc s = log (exp s) := (log_exp s).symm
        _ ≤ log (w₀ + w₁ * exp s) := log_le_log hpos hlo
    rw [abs_of_nonpos hl0, abs_of_neg hs]
    linarith

/-- **Selection coefficient of a mutant at a fixed dilution factor.** Let `g 0` and `g 1` be the
traits of a wild type and of a mutant, with positive yields $Y_0$ and $Y_1$ and growth rate
$r_0 \ne 0$, let $x_0 > 0$ and $x_1 > 0$, let $R > 0$ and $D > 0$, let $N_0 = R \bar{Y} / D$,
where $\bar{Y}$ is `effectiveYield g x`, and let $t$ be a saturation time for $R$, $N_0$, `g`
and `x`. Let $s$ be the selection coefficient of the counts $N_0 x_k$ and
`cellCount (g k) (N₀ * x k) t` of the mutant against the wild type, $\gamma = (r_1 - r_0) / r_0$
and $\omega = (L_1 - L_0) r_0$, where $r_k$ is the growth rate and $L_k$ the lag time of `g k`,
and $w_k = \bar{Y} x_k / Y_k$. Then $w_0 > 0$, $w_1 > 0$ and $w_0 + w_1 = 1$, and:
1. $s = \gamma (\log D - \log (w_0 + w_1 e^s)) - (1 + \gamma) \omega$;
2. $|s - (\gamma \log D - \omega)| \le |\gamma| (|\omega| + |s|)$;
3. if $D \ge 1$ and $|\gamma| \le 1/2$, then
   $|s - (\gamma \log D - \omega)| \le |\gamma| (4 |\omega| + 2 |\gamma| \log D)$;
4. if $\gamma = 0$, then $s = -\omega$.

Source: J. Lin, M. Manhart and A. Amir, Genetics 215 (2020), 767–777 (PMC7337084, the version
read), Materials and Methods, "Model of population dynamics", Eq. (3), which states there the
approximation $s \approx \gamma \ln D - \omega$ for the selection coefficient of a mutant against
a wild type with a fixed dilution factor $D$, valid as long as the growth rate difference between
them is small (derived in their Supplemental Methods, section IV). Derived here: the weights'
properties, the identity of item 1, the bounds of items 2 and 3, and item 4. -/
theorem selectionCoeff_two_strains {R D t s γ ω : ℝ} {g : Fin 2 → GrowthTraits} {x w : Fin 2 → ℝ}
    (hR : 0 < R) (hD : 0 < D) (hY : ∀ k, 0 < (g k).yield) (hr : (g 0).rate ≠ 0)
    (hx : ∀ k, 0 < x k) (ht : IsSaturationTime R (R * effectiveYield g x / D) g x t)
    (hs : s = selectionCoeff (fun k => R * effectiveYield g x / D * x k)
      (fun k => cellCount (g k) (R * effectiveYield g x / D * x k) t) 1 0)
    (hγ : γ = ((g 1).rate - (g 0).rate) / (g 0).rate)
    (hω : ω = ((g 1).lag - (g 0).lag) * (g 0).rate)
    (hw : w = fun k => effectiveYield g x * x k / (g k).yield) :
    (0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 = 1) ∧
      s = γ * (log D - log (w 0 + w 1 * exp s)) - (1 + γ) * ω ∧
      |s - (γ * log D - ω)| ≤ |γ| * (|ω| + |s|) ∧
      (1 ≤ D → |γ| ≤ 1 / 2 → |s - (γ * log D - ω)| ≤ |γ| * (4 * |ω| + 2 * |γ| * log D)) ∧
      (γ = 0 → s = -ω) := by
  set Ybar := effectiveYield g x with hYbar
  set N₀ := R * Ybar / D with hN₀
  have hsum : 0 < x 0 / (g 0).yield + x 1 / (g 1).yield :=
    add_pos (div_pos (hx 0) (hY 0)) (div_pos (hx 1) (hY 1))
  have hYbar_eq : Ybar = (x 0 / (g 0).yield + x 1 / (g 1).yield)⁻¹ := by
    simp [hYbar, effectiveYield, Fin.sum_univ_two]
  have hYbar_pos : 0 < Ybar := by rw [hYbar_eq]; exact inv_pos.mpr hsum
  have hN₀_pos : 0 < N₀ := div_pos (mul_pos hR hYbar_pos) hD
  -- the weights
  have hw0 : w 0 = Ybar * x 0 / (g 0).yield := by rw [hw]
  have hw1 : w 1 = Ybar * x 1 / (g 1).yield := by rw [hw]
  have hw0_pos : 0 < w 0 := by rw [hw0]; exact div_pos (mul_pos hYbar_pos (hx 0)) (hY 0)
  have hw1_pos : 0 < w 1 := by rw [hw1]; exact div_pos (mul_pos hYbar_pos (hx 1)) (hY 1)
  have hw_sum : w 0 + w 1 = 1 := by
    rw [hw0, hw1, mul_div_assoc, mul_div_assoc, ← mul_add, hYbar_eq]
    exact inv_mul_cancel₀ hsum.ne'
  -- the exponents
  set τ₀ := (g 0).rate * (t - (g 0).lag) with hτ₀
  set τ₁ := (g 1).rate * (t - (g 1).lag) with hτ₁
  have hs' : s = τ₁ - τ₀ := by
    rw [hs]
    exact selectionCoeff_cellCount g (fun k => N₀ * x k) t (mul_pos hN₀_pos (hx 1))
      (mul_pos hN₀_pos (hx 0))
  -- the saturation condition with the bottleneck substituted
  have hsat : w 0 * exp τ₀ + w 1 * exp τ₁ = D := by
    have h := ht.2
    simp only [Fin.sum_univ_two, cellCount] at h
    rw [← hτ₀, ← hτ₁] at h
    have hX : R / D * (w 0 * exp τ₀ + w 1 * exp τ₁) = R / D * D := by
      rw [div_mul_cancel₀ R hD.ne']
      calc R / D * (w 0 * exp τ₀ + w 1 * exp τ₁)
          = N₀ * x 0 * exp τ₀ / (g 0).yield + N₀ * x 1 * exp τ₁ / (g 1).yield := by
            rw [hw0, hw1, hN₀]; ring
        _ = R := h
    exact mul_left_cancel₀ (div_ne_zero hR.ne' hD.ne') hX
  have hτ₁_eq : exp τ₁ = exp τ₀ * exp s := by rw [hs', ← exp_add]; ring_nf
  have hcomb_pos : 0 < w 0 + w 1 * exp s := by positivity
  have hτ₀_eq : τ₀ = log D - log (w 0 + w 1 * exp s) := by
    have h : exp τ₀ * (w 0 + w 1 * exp s) = D := by rw [← hsat, hτ₁_eq]; ring
    have := congrArg log h
    rw [log_mul (exp_pos _).ne' hcomb_pos.ne', log_exp] at this
    linarith
  have hτ₁_rel : τ₁ = (1 + γ) * (τ₀ - ω) := by
    rw [hτ₁, hτ₀, hγ, hω]
    field_simp
    ring
  have h1 : s = γ * (log D - log (w 0 + w 1 * exp s)) - (1 + γ) * ω := by
    have h : s = γ * τ₀ - (1 + γ) * ω := by rw [hs', hτ₁_rel]; ring
    rwa [hτ₀_eq] at h
  have hlog := abs_log_add_mul_exp_le (s := s) hw0_pos.le hw1_pos.le hw_sum
  have herr : s - (γ * log D - ω) = -(γ * (log (w 0 + w 1 * exp s) + ω)) := by
    linear_combination h1
  have h2 : |s - (γ * log D - ω)| ≤ |γ| * (|ω| + |s|) := by
    rw [herr, abs_neg, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
    calc |log (w 0 + w 1 * exp s) + ω| ≤ |log (w 0 + w 1 * exp s)| + |ω| := abs_add_le _ _
      _ ≤ |s| + |ω| := by linarith
      _ = |ω| + |s| := add_comm _ _
  refine ⟨⟨hw0_pos, hw1_pos, hw_sum⟩, h1, h2, ?_, ?_⟩
  · intro hD1 hγ2
    set E := s - (γ * log D - ω) with hE
    have hlogD : 0 ≤ log D := log_nonneg hD1
    have hsE : |s| ≤ |E| + |γ| * log D + |ω| := by
      have : s = E + (γ * log D - ω) := by rw [hE]; ring
      calc |s| = |E + (γ * log D - ω)| := by rw [← this]
        _ ≤ |E| + |γ * log D - ω| := abs_add_le _ _
        _ ≤ |E| + (|γ * log D| + |ω|) := by gcongr; exact abs_sub _ _
        _ = |E| + |γ| * log D + |ω| := by rw [abs_mul, abs_of_nonneg hlogD]; ring
    have hγ0 : 0 ≤ |γ| := abs_nonneg γ
    have h3 : |E| ≤ |γ| * (|ω| + (|E| + |γ| * log D + |ω|)) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) hγ0)
    have hγE : |γ| * |E| ≤ 1 / 2 * |E| := mul_le_mul_of_nonneg_right hγ2 (abs_nonneg E)
    nlinarith [abs_nonneg E, abs_nonneg ω, mul_nonneg hγ0 hlogD]
  · intro hγ0
    rw [h1, hγ0]
    ring

end Domains.Biology.PopulationGenetics.SerialDilutionSelection
