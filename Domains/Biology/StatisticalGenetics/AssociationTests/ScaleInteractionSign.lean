/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sign-consistent interactions under monotone convex transformations

Sadowski, Dahl, Zaitlen and Border show that a convex transformation `φ` of an additive phenotype
`Y = μ + α E + β G` creates a gene–environment interaction whose sign is that of `φ'' α β` (their
Theorem 1, stated with transformed-scale main effects and independent mean-zero residuals). This
module formalizes the noise-free case (the degenerate homoskedastic case with zero residual) for
finitely supported, independent, mean-centred `G` and `E`. Its proof is an exact centred-association
argument, not the source's Taylor expansion.

* `centred_monotone_sum_nonneg`: for a centred finite law and a nondecreasing `f`,
  `∑ p_i f(x_i) x_i ≥ 0` (subtract `f 0` from every term).
* `gammaNum`, `alphaNum`, `betaNum`: `E[φ(Y) G E]`, `E[φ(Y) E]` and `E[φ(Y) G]` under the product
  law. `products_orthogonal` proves the cross-moment identities: `G E` has zero product moment with
  `1`, `E` and `G`, and `E` with `G`. Together with probability-normalized weights, `E[G E] = 0`,
  `E[(G E)²] = Var G · Var E` and positive predictor variances, the normal equations then give the
  least-squares coefficients `alphaNum/Var E`, `betaNum/Var G` and `gammaNum/(Var G · Var E)`;
  without positive variances a predictor can vanish and its coefficient is not identified.
* `gammaNum_nonneg`: for convex `φ` and `α, β ≥ 0`, `E[φ(Y) G E] ≥ 0`; `gammaNum_neg_alpha`,
  `gammaNum_neg_beta` (negating either effect flips the sign) and `gammaNum_nonpos_of_concave`
  give the other weak directional inequalities. These are weak inequalities, not an equality of
  signs: a convex, strictly increasing `φ` that is affine on the observed support gives `γ^φ = 0`
  with both transformed main effects positive.
* `alphaNum_nonneg` and `betaNum_nonneg`: for nondecreasing `φ` the transformed main effects are
  weakly of the signs of `α` and `β` (they may vanish).
* The saturated two-point model `G, E ∈ {−1, 1}` (independent, equiprobable): `twoPoint_fit` shows
  the four coefficients `mTwo`, `aTwo`, `bTwo`, `cTwo` fit `φ(Y)` exactly in all four cells, and
  `cTwo_pos`, `aTwo_pos`, `bTwo_pos` and `twoPoint_sign_rule` give the strict sign rule
  `0 < γ^φ ↔ 0 < α^φ β^φ` for strictly increasing, strictly convex `φ` and nonzero `α`, `β`.

Nonzero residual noise, general laws, strict signs for general laws, the diploid corollary under
Hardy–Weinberg equilibrium and correlated `G` and `E` are not formalized here and are not stated as
theorems.

## References

* M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, "The geometry of G × E: how scaling and
  endogenous treatment effects shape interaction direction", PLOS Genetics (2026), Results,
  Theorem 1, Eq. (1), and Corollary 1; S1 Appendix §1 (assumptions A1–A6), §1.1, Eqs. (1)–(2)
  (the projection), §1.2, Eq. (8) (Theorem 1) and §1.4 (Corollary 1).
-/

open Finset

namespace Domains.Biology.StatisticalGenetics.AssociationTests.ScaleInteractionSign

variable {ι κ : Type*}

/-- **A centred association inequality.** For nonnegative weights `p` with `∑ p_i x_i = 0` and a
monotone `f`, `0 ≤ ∑ p_i f(x_i) x_i`.

Derived here: each term of `∑ p_i (f(x_i) − f(0)) x_i` is nonnegative. -/
theorem centred_monotone_sum_nonneg (s : Finset ι) (p x : ι → ℝ) {f : ℝ → ℝ} (hf : Monotone f)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∑ i ∈ s, p i * x i = 0) :
    0 ≤ ∑ i ∈ s, p i * f (x i) * x i := by
  have e : ∑ i ∈ s, p i * f (x i) * x i =
      ∑ i ∈ s, p i * ((f (x i) - f 0) * x i) + f 0 * ∑ i ∈ s, p i * x i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => by ring
  rw [e, hx, mul_zero, add_zero]
  refine sum_nonneg fun i hi => mul_nonneg (hp i hi) ?_
  rcases le_total 0 (x i) with h | h
  · exact mul_nonneg (sub_nonneg.mpr (hf h)) h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) h

/-- A convex function lies below its chord: for `x < w` and `z ∈ [x, w]`,
`φ(z)(w − x) ≤ (w − z) φ(x) + (z − x) φ(w)`; an adapter for `ConvexOn.secant_mono_aux1` that also
covers the endpoints. -/
private theorem convex_chord {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {x z w : ℝ} (hxw : x < w)
    (hxz : x ≤ z) (hzw : z ≤ w) :
    φ z * (w - x) ≤ (w - z) * φ x + (z - x) * φ w := by
  rcases eq_or_lt_of_le hxz with rfl | hxz'
  · linarith
  rcases eq_or_lt_of_le hzw with rfl | hzw'
  · linarith
  have := hφ.secant_mono_aux1 (Set.mem_univ x) (Set.mem_univ w) hxz' hzw'
  linarith

/-- A strictly convex function lies strictly below its chord in the interior; an adapter for
`StrictConvexOn.secant_strict_mono_aux1`. -/
private theorem strictConvex_chord {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ Set.univ φ) {x z w : ℝ}
    (hxz : x < z) (hzw : z < w) :
    φ z * (w - x) < (w - z) * φ x + (z - x) * φ w := by
  have := hφ.secant_strict_mono_aux1 (Set.mem_univ x) (Set.mem_univ w) hxz hzw
  linarith

/-- **Increments of a convex function grow.** For `d ≥ 0` and `x ≤ y`,
`φ(x + d) − φ(x) ≤ φ(y + d) − φ(y)`.

Derived here, from the chord inequality at `y` and `x + d` in `[x, y + d]`. -/
theorem convex_increment_mono {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {d x y : ℝ} (hd : 0 ≤ d)
    (hxy : x ≤ y) : φ (x + d) - φ x ≤ φ (y + d) - φ y := by
  rcases eq_or_lt_of_le (add_nonneg (sub_nonneg.mpr hxy) hd) with h | h
  · have hx : x = y := by linarith
    have hd0 : d = 0 := by linarith
    subst hx hd0; exact le_refl _
  · have hw : x < y + d := by linarith
    have h1 := convex_chord hφ hw hxy (by linarith)
    have h2 := convex_chord hφ hw (by linarith : x ≤ x + d) (by linarith)
    have hsum : (φ y + φ (x + d)) * (y + d - x) ≤ (φ x + φ (y + d)) * (y + d - x) := by
      nlinarith
    have := le_of_mul_le_mul_right hsum (by linarith)
    linarith

/-! ### The product law of `G` and `E` -/

/-- `E[φ(Y) G E]` for the additive phenotype `Y = μ + α E + β G`, with `G` taking value `g i` with
probability `p i` (`i ∈ s`) and, independently, `E` taking value `e j` with probability `q j`
(`j ∈ t`).

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, "The geometry of G × E: how scaling and
endogenous treatment effects shape interaction direction", PLOS Genetics (2026), Results,
Theorem 1 (the interaction coefficient of the regression of `φ(Y)` on `E`, `G` and `G E`). -/
noncomputable def gammaNum (φ : ℝ → ℝ) (μ α β : ℝ) (s : Finset ι) (p g : ι → ℝ) (t : Finset κ)
    (q e : κ → ℝ) : ℝ :=
  ∑ j ∈ t, ∑ i ∈ s, q j * p i * φ (μ + α * e j + β * g i) * g i * e j

/-- `E[φ(Y) E]` under the same product law.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (the exposure main effect of the transformed regression). -/
noncomputable def alphaNum (φ : ℝ → ℝ) (μ α β : ℝ) (s : Finset ι) (p g : ι → ℝ) (t : Finset κ)
    (q e : κ → ℝ) : ℝ :=
  ∑ j ∈ t, ∑ i ∈ s, q j * p i * φ (μ + α * e j + β * g i) * e j

/-- `E[φ(Y) G]` under the same product law.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (the genetic main effect of the transformed regression). -/
noncomputable def betaNum (φ : ℝ → ℝ) (μ α β : ℝ) (s : Finset ι) (p g : ι → ℝ) (t : Finset κ)
    (q e : κ → ℝ) : ℝ :=
  ∑ j ∈ t, ∑ i ∈ s, q j * p i * φ (μ + α * e j + β * g i) * g i

/-- **The cross moments vanish.** For independent centred `G` and `E`, `G E` has zero product
moment with `1`, `E` and `G`, and `E` with `G`. This is the algebraic part of the regression
interpretation: with probability-normalized weights and positive predictor variances, the normal
equations then give the least-squares coefficients of `φ(Y)` on `1, E, G, G E` as
`alphaNum/E[E²]`, `betaNum/E[G²]` and `gammaNum/(E[G²] E[E²])`.

Derived here.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), S1 Appendix,
§1.1, Eqs. (1)–(2) (the projection under independent centred predictors). -/
theorem products_orthogonal (s : Finset ι) (p g : ι → ℝ) (t : Finset κ) (q e : κ → ℝ)
    (hg : ∑ i ∈ s, p i * g i = 0) (he : ∑ j ∈ t, q j * e j = 0) :
    ∑ j ∈ t, ∑ i ∈ s, q j * p i * (g i * e j) = 0 ∧
      ∑ j ∈ t, ∑ i ∈ s, q j * p i * (g i * e j) * e j = 0 ∧
      ∑ j ∈ t, ∑ i ∈ s, q j * p i * (g i * e j) * g i = 0 ∧
      ∑ j ∈ t, ∑ i ∈ s, q j * p i * e j * g i = 0 := by
  have key : ∀ c : κ → ℝ, ∑ j ∈ t, ∑ i ∈ s, q j * p i * g i * c j = 0 := by
    intro c
    refine sum_eq_zero fun j _ => ?_
    have : ∑ i ∈ s, q j * p i * g i * c j = q j * c j * ∑ i ∈ s, p i * g i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this, hg, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key e; rw [← this]; exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  · have := key (fun j => e j * e j); rw [← this]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  · have : ∑ j ∈ t, ∑ i ∈ s, q j * p i * (g i * e j) * g i =
        (∑ i ∈ s, p i * g i * g i) * ∑ j ∈ t, q j * e j := by
      rw [sum_mul_sum, sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    rw [this, he, mul_zero]
  · have := key e; rw [← this]; exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- The inner genetic sum `H(c) = ∑ p_i φ(c + β g_i) g_i` is monotone in `c` for convex `φ` and
`β ≥ 0`.

Derived here, from `convex_increment_mono` and `centred_monotone_sum_nonneg`. -/
theorem innerG_monotone {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {β : ℝ} (hβ : 0 ≤ β)
    (s : Finset ι) (p g : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hg : ∑ i ∈ s, p i * g i = 0) :
    Monotone fun c => ∑ i ∈ s, p i * φ (c + β * g i) * g i := by
  intro c c' hcc'
  have hD : Monotone fun x => φ (c + β * x + (c' - c)) - φ (c + β * x) := by
    intro x y hxy
    exact convex_increment_mono hφ (sub_nonneg.mpr hcc') (by nlinarith)
  have h := centred_monotone_sum_nonneg s p g hD hp hg
  have e : ∑ i ∈ s, p i * φ (c' + β * g i) * g i - ∑ i ∈ s, p i * φ (c + β * g i) * g i =
      ∑ i ∈ s, p i * (φ (c + β * g i + (c' - c)) - φ (c + β * g i)) * g i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show c + β * g i + (c' - c) = c' + β * g i by ring]; ring
  simp only
  linarith

/-- **The interaction sign, weakly.** For convex `φ`, `α ≥ 0` and `β ≥ 0`, and independent centred
finite `G` and `E`, `E[φ(Y) G E] ≥ 0`: a convex rescaling of a noise-free additive phenotype induces
a nonnegative interaction when the two effects are nonnegative. This is a weak inequality; the
interaction can vanish (for instance when `φ` is affine on the observed support).

Derived here, from two centred association steps (first in `G`, then in `E`); the source argues by
a Taylor expansion instead.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1, Eq. (1) (`sgn γ^φ = sgn φ'' · sgn α^φ · sgn β^φ`), and S1 Appendix, §1.2, Eq. (8). -/
theorem gammaNum_nonneg {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (μ : ℝ) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (s : Finset ι) (p g : ι → ℝ) (t : Finset κ) (q e : κ → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hg : ∑ i ∈ s, p i * g i = 0) (hq : ∀ j ∈ t, 0 ≤ q j)
    (he : ∑ j ∈ t, q j * e j = 0) : 0 ≤ gammaNum φ μ α β s p g t q e := by
  have hH := innerG_monotone hφ hβ s p g hp hg
  have hF : Monotone fun x => ∑ i ∈ s, p i * φ (μ + α * x + β * g i) * g i :=
    fun x y hxy => hH (by nlinarith : μ + α * x ≤ μ + α * y)
  have h := centred_monotone_sum_nonneg t q e hF hq he
  have eq : gammaNum φ μ α β s p g t q e =
      ∑ j ∈ t, q j * (∑ i ∈ s, p i * φ (μ + α * e j + β * g i) * g i) * e j := by
    unfold gammaNum
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [eq]; exact h

/-- Negating the exposure effect flips the interaction: `γ(−α)` under the law of `E` equals `−γ(α)`
under the reflected (still centred) law of `−E`.

Derived here. -/
theorem gammaNum_neg_alpha (φ : ℝ → ℝ) (μ α β : ℝ) (s : Finset ι) (p g : ι → ℝ) (t : Finset κ)
    (q e : κ → ℝ) :
    gammaNum φ μ (-α) β s p g t q e = -gammaNum φ μ α β s p g t q (fun j => -e j) := by
  unfold gammaNum
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show μ + α * -e j + β * g i = μ + -α * e j + β * g i by ring]
  ring

/-- Negating the genetic effect flips the interaction, through the reflected law of `−G`.

Derived here. -/
theorem gammaNum_neg_beta (φ : ℝ → ℝ) (μ α β : ℝ) (s : Finset ι) (p g : ι → ℝ) (t : Finset κ)
    (q e : κ → ℝ) :
    gammaNum φ μ α (-β) s p g t q e = -gammaNum φ μ α β s p (fun i => -g i) t q e := by
  unfold gammaNum
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show μ + α * e j + β * -g i = μ + α * e j + -β * g i by ring]
  ring

/-- **Concave rescalings.** For concave `φ`, `α ≥ 0` and `β ≥ 0`, `E[φ(Y) G E] ≤ 0`.

Derived here, from `gammaNum_nonneg` applied to `−φ`.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (the factor `sgn φ''`). -/
theorem gammaNum_nonpos_of_concave {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (μ : ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (s : Finset ι) (p g : ι → ℝ) (t : Finset κ) (q e : κ → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hg : ∑ i ∈ s, p i * g i = 0) (hq : ∀ j ∈ t, 0 ≤ q j)
    (he : ∑ j ∈ t, q j * e j = 0) : gammaNum φ μ α β s p g t q e ≤ 0 := by
  have h := gammaNum_nonneg hφ.neg μ hα hβ s p g t q e hp hg hq he
  have eq : gammaNum (-φ) μ α β s p g t q e = -gammaNum φ μ α β s p g t q e := by
    unfold gammaNum
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply]; ring
  linarith

/-- **The main effects keep their signs, weakly.** For nondecreasing `φ` and `α ≥ 0`,
`E[φ(Y) E] ≥ 0`; the moment may vanish.

Derived here.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (a monotone transformation preserves the signs of the main effects). -/
theorem alphaNum_nonneg {φ : ℝ → ℝ} (hφ : Monotone φ) (μ : ℝ) {α : ℝ} (hα : 0 ≤ α) (β : ℝ)
    (s : Finset ι) (p g : ι → ℝ) (t : Finset κ) (q e : κ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ j ∈ t, 0 ≤ q j) (he : ∑ j ∈ t, q j * e j = 0) :
    0 ≤ alphaNum φ μ α β s p g t q e := by
  have hK : Monotone fun x => ∑ i ∈ s, p i * φ (μ + α * x + β * g i) := by
    intro x y hxy
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ ?_) (hp i hi)
    nlinarith
  have h := centred_monotone_sum_nonneg t q e hK hq he
  have eq : alphaNum φ μ α β s p g t q e =
      ∑ j ∈ t, q j * (∑ i ∈ s, p i * φ (μ + α * e j + β * g i)) * e j := by
    unfold alphaNum
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [eq]; exact h

/-- For nondecreasing `φ` and `β ≥ 0`, `E[φ(Y) G] ≥ 0`; the moment may vanish.

Derived here.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (a monotone transformation preserves the signs of the main effects). -/
theorem betaNum_nonneg {φ : ℝ → ℝ} (hφ : Monotone φ) (μ α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (s : Finset ι) (p g : ι → ℝ) (t : Finset κ) (q e : κ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hg : ∑ i ∈ s, p i * g i = 0) (hq : ∀ j ∈ t, 0 ≤ q j) :
    0 ≤ betaNum φ μ α β s p g t q e := by
  have hK : Monotone fun x => ∑ j ∈ t, q j * φ (μ + α * e j + β * x) := by
    intro x y hxy
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hφ ?_) (hq j hj)
    nlinarith
  have h := centred_monotone_sum_nonneg s p g hK hp hg
  have eq : betaNum φ μ α β s p g t q e =
      ∑ i ∈ s, p i * (∑ j ∈ t, q j * φ (μ + α * e j + β * g i)) * g i := by
    unfold betaNum
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [eq]; exact h

/-! ### The saturated two-point model -/

/-- The intercept of `φ(Y)` on `1, E, G, G E` in the model with `G, E ∈ {−1, 1}` independent and
equiprobable and `Y = μ + α E + β G`.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (the regression of `φ(Y)` on `E`, `G` and `G E`). -/
noncomputable def mTwo (φ : ℝ → ℝ) (μ α β : ℝ) : ℝ :=
  (φ (μ + α + β) + φ (μ + α - β) + φ (μ - α + β) + φ (μ - α - β)) / 4

/-- The exposure coefficient in the two-point model.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (`α^φ`). -/
noncomputable def aTwo (φ : ℝ → ℝ) (μ α β : ℝ) : ℝ :=
  (φ (μ + α + β) + φ (μ + α - β) - φ (μ - α + β) - φ (μ - α - β)) / 4

/-- The genetic coefficient in the two-point model.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (`β^φ`). -/
noncomputable def bTwo (φ : ℝ → ℝ) (μ α β : ℝ) : ℝ :=
  (φ (μ + α + β) - φ (μ + α - β) + φ (μ - α + β) - φ (μ - α - β)) / 4

/-- The interaction coefficient in the two-point model.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (`γ^φ`). -/
noncomputable def cTwo (φ : ℝ → ℝ) (μ α β : ℝ) : ℝ :=
  (φ (μ + α + β) - φ (μ + α - β) - φ (μ - α + β) + φ (μ - α - β)) / 4

/-- **The saturated fit.** In all four cells, `φ(μ + α e + β g) = m + a e + b g + c g e`; the four
coefficients therefore fit `φ(Y)` with zero residual, so they are the least-squares coefficients.

Derived here. -/
theorem twoPoint_fit (φ : ℝ → ℝ) (μ α β : ℝ) {e g : ℝ} (he : e = 1 ∨ e = -1)
    (hg : g = 1 ∨ g = -1) :
    φ (μ + α * e + β * g) =
      mTwo φ μ α β + aTwo φ μ α β * e + bTwo φ μ α β * g + cTwo φ μ α β * (g * e) := by
  unfold mTwo aTwo bTwo cTwo
  rcases he with rfl | rfl <;> rcases hg with rfl | rfl <;>
    simp only [mul_one, mul_neg_one, ← sub_eq_add_neg] <;> ring

/-- Two interior points with the same sum as the endpoints: for strictly convex `φ`,
`x < z₁, z₂ < w` and `z₁ + z₂ = x + w`, `φ z₁ + φ z₂ < φ x + φ w`.

Derived here. -/
theorem strictConvex_pair {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ Set.univ φ) {x z₁ z₂ w : ℝ}
    (h1 : x < z₁) (h1' : z₁ < w) (h2 : x < z₂) (h2' : z₂ < w) (hs : z₁ + z₂ = x + w) :
    φ z₁ + φ z₂ < φ x + φ w := by
  have c1 := strictConvex_chord hφ h1 h1'
  have c2 := strictConvex_chord hφ h2 h2'
  have hz2 : z₂ = x + w - z₁ := by linarith
  subst hz2
  have key : (φ z₁ + φ (x + w - z₁)) * (w - x) < (φ x + φ w) * (w - x) := by nlinarith
  exact lt_of_mul_lt_mul_right key (by linarith)

/-- **Strict interaction sign.** For strictly convex `φ` and `α, β > 0`, `γ^φ > 0`.

Derived here.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1. -/
theorem cTwo_pos {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ Set.univ φ) (μ : ℝ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) : 0 < cTwo φ μ α β := by
  have h := strictConvex_pair hφ (by linarith : μ - α - β < μ + α - β)
    (by linarith : μ + α - β < μ + α + β) (by linarith : μ - α - β < μ - α + β)
    (by linarith : μ - α + β < μ + α + β) (by ring)
  unfold cTwo
  linarith

/-- For strictly increasing `φ` and `α > 0`, `α^φ > 0`.

Derived here.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (a monotone transformation preserves the signs of the main effects). -/
theorem aTwo_pos {φ : ℝ → ℝ} (hφ : StrictMono φ) (μ : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    0 < aTwo φ μ α β := by
  have h1 := hφ (by linarith : μ - α + β < μ + α + β)
  have h2 := hφ (by linarith : μ - α - β < μ + α - β)
  unfold aTwo
  linarith

/-- For strictly increasing `φ` and `β > 0`, `β^φ > 0`.

Derived here.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1 (a monotone transformation preserves the signs of the main effects). -/
theorem bTwo_pos {φ : ℝ → ℝ} (hφ : StrictMono φ) (μ α : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < bTwo φ μ α β := by
  have h1 := hφ (by linarith : μ + α - β < μ + α + β)
  have h2 := hφ (by linarith : μ - α - β < μ - α + β)
  unfold bTwo
  linarith

/-- Negating `α` negates `γ^φ`.

Derived here. -/
theorem cTwo_neg_alpha (φ : ℝ → ℝ) (μ α β : ℝ) : cTwo φ μ (-α) β = -cTwo φ μ α β := by
  unfold cTwo
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Negating `β` negates `γ^φ`.

Derived here. -/
theorem cTwo_neg_beta (φ : ℝ → ℝ) (μ α β : ℝ) : cTwo φ μ α (-β) = -cTwo φ μ α β := by
  unfold cTwo
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Negating `α` negates `α^φ`.

Derived here. -/
theorem aTwo_neg_alpha (φ : ℝ → ℝ) (μ α β : ℝ) : aTwo φ μ (-α) β = -aTwo φ μ α β := by
  unfold aTwo
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Negating `β` negates `β^φ`.

Derived here. -/
theorem bTwo_neg_beta (φ : ℝ → ℝ) (μ α β : ℝ) : bTwo φ μ α (-β) = -bTwo φ μ α β := by
  unfold bTwo
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- **The strict sign rule in the two-point model.** For strictly convex, strictly increasing `φ`
and nonzero `α`, `β`, `γ^φ > 0` exactly when `α^φ β^φ > 0`; all three coefficients are then
nonzero, so `sgn γ^φ = sgn α^φ · sgn β^φ`.

Derived here.

Source: M. Sadowski, A. W. Dahl, N. Zaitlen and R. Border, PLOS Genetics (2026), Results,
Theorem 1, Eq. (1) (`sgn γ^φ = sgn φ'' · sgn α^φ · sgn β^φ`), and S1 Appendix, §1.2, Eq. (8). -/
theorem twoPoint_sign_rule {φ : ℝ → ℝ} (hc : StrictConvexOn ℝ Set.univ φ) (hm : StrictMono φ)
    (μ : ℝ) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    0 < cTwo φ μ α β ↔ 0 < aTwo φ μ α β * bTwo φ μ α β := by
  have rα := cTwo_neg_alpha φ μ (-α) β
  have rβ := cTwo_neg_beta φ μ α (-β)
  have rαβ := cTwo_neg_beta φ μ (-α) (-β)
  have ra := aTwo_neg_alpha φ μ (-α) β
  have rb := bTwo_neg_beta φ μ α (-β)
  simp only [neg_neg] at rα rβ rαβ ra rb
  rcases lt_or_gt_of_ne hα with ha | ha <;> rcases lt_or_gt_of_ne hβ with hb | hb
  · have hc' := cTwo_pos hc μ (neg_pos.mpr ha) (neg_pos.mpr hb)
    have ha' := aTwo_pos hm μ (neg_pos.mpr ha) β
    have hb' := bTwo_pos hm μ α (neg_pos.mpr hb)
    constructor <;> intro _ <;> nlinarith
  · have hc' := cTwo_pos hc μ (neg_pos.mpr ha) hb
    have ha' := aTwo_pos hm μ (neg_pos.mpr ha) β
    have hb' := bTwo_pos hm μ α hb
    constructor <;> intro _ <;> nlinarith
  · have hc' := cTwo_pos hc μ ha (neg_pos.mpr hb)
    have ha' := aTwo_pos hm μ ha β
    have hb' := bTwo_pos hm μ α (neg_pos.mpr hb)
    constructor <;> intro _ <;> nlinarith
  · have hc' := cTwo_pos hc μ ha hb
    have ha' := aTwo_pos hm μ ha β
    have hb' := bTwo_pos hm μ α hb
    constructor <;> intro _ <;> nlinarith

end Domains.Biology.StatisticalGenetics.AssociationTests.ScaleInteractionSign
