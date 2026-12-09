/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Sign-split positivity rule for nonstandard finite difference schemes

Population models `ξ̇ = f(ξ, K)` must keep densities nonnegative, which explicit
Euler schemes fail to do for large steps. A nonstandard finite difference (NSFD)
scheme in Mickens' sense replaces the step `Δt` by the denominator function
`φ(Δt) = (1 - e^{-qΔt}) / q` and nonlinear terms by nonlocal discrete
representations, giving `(ξ_{n+1} - ξ_n) / φ(Δt) = F(ξ_n, ξ_{n+1}, K)`.

For a right-hand side term of the form `f(ξ, K) = (-1)^p ξ^m g(ξ, K)` with
`m ∈ ℕ⁺` and `p ∈ {0, 1}` and `g > 0`, the sign-split discretization keeps gain
terms explicit while each loss term is made implicit in exactly one factor of
the state, giving the loss update a nonnegative numerator and a positive denominator: with
`F(ξ_n, ξ_{n+1}, K) = ((-1)^p / 2) [(1 - (-1)^{p+1}) ξ_n^m
+ (1 - (-1)^p) ξ_n^{m-1} ξ_{n+1}] g(ξ_n, K)`, the scheme gives
`ξ_{n+1} = ξ_n + φ(Δt) g(ξ_n, K) ξ_n^m` for `p = 0` and
`ξ_{n+1} = ξ_n / (1 + φ(Δt) g(ξ_n, K) ξ_n^{m-1})` for `p = 1`, so `ξ_n ≥ 0`
implies `0 ≤ ξ_{n+1}(p=1) ≤ ξ_n ≤ ξ_{n+1}(p=0)` for every step size. The proof
evaluates the discretization at `p = 0` and `p = 1`, solves the scheme equation
for `ξ_{n+1}`, bounds the denominator function via `Real.exp_lt_one_iff` and
`Real.exp_pos`, and derives the ordering from the sign of each update.

## Main results

* `WantedExt.Biology.SignSplitPositivityWanted.mickensDenom`: the Mickens
  denominator function `φ(Δt) = (1 - e^{-qΔt}) / q`.
* `WantedExt.Biology.SignSplitPositivityWanted.signSplitF`: the sign-split
  discretization of `(-1)^p ξ^m g(ξ, K)`, explicit for gain terms and implicit
  in exactly one factor of the state for loss terms.
* `WantedExt.Biology.SignSplitPositivityWanted.sign_split_positivity`: the
  sign-split discretization preserves positivity, with the explicit updates for
  `p = 0` and `p = 1` and `0 ≤ ξ_{n+1}(p=1) ≤ ξ_n ≤ ξ_{n+1}(p=0)`.

## References

* Gianluca Gabbriellini, "Aphids, Ants and Ladybirds: a mathematical model
  predicting their population dynamics", arXiv:1905.05244 (2019), Section 2
  (continuous AAL model), Section 3 (NSFD rules, Definition 3.1 and Theorem 3.1,
  worked example), Section 4 (stability of the discrete fixed points),
  https://doi.org/10.48550/arXiv.1905.05244.
-/

@[expose] public section

namespace WantedExt.Biology.SignSplitPositivityWanted

/-- **Mickens denominator function.** $\varphi(\Delta t) = (1 - e^{-q\Delta t}) / q$ for real `q`
and $\Delta t$ ($0$ when $q = 0$), the step-size replacement of a nonstandard finite difference
scheme. Gabbriellini uses it for $\Delta t > 0$, with `q` chosen by the eigenvalue condition (7).

Source: Gabbriellini (2019), Section 3. -/
noncomputable def mickensDenom (q dt : ℝ) : ℝ :=
  (1 - Real.exp (-q * dt)) / q

/-- **Sign-split discretization.** Let $p,m$ be natural numbers, $x,y$ the old and new real states,
$K$ a parameter in a type $P$, and $g$ a real-valued function of state and parameter. The value is
$x^m g(x,K)$ for even $p$ and $-x^{\max(m-1,0)}y\,g(x,K)$ for odd $p$. For $m\ge1$, the odd
branch replaces one of the $m$ state factors by the new state.

Source: Gabbriellini (2019), Section 3, Theorem 3.1. -/
noncomputable def signSplitF (p m : ℕ) {P : Type*} (g : ℝ → P → ℝ)
    (ξn ξnp1 : ℝ) (K : P) : ℝ :=
  (((-1 : ℝ) ^ p) / 2) * (((1 - ((-1 : ℝ) ^ (p + 1))) * ξn ^ m +
    (1 - ((-1 : ℝ) ^ p)) * ξn ^ (m - 1) * ξnp1) * g ξn K)

private lemma mickensDenom_pos (q dt : ℝ) (hq : 0 < q) (hdt : 0 < dt) :
    0 < mickensDenom q dt := by
  have hneg : -q * dt < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) hdt
  have hexp : Real.exp (-q * dt) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hnum : 0 < 1 - Real.exp (-q * dt) := by linarith
  unfold mickensDenom
  exact div_pos hnum hq

private lemma mickensDenom_lt_one_div (q dt : ℝ) (hq : 0 < q) :
    mickensDenom q dt < 1 / q := by
  have hexp : 0 < Real.exp (-q * dt) := Real.exp_pos _
  have hqne : q ≠ 0 := ne_of_gt hq
  unfold mickensDenom
  rw [div_lt_iff₀ hq, one_div_mul_cancel hqne]
  linarith

private lemma signSplitF_zero (m : ℕ) {P : Type*} (g : ℝ → P → ℝ)
    (ξn ξnp1 : ℝ) (K : P) :
    signSplitF 0 m g ξn ξnp1 K = ξn ^ m * g ξn K := by
  norm_num [signSplitF]; ring

private lemma signSplitF_one (m : ℕ) {P : Type*} (g : ℝ → P → ℝ)
    (ξn ξnp1 : ℝ) (K : P) :
    signSplitF 1 m g ξn ξnp1 K = -(ξn ^ (m - 1) * ξnp1 * g ξn K) := by
  norm_num [signSplitF]; ring

set_option linter.unusedVariables false in
/-- **Sign-split positivity rule.** Suppose a right-hand side term has the form
`f(ξ, K) = (-1)^p ξ^m g(ξ, K)` with `m ∈ ℕ⁺`, `p ∈ {0, 1}`, and `g > 0` for all
`ξ` and all parameters `K` satisfying the positivity predicate `Pos`, where `K`
ranges over an arbitrary parameter domain `P` (for example a tuple of positive
reals, with `P = Fin n → ℝ` and `Pos K = ∀ i, 0 < K i`). Let `K` satisfy `Pos K`,
let `q > 0` (the eigenvalue-based choice of `q` concerns elementary stability and
is not stated here), `Δt > 0` and `ξ_n ≥ 0`, and let `ξ_{n+1}` satisfy the scheme
`(ξ_{n+1} - ξ_n) / φ(Δt) = F(ξ_n, ξ_{n+1}, K)` with the sign-split discretization
`F = signSplitF`. Then `0 < φ(Δt) < 1 / q`,
`ξ_{n+1} = ξ_n + φ(Δt) g(ξ_n, K) ξ_n^m` for `p = 0`,
`ξ_{n+1} = ξ_n / (1 + φ(Δt) g(ξ_n, K) ξ_n^{m-1})` for `p = 1`, and
`0 ≤ ξ_{n+1}(p=1) ≤ ξ_n ≤ ξ_{n+1}(p=0)`. Gabbriellini states the rule for `g`
depending non-polynomially on `ξ` and always positive, with parameters
`K_1, K_2, …`. The source does not prove `φ(Δt) < 1 / q`.

Source: Gabbriellini (2019), Section 3, Theorem 3.1. -/
public theorem sign_split_positivity {P : Type*} (Pos : P → Prop)
    (m : ℕ) (hm : 1 ≤ m)
    (p : ℕ) (hp : p = 0 ∨ p = 1)
    (g : ℝ → P → ℝ) (hg : ∀ ξ K, Pos K → 0 < g ξ K)
    (K : P) (hK : Pos K)
    (f : ℝ → ℝ) (hf : ∀ ξ, f ξ = (-1 : ℝ) ^ p * ξ ^ m * g ξ K)
    (q dt : ℝ) (hq : 0 < q) (hdt : 0 < dt)
    (ξn : ℝ) (hξ : 0 ≤ ξn)
    (ξnp1 : ℝ)
    (hscheme : (ξnp1 - ξn) / mickensDenom q dt = signSplitF p m g ξn ξnp1 K) :
    0 < mickensDenom q dt ∧ mickensDenom q dt < 1 / q ∧
    (p = 0 → ξnp1 = ξn + mickensDenom q dt * g ξn K * ξn ^ m) ∧
    (p = 1 → ξnp1 = ξn / (1 + mickensDenom q dt * g ξn K * ξn ^ (m - 1))) ∧
    0 ≤ ξnp1 ∧ (p = 1 → ξnp1 ≤ ξn) ∧ (p = 0 → ξn ≤ ξnp1) := by
  have hgK : 0 < g ξn K := hg ξn K hK
  have hφ : 0 < mickensDenom q dt := mickensDenom_pos q dt hq hdt
  have hφlt : mickensDenom q dt < 1 / q := mickensDenom_lt_one_div q dt hq
  have hφne : mickensDenom q dt ≠ 0 := ne_of_gt hφ
  have hpow : 0 ≤ ξn ^ m := pow_nonneg hξ m
  have hpow' : 0 ≤ ξn ^ (m - 1) := pow_nonneg hξ (m - 1)
  have hT0 : 0 ≤ mickensDenom q dt * g ξn K * ξn ^ m :=
    mul_nonneg (mul_nonneg hφ.le hgK.le) hpow
  have hA : 0 ≤ mickensDenom q dt * g ξn K * ξn ^ (m - 1) :=
    mul_nonneg (mul_nonneg hφ.le hgK.le) hpow'
  have hexp0 : p = 0 → ξnp1 = ξn + mickensDenom q dt * g ξn K * ξn ^ m := by
    intro hp0
    subst hp0
    rw [signSplitF_zero, div_eq_iff hφne] at hscheme
    linear_combination hscheme
  have hD : 0 < 1 + mickensDenom q dt * g ξn K * ξn ^ (m - 1) :=
    add_pos_of_pos_of_nonneg one_pos hA
  have hexp1 : p = 1 → ξnp1 = ξn / (1 + mickensDenom q dt * g ξn K * ξn ^ (m - 1)) := by
    intro hp1
    subst hp1
    rw [signSplitF_one, div_eq_iff hφne] at hscheme
    rw [eq_div_iff (ne_of_gt hD)]
    linear_combination hscheme
  have h1D : 1 ≤ 1 + mickensDenom q dt * g ξn K * ξn ^ (m - 1) :=
    le_add_of_nonneg_right hA
  refine ⟨hφ, hφlt, hexp0, hexp1, ?_, ?_, ?_⟩
  · rcases hp with rfl | rfl
    · rw [hexp0 rfl]
      exact add_nonneg hξ hT0
    · rw [hexp1 rfl]
      exact div_nonneg hξ hD.le
  · intro hp1
    subst hp1
    rw [hexp1 rfl]
    exact div_le_self hξ h1D
  · intro hp0
    subst hp0
    rw [hexp0 rfl]
    exact le_add_of_nonneg_right hT0

end WantedExt.Biology.SignSplitPositivityWanted
