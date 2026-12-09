/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sign-split positivity rule for nonstandard finite difference schemes

Population models `ξ̇ = f(ξ, K)` must keep densities nonnegative, which explicit
Euler schemes fail to do for large steps. A nonstandard finite difference (NSFD)
scheme in Mickens' sense replaces the step `Δt` by the denominator function
`φ(Δt) = (1 - e^{-qΔt}) / q` and nonlinear terms by nonlocal discrete
representations, giving `(ξ_{n+1} - ξ_n) / φ(Δt) = F(ξ_n, ξ_{n+1}, K)`.

For a right-hand side term of the form `f(ξ, K) = (-1)^p ξ^m g(ξ, K)` with
`m ∈ ℕ⁺` and `p ∈ {0, 1}` and `g > 0`, the sign-split discretization keeps gain
terms explicit while each loss term is made implicit in exactly one factor of
the state, turning the update into a ratio of positive quantities: with
`F(ξ_n, ξ_{n+1}, K) = ((-1)^p / 2) [(1 - (-1)^{p+1}) ξ_n^m
+ (1 - (-1)^p) ξ_n^{m-1} ξ_{n+1}] g(ξ_n, K)`, the scheme gives
`ξ_{n+1} = ξ_n + φ(Δt) g(ξ_n, K) ξ_n^m` for `p = 0` and
`ξ_{n+1} = ξ_n / (1 + φ(Δt) g(ξ_n, K) ξ_n^{m-1})` for `p = 1`, so `ξ_n ≥ 0`
implies `0 ≤ ξ_{n+1}(p=1) ≤ ξ_n ≤ ξ_{n+1}(p=0)` for every step size.

Sources: Gianluca Gabbriellini, "Aphids, Ants and Ladybirds: a mathematical model
predicting their population dynamics", arXiv:1905.05244 (2019), Section 2
(continuous AAL model), Section 3 (NSFD rules, Definition 3.1 and Theorem 3.1,
worked example), Section 4 (stability of the discrete fixed points),
https://doi.org/10.48550/arXiv.1905.05244.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.SignSplitPositivityWanted

/-- **Mickens denominator function.** $\varphi(\Delta t) = (1 - e^{-q\Delta t}) / q$ for real `q`
and $\Delta t$ ($0$ when $q = 0$), the step-size replacement of a nonstandard finite difference
scheme. Gabbriellini uses it for $\Delta t > 0$, with `q` chosen by the eigenvalue condition (7).

Source: Gabbriellini (2019), Section 3. -/
noncomputable def mickensDenom (q dt : ℝ) : ℝ :=
  (1 - Real.exp (-q * dt)) / q

/-- **Sign-split discretization.** Nonlocal discrete representation of the term
`f(ξ, K) = (-1)^p ξ^m g(ξ, K)`: gain terms (`p = 0`) stay explicit, while loss
terms (`p = 1`) are made implicit in exactly one factor of the state.

Source: Gabbriellini (2019), Section 3, Theorem 3.1. -/
noncomputable def signSplitF (p m : ℕ) {P : Type*} (g : ℝ → P → ℝ)
    (ξn ξnp1 : ℝ) (K : P) : ℝ :=
  (((-1 : ℝ) ^ p) / 2) * (((1 - ((-1 : ℝ) ^ (p + 1))) * ξn ^ m +
    (1 - ((-1 : ℝ) ^ p)) * ξn ^ (m - 1) * ξnp1) * g ξn K)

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
public theorem_wanted sign_split_positivity {P : Type*} (Pos : P → Prop)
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
    0 ≤ ξnp1 ∧ (p = 1 → ξnp1 ≤ ξn) ∧ (p = 0 → ξn ≤ ξnp1)

end WantedExt.Biology.SignSplitPositivityWanted
