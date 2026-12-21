/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.PredictiveCodingGreen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Green-function and bounded-data targets for predictive coding

These targets complement the proved modal classification in
`Domains.Biology.Neuroscience.PredictiveCodingAmplification`. They use its actual multiplier
and recurrence, not an abstract kernel. No Green-function representation or uniform bound
is asserted to have been proved in Lean. The finite-tangency hypothesis retains the source's
local error inside the exponential and does not assume the desired operator bound.

Source: Faye, Fouilhé and VanRullen, Bulletin of Mathematical Biology 85 (2023),
https://doi.org/10.1007/s11538-023-01186-9, equations (6), (11)–(14) and Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.PredictiveCodingGreenWanted

open Domains.Biology.Neuroscience.PredictiveCodingAmplification

/-- For real model weights with `0 ≤ b < 1` and `0 ≤ a + l ≤ 1`, the Fourier coefficients
`green a b l n j` are absolutely summable in the integer layer at each natural time,
are real, equal the Dirac sequence at time zero, and satisfy the complexified identity-weight
layer recurrence on the entire two-sided lattice. The sum constraint specifies the source's
model; it is retained separately from the denominator constraint.

Source: Faye–Fouilhé–VanRullen (2023), equation (6), “Wave Propagation on an Infinite Depth
Network”, equations (11)–(13), and the Dirac initial sequence immediately before (13). -/
public theorem_wanted green_fundamental (a b l : ℝ) (hb : 0 ≤ b) (hb' : b < 1)
    (_hs : 0 ≤ a + l ∧ a + l ≤ 1) :
    (∀ n : ℕ, Summable (fun j : ℤ => ‖green a b l n j‖)) ∧
      (∀ (n : ℕ) (j : ℤ), (green a b l n j).im = 0) ∧
      (∀ j : ℤ, green a b l 0 j = if j = 0 then 1 else 0) ∧
      IsSolution (a : ℂ) b l (green a b l)

/-- For real weights with `0 ≤ b < 1` and `0 ≤ a + l ≤ 1`, let a real initial sequence `h`
on integer layers have `|h(j)| ≤ M` for every layer, for some real bound `M`.
At every natural time and layer the real convolution defining `response` converges absolutely.
It satisfies the identity-weight recurrence at every integer layer and starts from `h`.
The assertion concerns this convolution solution, not unrestricted unbounded solutions of
the implicit recurrence. The source's sum constraint is retained as the model domain.

Source: Faye–Fouilhé–VanRullen (2023), equations (6), (11), (13)–(14), and the bounded-initial-
sequence setting of the stability definitions following (14). -/
public theorem_wanted response_isSolution (a b l : ℝ) (hb : 0 ≤ b) (hb' : b < 1)
    (_hs : 0 ≤ a + l ∧ a + l ≤ 1) (h : ℤ → ℝ) (M : ℝ)
    (hh : ∀ j : ℤ, |h j| ≤ M) :
    (∀ (n : ℕ) (j : ℤ),
      Summable (fun k : ℤ => |(green a b l n (j - k)).re * h k|)) ∧
      IsSolution a b l (response a b l h) ∧
      ∀ j : ℤ, response a b l h 0 j = h j

/-- For real model weights with `0 ≤ b < 1` and `0 ≤ a + l ≤ 1`, the `n`-th root of
`∑ j, ‖green a b l n j‖` tends, as natural time tends to infinity, to the supremum of
`‖amplification a b l θ‖` over `θ ∈ [-π,π]`. The real power is evaluated at positive times
in the limit; its totalized time-zero value changes no asymptotic claim. The sum constraint
specifies the source model.

Source: Faye–Fouilhé–VanRullen (2023), “Wave Propagation on an Infinite Depth Network”,
the displayed root-limit formula preceding Theorem 1, attributed there to Riesz and Nagy (1955).
That book was not read here; the journal passage presents the formula as an established result. -/
public theorem_wanted green_norm_root_limit (a b l : ℝ) (hb : 0 ≤ b) (hb' : b < 1)
    (_hs : 0 ≤ a + l ∧ a + l ≤ 1) :
    Filter.Tendsto (fun n : ℕ => (∑' j : ℤ, ‖green a b l n j‖) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds (sSup ((fun θ : ℝ => ‖amplification a b l θ‖) ''
        Set.Icc (-Real.pi) Real.pi)))

/-- Suppose the real weights satisfy `0 ≤ b < 1` and `0 ≤ a + l ≤ 1`.
If the amplification has finitely many unit-modulus frequencies in `[-π,π]`, modulus strictly
less than one elsewhere on that interval, and at each such frequency an expansion
`amplification(θₖ+θ)/amplification(θₖ) = exp(-i c θ - σ θ^(2μ) + O(θ^(2μ+1)))`
as `θ → 0`, with real `c`, positive integer `μ` and `Re(σ) > 0`,
there is a single constant `C > 0` such that every real initial sequence bounded by `M`
has `|response a b l h n j| ≤ C M` at every positive natural time and integer layer.
`C` may depend on the model weights but not on the initial sequence, its bound, time or layer.
The finite-tangency condition is the hypothesis, not a substituted stability conclusion.

Source: Faye–Fouilhé–VanRullen (2023), Theorem 1 and the definition of marginal stability
following equation (14). The theorem is attributed there to Thomée (1965), Diaconis and
Saloff-Coste (2014), Randles and Saloff-Coste (2015), Coulombel and Faye (2022), and
Coeuret (2022); these works were not separately read here. -/
public theorem_wanted marginal_stability (a b l : ℝ) (hb : 0 ≤ b) (hb' : b < 1)
    (_hs : 0 ≤ a + l ∧ a + l ≤ 1) (ht : HasFiniteDissipativeTangencies a b l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℤ → ℝ) (M : ℝ), (∀ j : ℤ, |h j| ≤ M) →
      ∀ (n : ℕ), 1 ≤ n → ∀ j : ℤ, |response a b l h n j| ≤ C * M

end WantedExt.Biology.Neuroscience.PredictiveCodingGreenWanted
