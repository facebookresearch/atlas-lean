/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace WantedExt.Biology.QuasiSteadyStateSlidingModesWanted

/-- A binomial fast flux in direction `ν`, with a common polynomial denominator.
A single QSS equation uses a coordinate direction; a reversible QE reaction uses its
stoichiometric direction. Slow contributions are frozen in this fast subsystem. -/
structure BinomialFastSystem (n m : ℕ) where
  c₁ : ℝ
  c₂ : ℝ
  α : Fin n → ℕ
  β : Fin n → ℕ
  ν : Fin n → ℝ
  b : Fin (m + 1) → ℝ
  γ : Fin (m + 1) → Fin n → ℕ

/-- Evaluation of a monomial on concentration coordinates. -/
def monomial {n : ℕ} (c : ℝ) (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  c * ∏ i, x i ^ α i

/-- Logarithmic magnitude of a positive monomial. -/
noncomputable def monomialScore {n : ℕ} (c : ℝ) (α : Fin n → ℕ)
    (u : Fin n → ℝ) : ℝ :=
  Real.log c + ∑ i, (α i : ℝ) * u i

/-- Normal covector of the binomial balance hyperplane. -/
def normal {n m : ℕ} (s : BinomialFastSystem n m) : Fin n → ℝ :=
  fun i => (s.α i : ℝ) - (s.β i : ℝ)

/-- Pairing with the normal covector, in logarithmic coordinates. -/
def normalComponent {n m : ℕ} (s : BinomialFastSystem n m) (v : Fin n → ℝ) : ℝ :=
  ∑ i, normal s i * v i

/-- The set of logarithmic coordinates `u` where the two logarithmic monomial magnitudes balance, `⟨α - β, u⟩ = log c₂ - log c₁` (an affine hyperplane when `α ≠ β`). -/
noncomputable def balanceHyperplane {n m : ℕ} (s : BinomialFastSystem n m) :
    Set (Fin n → ℝ) :=
  {u | normalComponent s u = Real.log s.c₂ - Real.log s.c₁}

/-- The QE/QSS balance equation pulled back from positive concentrations by `exp`. -/
noncomputable def balanceSet {n m : ℕ} (s : BinomialFastSystem n m) : Set (Fin n → ℝ) :=
  {u | monomial s.c₁ s.α (fun i => Real.exp (u i)) =
    monomial s.c₂ s.β (fun i => Real.exp (u i))}

/-- Maximum ties of the two distinct terms of the pruned binomial. -/
noncomputable def tropicalVariety {n m : ℕ} (s : BinomialFastSystem n m) :
    Set (Fin n → ℝ) :=
  {u | monomialScore s.c₁ s.α u =
      max (monomialScore s.c₁ s.α u) (monomialScore s.c₂ s.β u) ∧
    monomialScore s.c₂ s.β u =
      max (monomialScore s.c₁ s.α u) (monomialScore s.c₂ s.β u)}

/-- The common denominator evaluated on positive concentrations. -/
noncomputable def denominator {n m : ℕ} (s : BinomialFastSystem n m)
    (u : Fin n → ℝ) : ℝ :=
  ∑ k, monomial (s.b k) (s.γ k) (fun i => Real.exp (u i))

/-- Maximum logarithmic magnitude of the nonempty finite denominator support. -/
noncomputable def denominatorScore {n m : ℕ} (s : BinomialFastSystem n m)
    (u : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun k => monomialScore (s.b k) (s.γ k) u)

/-- Smooth fast field in log coordinates, including the factor `1 / x_i`. -/
noncomputable def smoothFast {n m : ℕ} (s : BinomialFastSystem n m)
    (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => s.ν i *
    (monomial s.c₁ s.α (fun j => Real.exp (u j)) -
      monomial s.c₂ s.β (fun j => Real.exp (u j))) /
    (denominator s u * Real.exp (u i))

/-- The two extensions of the tropical fast field to the switching hyperplane.
`true` is the side where the positive monomial dominates, `false` the negative side. -/
noncomputable def tropicalBranch {n m : ℕ} (s : BinomialFastSystem n m)
    (positive : Bool) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (if positive then s.ν i else -s.ν i) *
    Real.exp ((if positive then monomialScore s.c₁ s.α u else monomialScore s.c₂ s.β u) -
      denominatorScore s u - u i)

/-- Strict normal attraction of the smooth fast equilibria: the derivative of their normal
velocity under a normal displacement is negative. This is a smooth linearization condition,
not a condition imposed on the tropical branches. -/
noncomputable def IsNormallyAttracting {n m : ℕ} (s : BinomialFastSystem n m) : Prop :=
  ∀ u ∈ balanceHyperplane s, ∃ rate : ℝ, rate < 0 ∧
    HasDerivAt (fun t : ℝ => normalComponent s
      (smoothFast s (fun i => u i + t * normal s i))) rate 0

/-- Attracting Filippov sliding: the two limiting fields point inward, and a strictly
interior convex combination has zero normal component at every point of the hyperplane. -/
noncomputable def HasAttractingSliding {n m : ℕ} (s : BinomialFastSystem n m) : Prop :=
  ∀ u ∈ balanceHyperplane s,
    0 < normalComponent s (tropicalBranch s false u) ∧
    normalComponent s (tropicalBranch s true u) < 0 ∧
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      normalComponent s ((1 - θ) • tropicalBranch s false u +
        θ • tropicalBranch s true u) = 0

/-- A sliding solution on a finite interval, with a genuine differential equation for an
interior convex combination of the two limiting fields. -/
def IsSlidingSolution {n : ℕ} (H : Set (Fin n → ℝ))
    (Fneg Fpos : (Fin n → ℝ) → Fin n → ℝ) (z : ℝ → Fin n → ℝ) (T : ℝ) : Prop :=
  ContinuousOn z (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, z t ∈ H) ∧
    ∀ t ∈ Set.Ioo 0 T, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt z ((1 - θ) • Fneg (z t) + θ • Fpos (z t)) t

/-- Positive domain on which `y/4` is dominated by the constant monomial at level `log 2`. -/
def exampleDomain : Set (Fin 2 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < 2}

/-- A rational biochemical field with unit denominators: `x' = 1 - x + y/4`, `y' = 1`. -/
noncomputable def exampleSmooth (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 - x 0 + x 1 / 4 else 1

/-- Tropical branches of `exampleSmooth`, in log coordinates on `exampleDomain`.
`true` selects the positive monomial `1`, `false` the negative monomial `-x`.
Pruning the dominated `y/4` leaves the stable fast binomial `1 - x`. -/
noncomputable def exampleBranch (positive : Bool) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then (if positive then Real.exp (-u 0) else -1)
    else Real.exp (-u 1)

/-- An explicit smooth concentration trajectory `t ↦ (x, y) = (1 + t/4, 1 + t)` starting on `x = 1`. -/
noncomputable def exampleSmoothTrace (t : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 + t / 4 else 1 + t

/-- An explicit tropical sliding trajectory, in logarithmic coordinates: `t ↦ u = (0, log (1 + t))`. -/
noncomputable def exampleSlidingTrace (t : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then 0 else Real.log (1 + t)

/-- **Binomial QE/QSS manifolds and sliding.** For a pruned fast flux
`ν (M₁ - M₂) / Q`, its fast equilibrium equation, monomial balance, maximum-tie tropical
variety, and affine log hyperplane coincide. Strict normal attraction of the smooth fast
system implies attracting Filippov sliding of its tropicalization. Sliding does not imply
continued smooth tracking: the explicit rational system `x' = 1 - x + y/4`, `y' = 1` has a
smooth trajectory that exits a positive log-distance tolerance while a tropical sliding
trajectory continues on `x = 1`.

The fast-system formulation freezes slow contributions and covers a single QSS equation
(`ν` a coordinate vector) or a reversible QE reaction (`ν` its stoichiometric vector).
Stability is stated as strict normal attraction, the transverse linearization condition.
The binomial has positive magnitudes and distinct exponents, with a nonzero fast direction;
the denominator has distinct exponents, nonempty finite support and positive coefficients,
so division is valid.
The existential example includes its ODE, positive domain, dominance bound, sliding equation,
an initial tracking interval for every sufficiently small positive tolerance, and a later
departure before that sliding interval ends.

Source: V. Noel, D. Grigoriev, S. Vakulenko and O. Radulescu, "Tropical Geometries and
Dynamics of Biochemical Networks Application to Hybrid Cell Cycle Models", Electronic Notes
in Theoretical Computer Science 284 (2012), 75–91, Theorem 1 (the first two clauses, in the
source's general QE/QSS setting), https://doi.org/10.1016/j.entcs.2012.05.016;
arXiv:1109.4085, https://doi.org/10.48550/arXiv.1109.4085. The fast-system formulation and
the explicit example of the third clause are not in the source. -/
theorem_wanted binomial_qss_sliding_and_converse_failure
    {n m : ℕ} (s : BinomialFastSystem n m)
    (hc₁ : 0 < s.c₁) (hc₂ : 0 < s.c₂) (hαβ : s.α ≠ s.β)
    (hν : s.ν ≠ 0) (hb : ∀ k, 0 < s.b k) (hγ : Function.Injective s.γ) :
    (normal s ≠ 0 ∧ (balanceHyperplane s).Nonempty ∧
      {u | smoothFast s u = 0} = balanceSet s ∧
      balanceSet s = balanceHyperplane s ∧
      tropicalVariety s = balanceHyperplane s) ∧
    (IsNormallyAttracting s → HasAttractingSliding s) ∧
    ((∀ x ∈ exampleDomain, Real.log (x 1 / 4) + Real.log 2 < 0) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) (Real.log (5 / 4)),
      ∃ t₀ τ T : ℝ, 0 < t₀ ∧ t₀ < τ ∧ τ < T ∧ T < 1 ∧
        (∀ t ∈ Set.Icc 0 T, exampleSmoothTrace t ∈ exampleDomain) ∧
        (∀ t ∈ Set.Ioo 0 T,
          HasDerivAt exampleSmoothTrace (exampleSmooth (exampleSmoothTrace t)) t) ∧
        IsSlidingSolution {u | u 0 = 0}
          (exampleBranch true) (exampleBranch false) exampleSlidingTrace T ∧
        (∀ t ∈ Set.Icc 0 T, 0 < exampleBranch true (exampleSlidingTrace t) 0 ∧
          exampleBranch false (exampleSlidingTrace t) 0 < 0) ∧
        (∀ t ∈ Set.Icc 0 t₀,
          ‖(fun i => Real.log (exampleSmoothTrace t i)) - exampleSlidingTrace t‖ ≤ δ) ∧
        δ < ‖(fun i => Real.log (exampleSmoothTrace τ i)) - exampleSlidingTrace τ‖)

end WantedExt.Biology.QuasiSteadyStateSlidingModesWanted
