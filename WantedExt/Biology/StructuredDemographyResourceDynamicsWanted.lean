/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.DelayedLogistic
public import Domains.Biology.Epidemiology.McKendrickVonFoerster
public import MathlibExt.Analysis.PDE.SemilinearFlow.Interface
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Structured demography and resource dynamics

Formal target statements for six theorems on structured populations, delayed density
dependence, renewable resources and critical branching:

1. **Gurtin–MacCamy (1974):** the nonlinear McKendrick–von Foerster equation
   `∂ₜρ + ∂ₐρ + μ(a, P(t)) ρ = 0`, `ρ(0, t) = ∫ β(a, P(t)) ρ(a, t) da`, `P(t) = ∫ ρ(a, t) da`,
   has a unique global nonnegative solution, and its nontrivial steady states are exactly the
   profiles `(P* / ∫ Π(·, P*)) Π(a, P*)` with net reproductive number `R(P*) = 1`. The
   statements cover global well-posedness and this equilibrium characterization; the linearized
   stability principle of the same paper is not stated here.
2. **Webb (1987):** a strongly continuous semigroup has asynchronous exponential growth with a
   rank-one limit iff its essential growth bound lies below an algebraically simple, strictly
   dominant real eigenvalue of its generator.
3. **Michel–Mischler–Perthame (2005):** the general relative entropy identity, with nonnegative
   dissipation, for every convex `C¹` function `H`, illustrated on the age-structured renewal
   equation.
4. **Wright's conjecture (van den Berg–Jaquette 2018):** for `0 < α ≤ π / 2` every solution of
   `y'(t) = -α y(t - 1) (1 + y(t))` with `y(0) > -1` tends to `0`; equivalently, every positive
   solution of Hutchinson's delayed logistic equation with `r τ ≤ π / 2` tends to `K`. Wright's
   equation gets its own solution predicate `IsWrightEquationSolution` because it is the
   unit-delay form in `y = x / K - 1` with a free parameter `α`, whereas
   `MathlibExt.Biology.Dynamics.DelayedLogistic.IsWrightSolution` is the logarithmic form
   `y'(t) = -r (e^{y(t - τ)} - 1)`; the Hutchinson statement reuses
   `MathlibExt.Biology.Dynamics.DelayedLogistic.IsSolution`.
5. **Clark (1973, 1990):** an interior optimal sustained-yield stock satisfies the fundamental
   equation `F'(x*) - c'(x*) F(x*) / (p - c(x*)) = δ`; when the left side crosses `δ` from above
   at `x*`, the sustained-yield policy at `x*` has payoff at least that of every admissible
   policy; and with constant unit cost `c < p` and `δ > F'(0)` every optimal harvest drives the
   population extinct in finite time.
6. **Kolmogorov–Yaglom:** a critical Galton–Watson process with finite positive offspring
   variance `σ²` satisfies `n P(Z_n > 0) → 2 / σ²` and
   `P(2 Z_n / (n σ²) > x | Z_n > 0) → e^{-x}`.

Sources:
- M. E. Gurtin and R. C. MacCamy, *Non-linear age-dependent population dynamics*, Arch. Rational
  Mech. Anal. 54 (1974), 281–300.
- G. F. Webb, *Theory of Nonlinear Age-Dependent Population Dynamics*, Marcel Dekker, New York,
  1985.
- G. F. Webb, *An operator-theoretic formulation of asynchronous exponential growth*, Trans.
  Amer. Math. Soc. 303 (1987), 751–763.
- P. Michel, S. Mischler and B. Perthame, *General relative entropy inequality: an illustration on
  growth models*, J. Math. Pures Appl. 84 (2005), 1235–1260.
- B. Perthame, *Transport Equations in Biology*, Frontiers in Mathematics, Birkhäuser, Basel,
  2007, Chapter 3.
- E. M. Wright, *A non-linear difference-differential equation*, J. Reine Angew. Math. 194
  (1955), 66–87.
- B. Bánhelyi, T. Csendes, T. Krisztin and A. Neumaier, *Global attractivity of the zero
  solution for Wright's equation*, SIAM J. Appl. Dyn. Syst. 13 (2014), 537–563.
- J. B. van den Berg and J. Jaquette, *A proof of Wright's conjecture*, J. Differential
  Equations 264 (2018), 7412–7462.
- C. W. Clark, *Profit maximization and the extinction of animal species*, J. Political Economy
  81 (1973), 950–961.
- C. W. Clark, *Mathematical Bioeconomics: The Optimal Management of Renewable Resources*, 2nd
  ed., Wiley, New York, 1990, Chapters 2–4.
- A. N. Kolmogorov, *Zur Lösung einer biologischen Aufgabe*, Izv. NII Mat. Mekh. Tomsk. Univ. 2
  (1938), 1–6.
- A. M. Yaglom, *Certain limit theorems of the theory of branching random processes*, Doklady
  Akad. Nauk SSSR 56 (1947), 795–798.
- H. Kesten, P. Ney and F. Spitzer, *The Galton–Watson process with mean one and finite
  variance*, Theory Probab. Appl. 11 (1966), 513–540.
- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer-Verlag, Berlin, 1972, Chapter I,
  Section 9.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.StructuredDemographyResourceDynamicsWanted

/-! ## Gurtin–MacCamy nonlinear age-structured population dynamics -/

/-- The total population `P(t) = ∫_{(0,∞)} u(t, a) da` of an age density `u(t, a)`. -/
noncomputable def totalPopulation (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Set.Ioi 0, u t a

/-- `u(t, a)` solves the Gurtin–MacCamy problem with age-specific mortality `μ(a, P)`, fertility
`β(a, P)` and initial age density `φ`: `u ≥ 0` on `t, a ≥ 0`; `u(t, ·)` is integrable on
`(0, ∞)` for `t ≥ 0`; the total population `P = totalPopulation u` is continuous on `[0, ∞)`;
and for every horizon `T`, `u` solves the McKendrick–von Foerster equation
`∂ₜu + ∂ₐu = -μ(a, P(t)) u` along characteristics on `[0, T] × [0, ∞)`
(`Domains.Biology.Epidemiology.McKendrickVonFoerster.IsSolution`) with initial profile `φ` and
inflow `u(t, 0) = ∫_{(0,∞)} β(a, P(t)) u(t, a) da` for `0 < t ≤ T`. The birth law is not imposed
at `t = 0`, so the data need not satisfy the compatibility condition at the corner, and `u` may
jump across the characteristic `a = t`. -/
structure IsGurtinMacCamySolution (μ β : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    Prop where
  nonneg : ∀ t a, 0 ≤ t → 0 ≤ a → 0 ≤ u t a
  integrableOn : ∀ t, 0 ≤ t → IntegrableOn (u t) (Set.Ioi 0)
  continuousOn_totalPopulation : ContinuousOn (totalPopulation u) (Set.Ici 0)
  isSolution : ∀ T, Domains.Biology.Epidemiology.McKendrickVonFoerster.IsSolution T
    (fun t a => -(μ a (totalPopulation u t) * u t a)) φ
    (fun t => ∫ a in Set.Ioi 0, β a (totalPopulation u t) * u t a) u

/-- The survival probability `Π(a, P) = exp (-∫₀ᵃ μ(α, P) dα)` to age `a` at a frozen total
population `P`. -/
noncomputable def survivalProb (μ : ℝ → ℝ → ℝ) (P a : ℝ) : ℝ :=
  Real.exp (-∫ α in (0 : ℝ)..a, μ α P)

/-- The density-dependent net reproductive number `R(P) = ∫_{(0,∞)} β(a, P) Π(a, P) da`. -/
noncomputable def netReproductiveNumber (μ β : ℝ → ℝ → ℝ) (P : ℝ) : ℝ :=
  ∫ a in Set.Ioi 0, β a P * survivalProb μ P a

/-- **Gurtin–MacCamy global existence and uniqueness** (Gurtin–MacCamy 1974; Webb 1985,
Chapter 2). Assume that the mortality `μ(a, P)` and the fertility `β(a, P)` are continuous and
nonnegative on `a, P ≥ 0`, that `β` is bounded above there by a constant `C`, and that both are
locally Lipschitz in `P` uniformly in `a`: for every `R` there is `L` with
`|μ(a, P) - μ(a, Q)| ≤ L |P - Q|` and `|β(a, P) - β(a, Q)| ≤ L |P - Q|` for all `a ≥ 0` and
`P, Q ∈ [0, R]`. Let the initial age density `φ` be nonnegative on `[0, ∞)` and integrable on
`(0, ∞)`. Then the Gurtin–MacCamy problem has a solution (`IsGurtinMacCamySolution`), and any two
solutions agree at every `t, a ≥ 0`. -/
theorem_wanted gurtinMacCamy_existsUnique (μ β : ℝ → ℝ → ℝ) (φ : ℝ → ℝ)
    (hμc : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hβc : ContinuousOn (Function.uncurry β) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hμ0 : ∀ a P, 0 ≤ a → 0 ≤ P → 0 ≤ μ a P)
    (hβ0 : ∀ a P, 0 ≤ a → 0 ≤ P → 0 ≤ β a P)
    (hβb : ∃ C, ∀ a P, 0 ≤ a → 0 ≤ P → β a P ≤ C)
    (hlip : ∀ R, ∃ L, ∀ a P Q, 0 ≤ a → P ∈ Set.Icc 0 R → Q ∈ Set.Icc 0 R →
      |μ a P - μ a Q| ≤ L * |P - Q| ∧ |β a P - β a Q| ≤ L * |P - Q|)
    (hφ0 : ∀ a, 0 ≤ a → 0 ≤ φ a) (hφi : IntegrableOn φ (Set.Ioi 0)) :
    (∃ u, IsGurtinMacCamySolution μ β φ u) ∧
    ∀ u₁ u₂, IsGurtinMacCamySolution μ β φ u₁ → IsGurtinMacCamySolution μ β φ u₂ →
      ∀ t a, 0 ≤ t → 0 ≤ a → u₁ t a = u₂ t a

/-- **Gurtin–MacCamy steady states** (Gurtin–MacCamy 1974). Let the mortality `μ(a, P)` be
continuous on `a, P ≥ 0` and let `P* > 0`. A time-independent age density `u(t, a) = ψ(a)` is a
solution of the Gurtin–MacCamy problem with initial density `ψ` and total population `P*` iff
`R(P*) = 1` (`netReproductiveNumber`), `a ↦ Π(a, P*)` (`survivalProb`) is integrable on
`(0, ∞)`, and `ψ(a) = (P* / ∫_{(0,∞)} Π(·, P*)) Π(a, P*)` for every `a ≥ 0`. -/
theorem_wanted gurtinMacCamy_equilibrium_iff (μ β : ℝ → ℝ → ℝ)
    (hμc : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Ici 0))
    (Pstar : ℝ) (hP : 0 < Pstar) (ψ : ℝ → ℝ) :
    (IsGurtinMacCamySolution μ β ψ (fun _ a => ψ a) ∧
        totalPopulation (fun _ a => ψ a) 0 = Pstar) ↔
      netReproductiveNumber μ β Pstar = 1 ∧
        IntegrableOn (survivalProb μ Pstar) (Set.Ioi 0) ∧
        ∀ a, 0 ≤ a → ψ a =
          Pstar / (∫ α in Set.Ioi 0, survivalProb μ Pstar α) * survivalProb μ Pstar a

/-! ## Webb's asynchronous exponential growth -/

section Webb

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The spectrum of the generator `A` of a family `T` of complex operators, with `A` the
generator of the underlying real operators
(`MathlibExt.Analysis.PDE.SemilinearFlow.HasGeneratorAt`): the `z : ℂ` such that
`z - A : D(A) → X` is not bijective, i.e. some `y` is not `z x - A x` for exactly one
`x ∈ D(A)`. -/
def generatorSpectrum (T : ℝ≥0 → X →L[ℂ] X) : Set ℂ :=
  {z | ¬ ∀ y : X, ∃! x : X, ∃ w : X,
    MathlibExt.Analysis.PDE.SemilinearFlow.HasGeneratorAt (fun t => (T t).restrictScalars ℝ)
      x w ∧ z • x - w = y}

/-- The essential norm `‖S‖ₑ = inf {‖S - K‖ : K compact}`, the distance from `S` to the compact
operators. -/
noncomputable def essNorm (S : X →L[ℂ] X) : ℝ :=
  ⨅ K : {K : X →L[ℂ] X // IsCompactOperator (K : X → X)}, ‖S - K.1‖

/-- `T` has asynchronous exponential growth with intrinsic growth constant `λ₀ = lam₀` and a
rank-one limit: there is an operator `P₀` with one-dimensional range such that
`e^{-λ₀ t} T t → P₀` as `t → ∞` (`t : ℝ≥0`) in the operator norm. -/
def HasAsyncExpGrowth (T : ℝ≥0 → X →L[ℂ] X) (lam₀ : ℝ) : Prop :=
  ∃ P₀ : X →L[ℂ] X, Module.finrank ℂ (LinearMap.range P₀.toLinearMap) = 1 ∧
    Tendsto (fun t : ℝ≥0 => ((Real.exp (-(lam₀ * t)) : ℝ) : ℂ) • T t) atTop (𝓝 P₀)

/-- **Webb's asynchronous exponential growth theorem** (Webb 1987, rank-one case). Let
`T : ℝ≥0 → X →L[ℂ] X` be complex operators on a complex Banach space `X` whose underlying real
operators form a strongly continuous semigroup
(`MathlibExt.Analysis.PDE.SemilinearFlow.IsC0Semigroup`), let `A` be its generator
(`MathlibExt.Analysis.PDE.SemilinearFlow.HasGeneratorAt`, the relation `A x w` meaning
`x ∈ D(A)` and `A x = w`), and let
`λ₀ = lam₀ ∈ ℝ`. Then `e^{-λ₀ t} T t` converges in the operator norm to an operator of rank one
(`HasAsyncExpGrowth`) iff:

1. (essential growth bound below `λ₀`) there are `ω < λ₀` and `M` with
   `‖T t‖ₑ ≤ M e^{ω t}` for every `t : ℝ≥0` (`essNorm`);
2. (simple eigenvalue) the eigenspace `{x ∈ D(A) : A x = λ₀ x}` is the line spanned by some
   `v ≠ 0`;
3. (no generalized eigenvectors) if `x ∈ D(A)` and `w = λ₀ x - A x` satisfies `w ∈ D(A)` and
   `A w = λ₀ w`, then `A x = λ₀ x`; with 1, conditions 2 and 3 make `λ₀` an algebraically simple
   eigenvalue;
4. (strict dominance) every `z ≠ λ₀` in the spectrum of `A` has `re z < λ₀`.

Convergence is taken in the operator norm, as in Webb's characterization; strong convergence
alone does not force condition 1. -/
theorem_wanted webb_hasAsyncExpGrowth_iff (T : ℝ≥0 → X →L[ℂ] X)
    (hT : MathlibExt.Analysis.PDE.SemilinearFlow.IsC0Semigroup
      (fun t => (T t).restrictScalars ℝ))
    (lam₀ : ℝ) :
    let A := MathlibExt.Analysis.PDE.SemilinearFlow.HasGeneratorAt
      (fun t => (T t).restrictScalars ℝ)
    HasAsyncExpGrowth T lam₀ ↔
      (∃ ω < lam₀, ∃ M : ℝ, ∀ t : ℝ≥0, essNorm (T t) ≤ M * Real.exp (ω * t)) ∧
      (∃ v : X, v ≠ 0 ∧ ∀ x, A x ((lam₀ : ℂ) • x) ↔ ∃ a : ℂ, x = a • v) ∧
      (∀ x w, A x w → A ((lam₀ : ℂ) • x - w) ((lam₀ : ℂ) • ((lam₀ : ℂ) • x - w)) →
          w = (lam₀ : ℂ) • x) ∧
      (∀ z ∈ generatorSpectrum T, z ≠ (lam₀ : ℂ) → z.re < lam₀)

end Webb

/-! ## The general relative entropy principle -/

/-- `n(t, x)` is a classical solution of the renewal (McKendrick) equation with death rate `d`
and birth rate `B`: `(t, x) ↦ n(t, x)` is `C¹` on `ℝ²`; for `t, x > 0`,
`∂ₜn(t, x) + ∂ₓn(t, x) + d(x) n(t, x) = 0`; for `t ≥ 0`,
`n(t, 0) = ∫_{(0,∞)} B(x) n(t, x) dx`; and there is `R` with `n(t, x) = 0` for `t ≥ 0` and
`x ≥ t + R` (compact support in age, transported at unit speed). -/
structure IsClassicalRenewalSolution (d B : ℝ → ℝ) (n : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 (Function.uncurry n)
  transport : ∀ t x, 0 < t → 0 < x → ∃ nt nx : ℝ,
    HasDerivAt (fun s => n s x) nt t ∧ HasDerivAt (n t) nx x ∧ nt + nx + d x * n t x = 0
  birth : ∀ t, 0 ≤ t → n t 0 = ∫ x in Set.Ioi 0, B x * n t x
  compactSupport : ∃ R, ∀ t x, 0 ≤ t → t + R ≤ x → n t x = 0

/-- **General relative entropy for the renewal equation** (Michel–Mischler–Perthame 2005;
Perthame 2007, Chapter 3). Let `B ≥ 0` on `[0, ∞)` and let `(λ, N, φ)`, `λ = lam`, be principal
eigenelements: `N > 0` on `[0, ∞)` with `N'(x) = -(λ + d(x)) N(x)` (derivatives within
`[0, ∞)`) and `N(0) = ∫_{(0,∞)} B N`; `φ > 0` on `[0, ∞)` with the dual equation
`-φ'(x) + (λ + d(x)) φ(x) = φ(0) B(x)`; and `φ N` integrable on `(0, ∞)`. For every classical
solution `n` of the renewal equation (`IsClassicalRenewalSolution`), with
`ñ(t, x) = e^{-λ t} n(t, x)`:

1. (conservation) `∫ φ(x) ñ(t, x) dx = ∫ φ(x) n(0, x) dx` for every `t ≥ 0`;
2. (entropy identity) for every convex `C¹` function `H : ℝ → ℝ` and every `t > 0`, writing
   `u(x) = ñ(t, x) / N(x)` and
   `D_H(t) = φ(0) (∫ B N H(u) - N(0) H((∫ B N u) / N(0)))`, the map
   `s ↦ ∫ φ(x) N(x) H(ñ(s, x) / N(x)) dx` has derivative `-D_H(t)` at `t`, and
   `D_H(t) ≥ 0` (Jensen's inequality for the probability density `B N / N(0)`).

All integrals are over `(0, ∞)`. -/
theorem_wanted renewal_general_relative_entropy (d B N φ : ℝ → ℝ) (lam : ℝ)
    (hB : ∀ x, 0 ≤ x → 0 ≤ B x)
    (hNpos : ∀ x, 0 ≤ x → 0 < N x)
    (hN : ∀ x, 0 ≤ x → HasDerivWithinAt N (-(lam + d x) * N x) (Set.Ici 0) x)
    (hN0 : N 0 = ∫ x in Set.Ioi 0, B x * N x)
    (hφpos : ∀ x, 0 ≤ x → 0 < φ x)
    (hφ : ∀ x, 0 ≤ x →
      HasDerivWithinAt φ ((lam + d x) * φ x - φ 0 * B x) (Set.Ici 0) x)
    (hφN : IntegrableOn (fun x => φ x * N x) (Set.Ioi 0))
    (n : ℝ → ℝ → ℝ) (hn : IsClassicalRenewalSolution d B n) :
    (∀ t, 0 ≤ t → ∫ x in Set.Ioi 0, φ x * (Real.exp (-(lam * t)) * n t x) =
      ∫ x in Set.Ioi 0, φ x * n 0 x) ∧
    ∀ H : ℝ → ℝ, ContDiff ℝ 1 H → ConvexOn ℝ Set.univ H → ∀ t, 0 < t →
      let u : ℝ → ℝ := fun x => Real.exp (-(lam * t)) * n t x / N x
      let D : ℝ := φ 0 * ((∫ x in Set.Ioi 0, B x * N x * H (u x)) -
        N 0 * H ((∫ x in Set.Ioi 0, B x * N x * u x) / N 0))
      HasDerivAt (fun s => ∫ x in Set.Ioi 0,
          φ x * N x * H (Real.exp (-(lam * s)) * n s x / N x)) (-D) t ∧
        0 ≤ D

/-! ## Wright's conjecture -/

/-- `y` solves Wright's equation `y'(t) = -α y(t - 1) (1 + y(t))` for `t ≥ 0`: `y` is continuous
on `[-1, ∞)` and at every `t ≥ 0` its right derivative is `-α y(t - 1) (1 + y(t))`. The values on
`[-1, 0]` are the history. -/
structure IsWrightEquationSolution (α : ℝ) (y : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn y (Set.Ici (-1))
  hasDerivWithinAt : ∀ t, 0 ≤ t →
    HasDerivWithinAt y (-α * y (t - 1) * (1 + y t)) (Set.Ici t) t

/-- **Wright's conjecture** (Wright 1955; proved by van den Berg and Jaquette 2018, completing
Wright's case `α ≤ 3 / 2` and the computer-assisted proof of global attractivity on
`[3 / 2, 1.5706]` by Bánhelyi, Csendes, Krisztin and Neumaier 2014). For every `0 < α ≤ π / 2`,
every solution of Wright's equation `y'(t) = -α y(t - 1) (1 + y(t))`
(`IsWrightEquationSolution`) with `y(0) > -1` satisfies `y(t) → 0` as `t → ∞`: the zero solution
is globally attracting. -/
theorem_wanted wright_conjecture (α : ℝ) (hα : 0 < α) (hαπ : α ≤ Real.pi / 2) (y : ℝ → ℝ)
    (hy : IsWrightEquationSolution α y) (hy0 : -1 < y 0) :
    Tendsto y atTop (𝓝 0)

/-- **Global attractivity for Hutchinson's delayed logistic equation** (Wright's conjecture in
the original variables; van den Berg–Jaquette 2018). Let `r, K > 0`, `τ ≥ 0` and `r τ ≤ π / 2`.
Every solution `x` of `x'(t) = r x(t) (1 - x(t - τ) / K)` with history `φ`
(`MathlibExt.Biology.Dynamics.DelayedLogistic.IsSolution`) and `φ(0) > 0` satisfies
`x(t) → K` as `t → ∞`. For `τ > 0` the substitution `y(s) = x(τ s) / K - 1` turns it into
Wright's equation with `α = r τ`. -/
theorem_wanted hutchinson_tendsto_carryingCapacity (r K τ : ℝ) (hr : 0 < r) (hK : 0 < K)
    (hτ : 0 ≤ τ) (hrτ : r * τ ≤ Real.pi / 2) (φ x : ℝ → ℝ)
    (hx : MathlibExt.Biology.Dynamics.DelayedLogistic.IsSolution r K τ φ x) (hφ : 0 < φ 0) :
    Tendsto x atTop (𝓝 K)

/-! ## Clark's renewable-resource economics -/

/-- `(h, x)` is an admissible harvest policy and stock path for the stock dynamics
`x' = F(x) - h` from the initial stock `x₀` with harvest capacity `hmax`: `h` is measurable with
`0 ≤ h(t) ≤ hmax` for `t ≥ 0`; `x` is continuous and nonnegative on `[0, ∞)`; and
`x(t) = x₀ + ∫₀ᵗ (F(x(s)) - h(s)) ds` for `t ≥ 0`. -/
structure IsAdmissibleHarvest (F : ℝ → ℝ) (hmax x₀ : ℝ) (h x : ℝ → ℝ) : Prop where
  measurable_harvest : Measurable h
  harvest_mem : ∀ t, 0 ≤ t → h t ∈ Set.Icc 0 hmax
  continuousOn_stock : ContinuousOn x (Set.Ici 0)
  stock_nonneg : ∀ t, 0 ≤ t → 0 ≤ x t
  stock_eq : ∀ t, 0 ≤ t → x t = x₀ + ∫ s in (0 : ℝ)..t, (F (x s) - h s)

/-- The discounted net revenue `∫_{(0,∞)} e^{-δ t} (p - c(x(t))) h(t) dt` of a harvest policy
`h` along the stock path `x`, with price `p`, unit harvest cost `c(x)` and discount rate `δ`. -/
noncomputable def harvestPayoff (δ p : ℝ) (c h x : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi 0, Real.exp (-(δ * t)) * ((p - c (x t)) * h t)

/-- **Clark's fundamental equation of renewable resources: necessity** (Clark 1990, Chapter 2;
Clark 1973). Let the net growth `F` be concave on `[0, ∞)` with `F(0) = F(K) = 0`, let the unit
harvest cost `c` be continuous on `[0, K]`, and let `δ > 0`. Let `x* ∈ (0, K)` with `p > c(x*)`
and `F(x*) < hmax`, and let `F` and `c` have derivatives `F'(x*)` and `c'(x*)` at `x*`. If the
sustained-yield policy `h ≡ F(x*)`, `x ≡ x*` maximizes `harvestPayoff δ p c` among all admissible
policies from `x₀ = x*` (`IsAdmissibleHarvest`), then
`F'(x*) - c'(x*) F(x*) / (p - c(x*)) = δ`. -/
theorem_wanted clark_fundamental_equation (F c : ℝ → ℝ) (K p δ hmax xs dF dc : ℝ)
    (hFconc : ConcaveOn ℝ (Set.Ici 0) F) (hF0 : F 0 = 0) (hFK : F K = 0)
    (hc : ContinuousOn c (Set.Icc 0 K)) (hδ : 0 < δ) (hxs : xs ∈ Set.Ioo 0 K)
    (hp : c xs < p) (hhmax : F xs < hmax)
    (hdF : HasDerivAt F dF xs) (hdc : HasDerivAt c dc xs)
    (hopt : ∀ h x, IsAdmissibleHarvest F hmax xs h x →
      harvestPayoff δ p c h x ≤ harvestPayoff δ p c (fun _ => F xs) (fun _ => xs)) :
    dF - dc * F xs / (p - c xs) = δ

/-- **Clark's fundamental equation of renewable resources: sufficiency** (Clark 1990,
Chapter 2). Let `F` be concave on `[0, ∞)` with `F(0) = F(K) = 0`, let `c` be continuous on
`[0, K]` with `c(x) < p` there, let `δ > 0`, and let `F` and `c` have derivatives `F'(x)` and
`c'(x)` at every `x ∈ (0, K)`. Let `x* ∈ (0, K)` be such that
`F'(x) - c'(x) F(x) / (p - c(x))` exceeds `δ` for `x ∈ (0, x*)` and is below `δ` for
`x ∈ (x*, K)`. Then for every harvest capacity `hmax`, the sustained-yield policy `h ≡ F(x*)`,
`x ≡ x*` has payoff at least that of every admissible policy from `x₀ = x*`. -/
theorem_wanted clark_stationary_optimal_of_fundamental_equation (F c dF dc : ℝ → ℝ)
    (K p δ hmax xs : ℝ)
    (hFconc : ConcaveOn ℝ (Set.Ici 0) F) (hF0 : F 0 = 0) (hFK : F K = 0)
    (hc : ContinuousOn c (Set.Icc 0 K)) (hp : ∀ x ∈ Set.Icc 0 K, c x < p) (hδ : 0 < δ)
    (hxs : xs ∈ Set.Ioo 0 K)
    (hdF : ∀ x ∈ Set.Ioo 0 K, HasDerivAt F (dF x) x)
    (hdc : ∀ x ∈ Set.Ioo 0 K, HasDerivAt c (dc x) x)
    (hbelow : ∀ x ∈ Set.Ioo 0 xs, δ < dF x - dc x * F x / (p - c x))
    (habove : ∀ x ∈ Set.Ioo xs K, dF x - dc x * F x / (p - c x) < δ) :
    ∀ h x, IsAdmissibleHarvest F hmax xs h x →
      harvestPayoff δ p c h x ≤ harvestPayoff δ p c (fun _ => F xs) (fun _ => xs)

/-- **Clark's bioeconomic extinction theorem** (Clark 1973; Clark 1990, Chapter 2). Let `F` be
concave on `[0, ∞)` with `F(0) = F(K) = 0` and right derivative `F'(0) = r` at `0`, let the unit
harvest cost be a constant `c₀ < p`, let the discount rate satisfy `δ > r`, let the harvest
capacity exceed `F` on `[0, K]`, and let `x₀ ∈ [0, K]`. Then:

1. some admissible policy from `x₀` (`IsAdmissibleHarvest`) maximizes `harvestPayoff δ p c₀`;
2. every such optimal policy drives the stock extinct in finite time: there is `T ≥ 0` with
   `x(t) = 0` for every `t ≥ T`. -/
theorem_wanted clark_bioeconomic_extinction (F : ℝ → ℝ) (K r p c₀ δ hmax x₀ : ℝ)
    (hFconc : ConcaveOn ℝ (Set.Ici 0) F) (hF0 : F 0 = 0) (hFK : F K = 0)
    (hr : HasDerivWithinAt F r (Set.Ici 0) 0) (hc : c₀ < p) (hδ : r < δ)
    (hhmax : ∀ x ∈ Set.Icc 0 K, F x < hmax) (hx₀ : x₀ ∈ Set.Icc 0 K) :
    (∃ h x, IsAdmissibleHarvest F hmax x₀ h x ∧ ∀ h' x', IsAdmissibleHarvest F hmax x₀ h' x' →
        harvestPayoff δ p (fun _ => c₀) h' x' ≤ harvestPayoff δ p (fun _ => c₀) h x) ∧
    ∀ h x, IsAdmissibleHarvest F hmax x₀ h x →
      (∀ h' x', IsAdmissibleHarvest F hmax x₀ h' x' →
        harvestPayoff δ p (fun _ => c₀) h' x' ≤ harvestPayoff δ p (fun _ => c₀) h x) →
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → x t = 0

/-! ## Kolmogorov's survival asymptotic and Yaglom's exponential limit law -/

/-- **Kolmogorov–Yaglom theorem for critical Galton–Watson processes** (Kolmogorov 1938;
Yaglom 1947; under finite variance, Kesten–Ney–Spitzer 1966; Athreya–Ney 1972, Chapter I,
Section 9). Let `ν` be a probability offspring law on `ℕ` with mean
`MathlibExt.Probability.GaltonWatson.mean ν = 1` and finite positive variance `σ² = Var ξ`
(`0 < variance`; an infinite variance is `0` as a real number), and let `Z_n` have law
`MathlibExt.Probability.GaltonWatson.law ν n` (`Z_0 = 1`). Then:

1. (Kolmogorov) `n P(Z_n > 0) → 2 / σ²` as `n → ∞`;
2. (Yaglom) for every `x ≥ 0`,
   `P(Z_n > 0 ∧ 2 Z_n / (n σ²) > x) / P(Z_n > 0) → e^{-x}` as `n → ∞`. -/
theorem_wanted kolmogorov_yaglom_critical_galtonWatson (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : MathlibExt.Probability.GaltonWatson.mean ν = 1)
    (hvar : 0 < variance (fun k : ℕ => (k : ℝ)) ν) :
    let σ2 := variance (fun k : ℕ => (k : ℝ)) ν
    Tendsto (fun n : ℕ => (n : ℝ) * (MathlibExt.Probability.GaltonWatson.law ν n).real
      {k | 0 < k}) atTop (𝓝 (2 / σ2)) ∧
    ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n : ℕ => (MathlibExt.Probability.GaltonWatson.law ν n).real
          {k | 0 < k ∧ x < 2 * (k : ℝ) / ((n : ℝ) * σ2)} /
        (MathlibExt.Probability.GaltonWatson.law ν n).real {k | 0 < k})
        atTop (𝓝 (Real.exp (-x)))

end WantedExt.Biology.StructuredDemographyResourceDynamicsWanted
