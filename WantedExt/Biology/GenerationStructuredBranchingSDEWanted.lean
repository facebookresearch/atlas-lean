/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section

namespace WantedExt.Biology.GenerationStructuredBranchingSDEWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Euclidean gene-expression space. -/
abbrev State (g : ℕ) := EuclideanSpace ℝ (Fin g)

/-- A binary ancestry path, with the most recent daughter index first. -/
abbrev Cell := List Bool

/-- Driving random variables on `Ω`, with no law imposed: an initial state `initial`, and for each
cell `a` a path `brownian a` in `State g` indexed by time since birth, a clock `clock a` and a mark
`mark a`. Their joint law is specified separately, in `IsBranchingSDE`. -/
structure Drivers (g : ℕ) (Ω : Type*) where
  initial : Ω → State g
  brownian : Cell → ℝ≥0 → Ω → State g
  clock : Cell → Ω → ℝ
  mark : Cell → Ω → ℝ

/-- Embed all driving variables into one measurable space to express joint independence. -/
def driverFamily {g : ℕ} {Ω : Type*} (D : Drivers g Ω)
    (i : Unit ⊕ (Cell × (Fin g ⊕ Bool))) :
    Ω → ((ℝ≥0 → ℝ) ⊕ (ℝ ⊕ State g)) :=
  match i with
  | .inl _ => fun ω => .inr (.inr (D.initial ω))
  | .inr (a, .inl k) => fun ω => .inl (fun t => D.brownian a t ω k)
  | .inr (a, .inr false) => fun ω => .inr (.inl (D.clock a ω))
  | .inr (a, .inr true) => fun ω => .inr (.inl (D.mark a ω))

/-- Genealogy data on `Ω`, with no constraint imposed: for each cell `a`, a birth time `birth a` and
a lifetime `lifetime a` in `[0, ∞]`, a path `path a` in `State g` indexed by time elapsed since
birth, and a flag `divides a` (true for a division, false for a death). The conventions that unborn
cells have infinite birth time, that cells without an event have infinite lifetime, and that paths
continue the diffusion after the event are imposed, almost surely, by `IsBranchingSDE`. -/
structure Genealogy (g : ℕ) (Ω : Type*) where
  birth : Cell → Ω → ℝ≥0∞
  lifetime : Cell → Ω → ℝ≥0∞
  path : Cell → Ω → ℝ≥0 → State g
  divides : Cell → Ω → Bool

/-- Integrated division-and-death hazard along a cell's diffusion. -/
noncomputable def hazard {g : ℕ} {Ω : Type*} (b d : ℝ≥0 → State g → ℝ)
    (G : Genealogy g Ω) (a : Cell) (ω : Ω) (u : ℝ≥0) : ℝ :=
  ∫ r in (0 : ℝ)..(u : ℝ),
    b ((G.birth a ω).toNNReal + Real.toNNReal r) (G.path a ω (Real.toNNReal r)) +
      d ((G.birth a ω).toNNReal + Real.toNNReal r) (G.path a ω (Real.toNNReal r))

/-- A measurable, independently driven binary branching SDE realization with founder law `μ₀`,
potential `Ψ`, division rate `b`, death rate `d` and noise coefficient `sqrt τ`. Under `P`, the
initial state has law `μ₀`, each coordinate of each cell's driving path is a real Brownian motion,
the clocks are unit exponential and the marks uniform on `[0, 1]`, all jointly independent
(`driverFamily`), and the genealogy's fields are measurable. Almost surely: the root cell `[]` is
born at time 0 at the initial state; each born cell's path is continuous and solves the
additive-noise gradient SDE `X u = X 0 - ∫₀ᵘ ∇Ψ (birth + r) (X r) dr + sqrt τ • (B u - B 0)` in time
since birth; its lifetime is the time at which its integrated rate `hazard b d` reaches its clock
(infinite if it never does); at a finite event it divides if `mark * (b + d) < b` at the event time
and position, which chooses division with probability `b / (b + d)`, and otherwise dies; both
daughters of a dividing cell are born at its event time at its event position, and the daughters of
other cells are never born (infinite birth time). -/
def IsBranchingSDE {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ₀ : Measure (State g)) (Ψ b d : ℝ≥0 → State g → ℝ) (τ : ℝ)
    (D : Drivers g Ω) (G : Genealogy g Ω) : Prop :=
  HasLaw D.initial μ₀ P ∧
  (∀ a k, IsBrownianReal (fun t ω => D.brownian a t ω k) P) ∧
  (∀ a, HasLaw (D.clock a) (expMeasure 1) P) ∧
  (∀ a, HasLaw (D.mark a) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) ∧
  iIndepFun (driverFamily D) P ∧
  (∀ a, Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧
    Measurable (G.divides a) ∧
    Measurable (fun p : ℝ≥0 × Ω => G.path a p.2 p.1)) ∧
  (∀ᵐ ω ∂P,
    G.birth [] ω = 0 ∧ G.path [] ω 0 = D.initial ω ∧
    (∀ a c, G.birth (c :: a) ω =
      if G.birth a ω ≠ ⊤ ∧ G.lifetime a ω ≠ ⊤ ∧ G.divides a ω = true
      then G.birth a ω + G.lifetime a ω else ⊤) ∧
    (∀ a c, G.birth (c :: a) ω ≠ ⊤ →
      G.path (c :: a) ω 0 = G.path a ω (G.lifetime a ω).toNNReal) ∧
    (∀ a, G.birth a ω ≠ ⊤ →
      Continuous (G.path a ω) ∧
      (∀ u : ℝ≥0,
        IntervalIntegrable (fun r : ℝ =>
          gradient (Ψ ((G.birth a ω).toNNReal + Real.toNNReal r))
            (G.path a ω (Real.toNNReal r))) volume 0 u ∧
        G.path a ω u = G.path a ω 0 -
          (∫ r in (0 : ℝ)..(u : ℝ),
            gradient (Ψ ((G.birth a ω).toNNReal + Real.toNNReal r))
              (G.path a ω (Real.toNNReal r))) +
          Real.sqrt τ • (D.brownian a u ω - D.brownian a 0 ω)) ∧
      (∀ u : ℝ≥0, (u : ℝ≥0∞) < G.lifetime a ω ↔
        hazard b d G a ω u < D.clock a ω) ∧
      (G.lifetime a ω ≠ ⊤ →
        let t := (G.birth a ω + G.lifetime a ω).toNNReal
        let x := G.path a ω (G.lifetime a ω).toNNReal
        (G.divides a ω = true ↔ D.mark a ω * (b t x + d t x) < b t x))))

/-- A cell is present from its birth until, but excluding, its division or death. -/
def Alive {g : ℕ} {Ω : Type*} (G : Genealogy g Ω) (t : ℝ≥0) (ω : Ω)
    (a : Cell) : Prop :=
  G.birth a ω ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < G.birth a ω + G.lifetime a ω

/-- Current position, used only for living cells. -/
noncomputable def position {g : ℕ} {Ω : Type*} (G : Genealogy g Ω)
    (t : ℝ≥0) (ω : Ω) (a : Cell) : State g :=
  G.path a ω (Real.toNNReal ((t : ℝ) - (G.birth a ω).toReal))

/-- Empirical generation measure; distinct ancestry paths retain coincident daughters. -/
noncomputable def generationMeasure {g : ℕ} {Ω : Type*} (G : Genealogy g Ω)
    (t : ℝ≥0) (ω : Ω) (m : ℕ) : Measure (State g) := by
  classical
  exact Measure.sum (fun a : Cell =>
    if Alive G t ω a ∧ a.length = m then Measure.dirac (position G t ω a) else 0)

/-- Empirical measure of the entire population. -/
noncomputable def populationMeasure {g : ℕ} {Ω : Type*} (G : Genealogy g Ω)
    (t : ℝ≥0) (ω : Ω) : Measure (State g) := by
  classical
  exact Measure.sum (fun a : Cell =>
    if Alive G t ω a then Measure.dirac (position G t ω a) else 0)

/-- Expected empirical measure, extended by zero to negative generations. -/
noncomputable def intensity {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Genealogy g Ω) (t : ℝ≥0) (m : ℤ) : Measure (State g) :=
  if m < 0 then 0 else P.bind (fun ω => generationMeasure G t ω m.toNat)

/-- Expected empirical measure of the entire population. -/
noncomputable def totalIntensity {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Genealogy g Ω) (t : ℝ≥0) : Measure (State g) :=
  P.bind (populationMeasure G t)

/-- Backward diffusion operator at time `t` for drift `-∇Ψ t` and noise coefficient `sqrt τ`:
`θ ↦ -⟪∇Ψ t, ∇θ⟫ + (τ / 2) Δθ`, with Mathlib's `gradient` and `Laplacian.laplacian`. -/
noncomputable def diffusionOperator {g : ℕ} (Ψ : ℝ≥0 → State g → ℝ) (τ : ℝ)
    (t : ℝ≥0) (θ : State g → ℝ) (x : State g) : ℝ :=
  -inner ℝ (gradient (Ψ t) x) (gradient θ x) + τ / 2 * Laplacian.laplacian θ x

/-- Weak right-hand side of the generation-`m` equation at time `t` for a test `θ`:
`∫ (L θ - (b t + d t) θ) dρ(m) + ∫ 2 (b t) θ dρ(m - 1)`, where `ρ = intensity P G t`,
`L = diffusionOperator Ψ τ t`, and the predecessor `m - 1` is taken as an integer, so that
`ρ(-1) = 0`. -/
noncomputable def generationRHS {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Genealogy g Ω) (Ψ b d : ℝ≥0 → State g → ℝ) (τ : ℝ)
    (m : ℕ) (θ : State g → ℝ) (t : ℝ≥0) : ℝ :=
  (∫ x, diffusionOperator Ψ τ t θ x - (b t x + d t x) * θ x
    ∂intensity P G t (m : ℤ)) +
  ∫ x, 2 * b t x * θ x ∂intensity P G t ((m : ℤ) - 1)

/-- Weak right-hand side of the total-intensity equation at time `t` for a test `θ`:
`∫ (L θ + (b t - d t) θ) d(totalIntensity P G t)`, where `L = diffusionOperator Ψ τ t`. -/
noncomputable def totalRHS {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Genealogy g Ω) (Ψ b d : ℝ≥0 → State g → ℝ) (τ : ℝ)
    (θ : State g → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ x, diffusionOperator Ψ τ t θ x + (b t x - d t x) * θ x
    ∂totalIntensity P G t

/-- **Generation-structured master equation, Proposition 5.** Let `P` and the founder law `μ₀` be
probability measures, `τ ≥ 0`, each `Ψ t` differentiable with `(t, x) ↦ ∇Ψ t x` measurable and
`∇Ψ t` Lipschitz with one constant for all `t`, and the rates `b`, `d` measurable and nonnegative
with `b + d` bounded above. For an independently driven binary branching gradient SDE realization
(`IsBranchingSDE`), the expected counting measures of the generations are finite and satisfy the
weak generation equations, with zero negative generation and founder law in generation zero. Their
sum, the total intensity, is finite and satisfies the total-intensity equation with reaction
coefficient `b - d`. The weak equations are stated in time-integrated form for compactly supported
`C²` tests; intensity pairings hold for every bounded measurable test. Measurability and the
existence of the pathwise drift integrals are explicit in the stochastic realization, without
assuming smooth densities or normalizing the intensities.

E. Ventre, A. Forrow, N. Gadhiwala, P. Chakraborty, O. Angel and G. Schiebinger,
"Trajectory inference for a branching SDE model of cell differentiation via lineage tracing",
Journal of Mathematical Biology 92(5) (2026), 68, DOI 10.1007/s00285-026-02375-5,
Section 2 and Section 3.1, equations (9)–(12), Proposition 5. -/
public theorem_wanted generation_structured_master_equation
    (g : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ : Measure (State g)) [IsProbabilityMeasure μ₀]
    (Ψ b d : ℝ≥0 → State g → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hΨ : ∀ t, Differentiable ℝ (Ψ t))
    (hgrad : Measurable (fun p : ℝ≥0 × State g => gradient (Ψ p.1) p.2))
    (hLip : ∃ K : ℝ≥0, ∀ t, LipschitzWith K (gradient (Ψ t)))
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    (hrates : ∀ t x, 0 ≤ b t x ∧ 0 ≤ d t x)
    (hbound : ∃ C : ℝ, ∀ t x, b t x + d t x ≤ C)
    (D : Drivers g Ω) (G : Genealogy g Ω)
    (hmodel : IsBranchingSDE P μ₀ Ψ b d τ D G) :
    (∀ (t : ℝ≥0) (m : ℕ), IsFiniteMeasure (intensity P G t (m : ℤ))) ∧
    (∀ (t : ℝ≥0) (m : ℕ) (θ : State g → ℝ),
      Measurable θ → (∃ C : ℝ, ∀ x, |θ x| ≤ C) →
      Integrable (fun ω => ∫ x, θ x ∂generationMeasure G t ω m) P ∧
      (∫ x, θ x ∂intensity P G t (m : ℤ)) =
        ∫ ω, (∫ x, θ x ∂generationMeasure G t ω m) ∂P) ∧
    (∀ t, intensity P G t (-1) = 0) ∧
    (∀ m : ℕ, intensity P G 0 (m : ℤ) = if m = 0 then μ₀ else 0) ∧
    (∀ (t : ℝ≥0) (m : ℕ) (θ : State g → ℝ), ContDiff ℝ 2 θ → HasCompactSupport θ →
      IntervalIntegrable (fun s : ℝ => generationRHS P G Ψ b d τ m θ
        (Real.toNNReal s)) volume 0 t ∧
      (∫ x, θ x ∂intensity P G t (m : ℤ)) =
        (∫ x, θ x ∂intensity P G 0 (m : ℤ)) +
          ∫ s in (0 : ℝ)..(t : ℝ), generationRHS P G Ψ b d τ m θ (Real.toNNReal s)) ∧
    (∀ t, totalIntensity P G t = Measure.sum (fun m : ℕ => intensity P G t (m : ℤ))) ∧
    (∀ t, IsFiniteMeasure (totalIntensity P G t)) ∧
    (∀ t (θ : State g → ℝ), Measurable θ → (∃ C : ℝ, ∀ x, |θ x| ≤ C) →
      Integrable (fun ω => ∫ x, θ x ∂populationMeasure G t ω) P ∧
      (∫ x, θ x ∂totalIntensity P G t) =
        ∫ ω, (∫ x, θ x ∂populationMeasure G t ω) ∂P) ∧
    (totalIntensity P G 0 = μ₀) ∧
    (∀ (t : ℝ≥0) (θ : State g → ℝ), ContDiff ℝ 2 θ → HasCompactSupport θ →
      IntervalIntegrable (fun s : ℝ => totalRHS P G Ψ b d τ θ
        (Real.toNNReal s)) volume 0 t ∧
      (∫ x, θ x ∂totalIntensity P G t) = (∫ x, θ x ∂μ₀) +
        ∫ s in (0 : ℝ)..(t : ℝ), totalRHS P G Ψ b d τ θ (Real.toNNReal s))

end WantedExt.Biology.GenerationStructuredBranchingSDEWanted
