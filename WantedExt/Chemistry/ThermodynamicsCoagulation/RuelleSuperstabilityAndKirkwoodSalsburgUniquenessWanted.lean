/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Order.Real

/-! # Ruelle's superstability and Kirkwood–Salsburg uniqueness theorem for continuum fluids -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set Filter Topology

/-- The pair energy `U(X) = ∑_{i<j} Φ(xᵢ - xⱼ)` of the finite configuration `X = (x₁, …, x_n)`
in `ℝ^d` for a pair potential `Φ` with values in `ℝ ∪ {+∞}` (encoded in `EReal`, never `⊥`). -/
noncomputable def pairEnergy {d n : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → EReal)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : EReal :=
  ∑ i, ∑ j, if i < j then Φ (x i - x j) else 0

/-- The interaction energy `W(X; Y) = ∑_{x ∈ X, y ∈ Y} Φ(x - y)` between two finite
configurations. -/
noncomputable def crossEnergy {d n m : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → EReal)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)) : EReal :=
  ∑ i, ∑ j, Φ (x i - y j)

/-- The unit cube `Δ_r = r + [0, 1)^d` of the partition of `ℝ^d` indexed by `r ∈ ℤ^d`. -/
def unitCell {d : ℕ} (r : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, (r k : ℝ) ≤ x k ∧ x k < r k + 1}

/-- The number `n_r(X)` of points of the finite configuration `X` in the unit cube `Δ_r`. -/
noncomputable def cellOccupation {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin d → ℤ) : ℕ :=
  Nat.card {i : Fin n // x i ∈ unitCell r}

/-- The Euclidean norm `|r|` of a lattice vector `r ∈ ℤ^d`. -/
noncomputable def latticeNorm {d : ℕ} (r : Fin d → ℤ) : ℝ :=
  Real.sqrt (∑ k, ((r k : ℝ)) ^ 2)

/-- *Stability*: `U(X) ≥ -B n` for every configuration `X` of `n` points. -/
def IsStablePotential {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → EReal) (B : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)), (((-(B * n)) : ℝ) : EReal) ≤ pairEnergy Φ x

/-- *Superstability* with constants `A > 0`, `B ≥ 0`:
`U(X) ≥ ∑_r (A n_r(X)² - B n_r(X))` for every finite configuration `X`. -/
def IsSuperstablePotential {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → EReal) (A B : ℝ) : Prop :=
  0 < A ∧ 0 ≤ B ∧ ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
    ((∑ᶠ r : Fin d → ℤ, (A * (cellOccupation x r : ℝ) ^ 2 - B * cellOccupation x r) : ℝ) :
      EReal) ≤ pairEnergy Φ x

/-- *Lower regularity*: there is a decreasing `Ψ : [0, ∞) → [0, ∞)` with
`∑_{r ∈ ℤ^d} Ψ(|r|) < ∞` and `W(X; Y) ≥ -∑_{r, s} Ψ(|r - s|) n_r(X) n_s(Y)` for all finite
disjoint configurations `X, Y`. -/
def IsLowerRegularPotential {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  ∃ Ψ : ℝ → ℝ, AntitoneOn Ψ (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ Ψ t) ∧
    Summable (fun r : Fin d → ℤ => Ψ (latticeNorm r)) ∧
    ∀ (n m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d)),
      (∀ i j, x i ≠ y j) →
        ((-(∑ᶠ (r : Fin d → ℤ) (s : Fin d → ℤ),
            Ψ (latticeNorm (r - s)) * cellOccupation x r * cellOccupation y s) : ℝ) : EReal) ≤
          crossEnergy Φ x y

/-- The Boltzmann factor `e^{-β w} ∈ [0, ∞)` of an energy `w ∈ ℝ ∪ {+∞}` (it is `0` for
`w = +∞`). -/
noncomputable def boltzmannFactor (β : ℝ) (w : EReal) : ℝ :=
  (EReal.exp (-((β : EReal) * w))).toReal

/-- The Mayer function `e^{-βΦ(x)} - 1`. -/
noncomputable def mayerFunction {d : ℕ} (β : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  boltzmannFactor β (Φ x) - 1

/-- *Regularity*: `C(β) = ∫ |e^{-βΦ(x)} - 1| dx < ∞`. -/
def IsRegularPotential {d : ℕ} (β : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  Integrable (mayerFunction β Φ)

/-- `ρ = (ρ_n)_{n ≥ 0}` (with `ρ₀ = 1`) is a family of symmetric functions solving the
Kirkwood–Salsburg equations at activity `z`: for almost every `(x₁, …, x_n)`, `n ≥ 1`,
`ρ_n(x₁, …, x_n) = z e^{-β W(x₁; x₂, …, x_n)}
  ∑_{m ≥ 0} (1/m!) ∫ ∏_{j=1}^m (e^{-βΦ(x₁ - y_j)} - 1) ρ_{n-1+m}(x₂, …, x_n, y₁, …, y_m) dy`.
For symmetric `ρ` this equation with the first point `x₁` is equivalent to the same equation at
any chosen point (measurably chosen, e.g. one with `W(xᵢ; X \ xᵢ) ≥ -2B`). -/
def SolvesKirkwoodSalsburg {d : ℕ} (β : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → EReal) (z : ℂ)
    (ρ : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) : Prop :=
  ρ 0 = (fun _ => 1) ∧
  (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin d)),
    ρ n (x ∘ σ) = ρ n x) ∧
  ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure (Fin (k + 1) → EuclideanSpace ℝ (Fin d))),
    ρ (k + 1) x = z * (boltzmannFactor β (crossEnergy Φ (fun _ : Fin 1 => x 0) (Fin.tail x)) : ℂ) *
      ∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * ∫ y : Fin m → EuclideanSpace ℝ (Fin d),
        (∏ j, (mayerFunction β Φ (x 0 - y j) : ℂ)) * ρ (k + m) (Fin.append (Fin.tail x) y))

/-- `ρ` lies in the Banach space `E_ξ`: its norm `sup_n ξ^{-n} ess sup |ρ_n|` is finite. -/
def InCorrelationSpace {d : ℕ} (ξ : ℝ)
    (ρ : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ) : Prop :=
  ∃ M : ℝ, ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Fin n → EuclideanSpace ℝ (Fin d))),
    ‖ρ n x‖ ≤ M * ξ ^ n

/-- The centred cube `Λ_L = [-L, L]^d`. -/
def centeredBox (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, -L ≤ x k ∧ x k ≤ L}

/-- The grand-canonical `n`-point correlation function of the cube `Λ_L` at activity `z > 0`:
for `x ∈ Λ^n`,
`ρ_{Λ,n}(x) = Ξ_Λ⁻¹ ∑_{m ≥ 0} (z^{n+m}/m!) ∫_{Λ^m} e^{-β U(x, y)} dy` with
`Ξ_Λ = ∑_{m ≥ 0} (z^m/m!) ∫_{Λ^m} e^{-β U(y)} dy`, and `0` outside `Λ^n`. -/
noncomputable def finiteVolumeCorrelation {d : ℕ} (β : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → EReal)
    (z L : ℝ) (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Set.pi Set.univ fun _ : Fin n => centeredBox d L).indicator
    (fun x => (∑' m : ℕ, z ^ (n + m) / m.factorial *
        ∫ y in Set.pi Set.univ (fun _ : Fin m => centeredBox d L),
          boltzmannFactor β (pairEnergy Φ (Fin.append x y))) /
      ∑' m : ℕ, z ^ m / m.factorial *
        ∫ y in Set.pi Set.univ (fun _ : Fin m => centeredBox d L),
          boltzmannFactor β (pairEnergy Φ y)) x

/-- A (possibly infinite) configuration of points in `ℝ^d`. Counts of points in bounded sets use
`Set.ncard`, which is the number of points for the finite intersections of a locally finite
configuration (it is `0` for an infinite set, a case excluded by local finiteness). -/
structure Configuration (d : ℕ) where
  /-- The set of occupied positions. -/
  points : Set (EuclideanSpace ℝ (Fin d))

/-- The standard σ-algebra on configurations, generated by the counting maps
`X ↦ #(X ∩ B)` for bounded Borel sets `B`. -/
noncomputable instance (d : ℕ) : MeasurableSpace (Configuration d) :=
  MeasurableSpace.generateFrom {S | ∃ (B : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ),
    MeasurableSet B ∧ Bornology.IsBounded B ∧ S = {X : Configuration d | (X.points ∩ B).ncard = k}}

/-- A configuration is locally finite if it has finitely many points in every compact set. -/
def IsLocallyFiniteConfiguration {d : ℕ} (X : Configuration d) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → (X.points ∩ K).Finite

/-- The number `n_r(X)` of points of a locally finite configuration in the unit cube `Δ_r`. -/
noncomputable def configurationCellOccupation {d : ℕ} (X : Configuration d) (r : Fin d → ℤ) : ℕ :=
  (X.points ∩ unitCell r).ncard

/-- The interaction `W(x; Y) = ∑_{i, y ∈ Y} Φ(xᵢ - y)` of finitely many points `x` with a
locally finite configuration `Y`, defined as the limit (in `[-∞, +∞]`) of the sums over the points
of `Y` in the cubes `Λ_L`, `L → ∞`. -/
noncomputable def interactionWithConfiguration {d n : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → EReal)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Configuration d) : EReal :=
  limUnder atTop fun L : ℕ =>
    ∑ᶠ (y : EuclideanSpace ℝ (Fin d)) (_ : y ∈ Y.points ∩ centeredBox d L), ∑ i, Φ (x i - y)

/-- The unnormalized Gibbs specification of the bounded region `Λ` with boundary condition `Y`,
applied to an observable `F`:
`∑_{m ≥ 0} (z^m/m!) ∫_{Λ^m} F(x ∪ (Y \ Λ)) e^{-β U(x) - β W(x; Y \ Λ)} dx`.
Applied to the constant `1` it is the grand partition function `Ξ_Λ(Y)`. -/
noncomputable def gibbsSpecification {d : ℕ} (β z : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → EReal)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (Y : Configuration d) (F : Configuration d → ℝ) : ℝ :=
  ∑' m : ℕ, z ^ m / m.factorial * ∫ x in Set.pi Set.univ (fun _ : Fin m => Λ),
    F ⟨Set.range x ∪ (Y.points \ Λ)⟩ *
      boltzmannFactor β (pairEnergy Φ x + interactionWithConfiguration Φ x ⟨Y.points \ Λ⟩)

/-- `μ` is a *tempered Gibbs measure* (infinite-volume DLR state) for `Φ` at inverse temperature
`β` and activity `z`: a probability measure on locally finite configurations satisfying the DLR
equations `∫ F dμ = ∫ Ξ_Λ(Y)⁻¹ (Gibbs specification of Λ, Y applied to F) dμ(Y)` for every bounded
Borel region `Λ` and bounded measurable observable `F`, and supported on tempered configurations,
those with `∑_{|r| ≤ L} n_r² = O(L^d)` (the sum is over the lattice box `{-L, …, L}^d`, which
changes only the constant). -/
def IsTemperedGibbsMeasure {d : ℕ} (β z : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → EReal)
    (μ : Measure (Configuration d)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ X ∂μ, IsLocallyFiniteConfiguration X) ∧
  (∀ Λ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Λ → Bornology.IsBounded Λ →
    ∀ F : Configuration d → ℝ, Measurable F → (∃ M : ℝ, ∀ X, |F X| ≤ M) →
      ∫ X, F X ∂μ = ∫ Y, gibbsSpecification β z Φ Λ Y F / gibbsSpecification β z Φ Λ Y 1 ∂μ) ∧
  ∀ᵐ X ∂μ, ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L →
    ∑ r ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(L : ℤ)) L),
      ((configurationCellOccupation X r : ℝ)) ^ 2 ≤ C * (L : ℝ) ^ d

/-- `ρn` is the `n`-point correlation function of the point process `μ`: for every measurable
`f ≥ 0`, `∫ ∑_{(x₁, …, x_n) distinct points of X} f(x₁, …, x_n) dμ(X) = ∫ f ρn dx`. -/
def IsCorrelationFunctionOf {d : ℕ} (μ : Measure (Configuration d)) (n : ℕ)
    (ρn : (Fin n → EuclideanSpace ℝ (Fin d)) → ENNReal) : Prop :=
  Measurable ρn ∧ ∀ f : (Fin n → EuclideanSpace ℝ (Fin d)) → ENNReal, Measurable f →
    ∫⁻ X, ∑' e : Fin n ↪ X.points, f (fun i => (e i : EuclideanSpace ℝ (Fin d))) ∂μ =
      ∫⁻ x, f x * ρn x

/-- **Ruelle's theorem (a): the Kirkwood–Salsburg equations at small activity.** Let `Φ` be an
even measurable pair potential on `ℝ^d` with values in `ℝ ∪ {+∞}`, stable with constant `B ≥ 0`
and regular, with `C(β) = ∫ |e^{-βΦ} - 1| dx`, `ξ = C(β)⁻¹` and
`z₀ = (e^{2βB + 1} C(β))⁻¹`, where `C(β) > 0` (that is, `Φ` is not almost everywhere `0`).
Then there is a family `ρ^{(z)}` of solutions such that, for complex `|z| < z₀`:

1. `ρ^{(z)}` solves the Kirkwood–Salsburg equations at activity `z` and lies in `E_ξ`;
2. it is the unique solution in `E_ξ` (up to almost-everywhere equality of each `ρ_n`);
3. each `ρ_n^{(z)}(x)` is analytic in `z` on the disc `|z| < z₀`;
4. for real `0 < z < z₀`, the grand-canonical correlation functions of the cubes `Λ_L`, `L → ∞`,
   converge pointwise to `ρ^{(z)}`.

The proof shows the linear part of the Kirkwood–Salsburg map (at a chosen point) has norm
`≤ ξ⁻¹ e^{2βB} e^{ξ C(β)} < 1` on `E_ξ`, which gives existence, uniqueness and analyticity.

Sources: D. Ruelle, *Superstable interactions in classical statistical mechanics*,
Communications in Mathematical Physics 18 (1970), no. 2, 127–159,
https://doi.org/10.1007/bf01646091; D. Ruelle, *Statistical Mechanics*, World Scientific, 1999,
https://doi.org/10.1142/4090 (Kirkwood–Salsburg equations and the activity expansion). -/
public theorem_wanted ruelle_kirkwoodSalsburg_small_activity {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (Φ : EuclideanSpace ℝ (Fin d) → EReal) (hΦm : Measurable Φ) (hΦe : ∀ x, Φ (-x) = Φ x)
    (hΦb : ∀ x, Φ x ≠ ⊥) (B : ℝ) (hB : 0 ≤ B) (hstab : IsStablePotential Φ B)
    (hreg : IsRegularPotential β Φ) (hCβ : 0 < ∫ x, |mayerFunction β Φ x|) :
    let Cβ := ∫ x, |mayerFunction β Φ x|
    let ξ := Cβ⁻¹
    let z₀ := (Real.exp (2 * β * B + 1) * Cβ)⁻¹
    ∃ ρ : ℂ → (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ,
      (∀ z : ℂ, ‖z‖ < z₀ → SolvesKirkwoodSalsburg β Φ z (ρ z) ∧ InCorrelationSpace ξ (ρ z)) ∧
      (∀ z : ℂ, ‖z‖ < z₀ → ∀ ρ' : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ,
        SolvesKirkwoodSalsburg β Φ z ρ' → InCorrelationSpace ξ ρ' →
          ∀ n : ℕ, ρ' n =ᵐ[volume] ρ z n) ∧
      (∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
        AnalyticOnNhd ℂ (fun z => ρ z n x) (Metric.ball 0 z₀)) ∧
      ∀ z : ℝ, 0 < z → z < z₀ → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
        Tendsto (fun L : ℝ => (finiteVolumeCorrelation β Φ z L n x : ℂ)) atTop
          (𝓝 (ρ (z : ℂ) n x))

/-- **Ruelle's theorem (b): superstability estimates.** Let `Φ` be an even measurable pair
potential on `ℝ^d` with values in `ℝ ∪ {+∞}` that is superstable (constants `A > 0`, `B ≥ 0`),
lower regular and regular, and let `z > 0`. Then there are `ξ₁ > 0`, `γ > 0` and `δ ∈ ℝ` such
that every tempered Gibbs measure `μ` at activity `z` has correlation functions with
`ρ_n ≤ ξ₁^n` for every `n`, and Gaussian occupation tails
`μ {n_r ≥ k} ≤ e^{-γ k² + δ k}` for all `r ∈ ℤ^d` and `k ≥ 0`.

Sources: D. Ruelle, *Superstable interactions in classical statistical mechanics*,
Communications in Mathematical Physics 18 (1970), no. 2, 127–159,
https://doi.org/10.1007/bf01646091; D. Ruelle, *Statistical Mechanics*, World Scientific, 1999,
https://doi.org/10.1142/4090. -/
public theorem_wanted ruelle_superstability_estimates {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (Φ : EuclideanSpace ℝ (Fin d) → EReal) (hΦm : Measurable Φ) (hΦe : ∀ x, Φ (-x) = Φ x)
    (hΦb : ∀ x, Φ x ≠ ⊥) (A B : ℝ) (hsup : IsSuperstablePotential Φ A B)
    (hlr : IsLowerRegularPotential Φ) (hreg : IsRegularPotential β Φ) (z : ℝ) (hz : 0 < z) :
    ∃ ξ₁ γ δ : ℝ, 0 < ξ₁ ∧ 0 < γ ∧
      ∀ μ : Measure (Configuration d), IsTemperedGibbsMeasure β z Φ μ →
        (∀ n : ℕ, ∃ ρn : (Fin n → EuclideanSpace ℝ (Fin d)) → ENNReal,
          IsCorrelationFunctionOf μ n ρn ∧ ∀ x, ρn x ≤ ENNReal.ofReal (ξ₁ ^ n)) ∧
        ∀ (r : Fin d → ℤ) (k : ℕ), μ {X | k ≤ configurationCellOccupation X r} ≤
          ENNReal.ofReal (Real.exp (-γ * (k : ℝ) ^ 2 + δ * k))

/-- **Ruelle's theorem (c): uniqueness of the tempered Gibbs state at small activity.** Under the
hypotheses of `ruelle_superstability_estimates` (superstable with constants `A, B`, lower regular,
regular), with `C(β) > 0`, `ξ = C(β)⁻¹` and `z₀ = (e^{2βB + 1} C(β))⁻¹` as in
`ruelle_kirkwoodSalsburg_small_activity`, there is `z₁ ∈ (0, z₀]` such that for every
`0 < z < z₁` there is exactly one tempered Gibbs measure at activity `z`, and its correlation
functions are the solution `ρ^{(z)}` of the Kirkwood–Salsburg equations in `E_ξ`: each of its
`n`-point correlation functions agrees almost everywhere with `ρ_n` for every solution `ρ` of the
Kirkwood–Salsburg equations at activity `z` lying in `E_ξ`.

Sources: D. Ruelle, *Superstable interactions in classical statistical mechanics*,
Communications in Mathematical Physics 18 (1970), no. 2, 127–159,
https://doi.org/10.1007/bf01646091; D. Ruelle, *Statistical Mechanics*, World Scientific, 1999,
https://doi.org/10.1142/4090. -/
public theorem_wanted ruelle_unique_tempered_gibbs_small_activity {d : ℕ} (β : ℝ) (hβ : 0 < β)
    (Φ : EuclideanSpace ℝ (Fin d) → EReal) (hΦm : Measurable Φ) (hΦe : ∀ x, Φ (-x) = Φ x)
    (hΦb : ∀ x, Φ x ≠ ⊥) (A B : ℝ) (hsup : IsSuperstablePotential Φ A B)
    (hlr : IsLowerRegularPotential Φ) (hreg : IsRegularPotential β Φ)
    (hCβ : 0 < ∫ x, |mayerFunction β Φ x|) :
    let Cβ := ∫ x, |mayerFunction β Φ x|
    let ξ := Cβ⁻¹
    let z₀ := (Real.exp (2 * β * B + 1) * Cβ)⁻¹
    ∃ z₁ : ℝ, 0 < z₁ ∧ z₁ ≤ z₀ ∧ ∀ z : ℝ, 0 < z → z < z₁ →
      (∃! μ : Measure (Configuration d), IsTemperedGibbsMeasure β z Φ μ) ∧
      ∀ μ : Measure (Configuration d), IsTemperedGibbsMeasure β z Φ μ → ∀ n : ℕ,
        ∃ ρn : (Fin n → EuclideanSpace ℝ (Fin d)) → ENNReal, IsCorrelationFunctionOf μ n ρn ∧
          ∀ ρ : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℂ,
            SolvesKirkwoodSalsburg β Φ (z : ℂ) ρ → InCorrelationSpace ξ ρ →
              (fun x => ENNReal.ofReal (ρ n x).re) =ᵐ[volume] ρn

end WantedExt.Chemistry.ThermodynamicsCoagulation
