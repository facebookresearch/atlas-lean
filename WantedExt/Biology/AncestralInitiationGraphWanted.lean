/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # Ancestral initiation graph solution of the selection–recombination equation -/

@[expose] public section

namespace WantedExt.Biology.AncestralInitiationGraphWanted

open MeasureTheory ProbabilityTheory Filter Topology Convexity
open scoped BigOperators ENNReal

/-- Binary haplotypes on the ordered sites `Fin n`; `false` represents allele zero. -/
abbrev Haplotype (n : ℕ) := Fin n → Bool

/-- The tail at `i` extends away from the selected site and includes `i`. -/
def tail {n : ℕ} (selected i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => if i < selected then j ≤ i else i ≤ j

/-- The head is the complement of the tail. -/
def head {n : ℕ} (selected i : Fin n) : Finset (Fin n) := (tail selected i)ᶜ

/-- Marginal mass of the restriction of `x` to `U`, evaluated using a full haplotype. -/
noncomputable def marginal {n : ℕ} (U : Finset (Fin n)) (ν : Haplotype n → ℝ)
    (x : Haplotype n) : ℝ := by
  classical
  exact ∑ y, if ∀ j ∈ U, y j = x j then ν y else 0

/-- Product of the head marginal of `μ` and the tail marginal of `ν`. -/
noncomputable def spliceLaw {n : ℕ} (selected i : Fin n)
    (μ ν : Haplotype n → ℝ) (x : Haplotype n) : ℝ :=
  marginal (head selected i) μ x * marginal (tail selected i) ν x

/-- The unnormalised mass of fit types, namely those with selected allele zero. -/
def fitMass {n : ℕ} (selected : Fin n) (ν : Haplotype n → ℝ)
    (x : Haplotype n) : ℝ := if x selected = false then ν x else 0

/-- The proportion of fit types. -/
noncomputable def fitProportion {n : ℕ} (selected : Fin n) (ν : Haplotype n → ℝ) : ℝ :=
  ∑ x, fitMass selected ν x

/-- The selection flow at time `t`: `exp (s * t)` times the fit mass of `ν` at `x`, plus the unfit
mass `ν x - fitMass selected ν x`, divided by `exp (s * t) * f + 1 - f`, where `f` is the fit
proportion of `ν`. -/
noncomputable def selectionFlow {n : ℕ} (selected : Fin n) (s t : ℝ)
    (ν : Haplotype n → ℝ) (x : Haplotype n) : ℝ :=
  (Real.exp (s * t) * fitMass selected ν x + (ν x - fitMass selected ν x)) /
    (Real.exp (s * t) * fitProportion selected ν + 1 - fitProportion selected ν)

/-- The selection–recombination vector field:
`s * (fitMass selected ν x - fitProportion selected ν * ν x)` plus, over the sites `i` other than
the selected one, `ρ i * (spliceLaw selected i ν ν x - ν x)`. -/
noncomputable def vectorField {n : ℕ} (selected : Fin n) (s : ℝ) (ρ : Fin n → ℝ)
    (ν : Haplotype n → ℝ) (x : Haplotype n) : ℝ :=
  s * (fitMass selected ν x - fitProportion selected ν * ν x) +
    ∑ i ∈ Finset.univ.erase selected, ρ i * (spliceLaw selected i ν ν x - ν x)

/-- A continuous, probability-valued solution on nonnegative times of the equation with vector field
`vectorField selected s ρ`, starting from `ν` (`ω 0 = ν`), with a right derivative at zero. -/
def IsSolution {n : ℕ} (selected : Fin n) (s : ℝ) (ρ : Fin n → ℝ)
    (ν : StdSimplex ℝ (Haplotype n)) (ω : ℝ → Haplotype n → ℝ) : Prop :=
  ω 0 = ν.weights ∧ ContinuousOn ω (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      (∀ x, 0 ≤ ω t x) ∧ (∑ x, ω t x = 1) ∧
        ∀ x, HasDerivWithinAt (fun u => ω u x)
          (vectorField selected s ρ (ω t) x) (Set.Ici 0) t

/-- A rooted AIG with splitting sites and selective ages at its leaves.
The first child carries the head; the second carries the tail. -/
inductive InitiationGraph (n : ℕ) where
  | leaf (age : ℝ)
  | split (site : Fin n) (upper lower : InitiationGraph n)

/-- Waiting-time law: exponential at a positive rate, and infinite at rate zero. -/
noncomputable def clockLaw (r : ℝ) : Measure ℝ≥0∞ :=
  if r = 0 then Measure.dirac ⊤ else Measure.map ENNReal.ofReal (expMeasure r)

/-- A site attaining the least finite waiting time, with `selected` as fallback. -/
noncomputable def firstSite {n : ℕ} (selected : Fin n) (w : Fin n → ℝ≥0∞) : Fin n :=
  if h : ∃ i, w i < ⊤ ∧ ∀ j, w i ≤ w j then h.choose else selected

/-- Grow an AIG from a line of age `age` for remaining time `t`, stopping at depth `depth`.
Fresh clocks are indexed by binary branch addresses. Head ages continue through a split;
tail ages restart at zero. A line without a split ends at selective age `age + t`. -/
noncomputable def growGraph {n : ℕ} (selected : Fin n)
    (w : List Bool → Fin n → ℝ≥0∞) : ℕ → ℝ → ℝ → List Bool → InitiationGraph n
  | 0, t, age, _ => .leaf (age + t)
  | depth + 1, t, age, address =>
      let i := firstSite selected (w address)
      let wait := w address i
      if wait < ENNReal.ofReal t then
        .split i
          (growGraph selected w depth (t - wait.toReal) (age + wait.toReal)
            (address ++ [true]))
          (growGraph selected w depth (t - wait.toReal) 0 (address ++ [false]))
      else .leaf (age + t)

/-- Conditional delivered law for a fixed graph: leaves are sampled independently from the
pure-selection flow at their selective ages, then head and tail alleles are spliced at splits. -/
noncomputable def deliveredLaw {n : ℕ} (selected : Fin n) (s : ℝ)
    (ν : Haplotype n → ℝ) : InitiationGraph n → Haplotype n → ℝ
  | .leaf age => selectionFlow selected s age ν
  | .split i upper lower =>
      spliceLaw selected i (deliveredLaw selected s ν upper) (deliveredLaw selected s ν lower)

/-- Coordinatewise limit, as the depth grows, of the conditional delivered laws of the depth
truncations of the graph grown from the root (age `0`, remaining time `t`). -/
noncomputable def gamma {n : ℕ} (selected : Fin n) (s t : ℝ) (ν : Haplotype n → ℝ)
    (w : List Bool → Fin n → ℝ≥0∞) (x : Haplotype n) : ℝ :=
  limUnder atTop fun depth => deliveredLaw selected s ν (growGraph selected w depth t 0 []) x

/-- An enumeration beginning at the selected site and respecting the outward order on each side.
Every tail site appears no earlier than the crossover that cuts it off. -/
def OutwardOrder {n : ℕ} (selected : Fin n) (order : Fin n ≃ Fin n) : Prop :=
  order ⟨0, lt_of_le_of_lt (Nat.zero_le _) selected.isLt⟩ = selected ∧
    ∀ i j : Fin n, i ≠ selected → j ∈ tail selected i → order.symm i ≤ order.symm j

/-- Rates with only crossover sites in positions `1, …, k` of `order` active. -/
def activeRates {n : ℕ} (selected : Fin n) (order : Fin n ≃ Fin n)
    (ρ : Fin n → ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  if i ≠ selected ∧ (order.symm i).val ≤ k then ρ i else 0

/-- The selection–recombination solution equals the mean conditional law delivered by the
ancestral initiation graph. There are finitely many ordered biallelic sites and a selected
site, the fit allele is zero, `s > 0`, and all crossover rates are nonnegative. The initial
law is a standard simplex element, with no restriction on its fit proportion. Independent
exponential clocks implement independent rate-`ρᵢ` splittings on each line; zero-rate clocks
are infinite. Almost-sure finite stabilization and integrability make the graph expectation
well-defined. The equivalent outward-order recursion includes the pure-selection base case
and keeps the head at time `t` while integrating the tail at time `τ`. All identities include
`t = 0`; solutions use a right derivative there. Sites are indexed from zero in Lean.

Source: F. Alberti, C. Herrmann and E. Baake, "Selection, recombination, and the ancestral
initiation graph", Theoretical Population Biology 142 (2021), 46–56,
https://doi.org/10.1016/j.tpb.2021.08.001; arXiv:2101.10080, Sections 2–3
(Theorem 2.2, Definition 3.3, Proposition 3.5 and Definition 3.6),
https://doi.org/10.48550/arXiv.2101.10080. -/
public theorem_wanted solution_eq_mean_deliveredLaw
    (n : ℕ) (selected : Fin n) (s : ℝ) (hs : 0 < s)
    (ρ : Fin n → ℝ) (hρ : ∀ i, i ≠ selected → 0 ≤ ρ i)
    (ν : StdSimplex ℝ (Haplotype n))
    (order : Fin n ≃ Fin n) (horder : OutwardOrder selected order)
    (ω : ℕ → ℝ → Haplotype n → ℝ)
    (hω : ∀ k, k < n → IsSolution selected s (activeRates selected order ρ k) ν (ω k))
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Fin n → Ω → ℝ≥0∞)
    (hW : ∀ address i, HasLaw (W address i)
      (clockLaw (if i = selected then 0 else ρ i)) P)
    (hind : iIndepFun (fun p : List Bool × Fin n => W p.1 p.2) P) :
    (∀ t : ℝ, 0 ≤ t →
      (∀ᵐ η ∂P, ∃ depth : ℕ, ∀ d : ℕ, depth ≤ d →
        growGraph selected (fun a i => W a i η) d t 0 [] =
          growGraph selected (fun a i => W a i η) depth t 0 []) ∧
      (∀ x, Integrable (fun η => gamma selected s t ν.weights (fun a i => W a i η) x) P) ∧
      (∀ᵐ η ∂P,
        (∀ x, 0 ≤ gamma selected s t ν.weights (fun a i => W a i η) x) ∧
        (∑ x, gamma selected s t ν.weights (fun a i => W a i η) x) = 1) ∧
      (∀ x, ω (n - 1) t x =
        ∫ η, gamma selected s t ν.weights (fun a i => W a i η) x ∂P)) ∧
    (∀ t : ℝ, 0 ≤ t → ω 0 t = selectionFlow selected s t ν.weights) ∧
    (∀ k : Fin n, 0 < k.val → ∀ t : ℝ, 0 ≤ t → ∀ x : Haplotype n,
      ω k.val t x = Real.exp (-(ρ (order k) * t)) * ω (k.val - 1) t x +
        marginal (head selected (order k)) (ω (k.val - 1) t) x *
          ∫ τ in (0 : ℝ)..t, ρ (order k) * Real.exp (-(ρ (order k) * τ)) *
            marginal (tail selected (order k)) (ω (k.val - 1) τ) x)

end WantedExt.Biology.AncestralInitiationGraphWanted
