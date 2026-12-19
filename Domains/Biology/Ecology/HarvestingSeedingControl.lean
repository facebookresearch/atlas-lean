/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HarvestingSeedingCalculus
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Data.EReal.Operations

/-! # The controlled stock, Stieltjes rewards, and verification conditions

`X(0−)` is the initial stock, not `X(0)`. Controls are real-line Stieltjes paths
zero before time zero, so an initial lump belongs to their reward measures.
The stochastic part uses a limit in probability of actual Itô integrals of
bounded truncations; no global square-integrability of the stock is assumed.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (2.2)–(2.5) and
Theorem 2.10.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Domains.Biology.Ecology.SingularHarvesting

/-- A stock-valued process on the time index of the Itô library.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (2.1)–(2.3). -/
abbrev Process (d : ℕ) (Ω : Type*) := ℝ≥0 → Ω → Stock d

/-- The cumulative harvest or seeding paths, one Stieltjes function per species.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, admissibility before Eq. (2.5). -/
abbrev Cumulative (d : ℕ) (Ω : Type*) := Ω → Species d → StieltjesFunction ℝ

/-- The augmented natural filtration of a vector of independent Brownian motions.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.1) and admissibility (b).
-/
def BrownianInformation {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (W : Process d Ω) : Prop :=
  (∀ i, IsBrownianReal (fun t ω => W t ω i) P) ∧
    iIndepFun (fun i : Species d => fun ω t => W t ω i) P ∧
    ∀ t, F t = (⨆ s : Iic t, MeasurableSpace.comap (W s.val) inferInstance) ⊔
      MeasurableSpace.generateFrom {A : Set Ω | P A = 0}

/-- The source's adapted cumulative controls are zero before time zero.
Monotonicity and right-continuity are supplied by their Stieltjes path type.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.3) and admissibility (a)–(b).
-/
def IsControl {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m)
    (Y : Cumulative d Ω) : Prop :=
  (∀ ω i, ∀ s < 0, Y ω i s = 0) ∧ Adapted F (fun (t : ℝ≥0) ω i => Y ω i t)

/-- Bounded truncation of one scalar stochastic integrand in the state equation.

Derived here to reuse `ProbabilityTheory.itoIntegral` without introducing a
square-integrability hypothesis on the original unbounded process.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.2) and proof of A.2.
-/
noncomputable def truncatedNoise {d : ℕ} {Ω : Type*} (m : Model d) (X : Process d Ω)
    (i j : Species d) (N : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (N : ℝ) (max (-(N : ℝ)) (m.noise (X t ω) i j))

/-- The strong solution on the supplied Brownian space, with positive-time left
limits, right-continuity, and the integral equation holding on a common full
measure set. Time zero in the right side includes both initial controls.

Derived here using scalar signed Itô truncations converging in probability to
continuous versions of the local integrals for each noise coordinate.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (2.2)–(2.3).
-/
def IsStockSolution {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω} (m : Model d) (P : Measure Ω)
    (F : Filtration ℝ≥0 ms) (W : Process d Ω) (x : Stock d) (Y Z : Cumulative d Ω)
    (X : Process d Ω) : Prop :=
  IsProgressive F X ∧
    (∀ᵐ ω ∂P, (∀ t, X t ω ∈ orthant d ∧ ContinuousWithinAt (fun s => X s ω) (Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ y, Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 y)) ∧
    ∃ I : Species d → Species d → ℝ≥0 → Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ i j, Continuous fun t => I i j t ω) ∧
      (∀ i j (t : ℝ≥0),
        (∀ N, IsItoApproximable P F (truncatedNoise m X i j N) t) ∧
        TendstoInMeasure P (fun N => itoIntegral P F (fun s ω => W s ω j)
          (truncatedNoise m X i j N) t) atTop (I i j t)) ∧
      ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Species d),
        IntervalIntegrable (fun s : ℝ => m.drift (X s.toNNReal ω) i) volume 0 (t : ℝ) ∧
        X t ω i = x i + (∫ s in (0 : ℝ)..(t : ℝ), m.drift (X s.toNNReal ω) i) +
          (∑ j, I i j t ω) - Y ω i t + Z ω i t

/-- Admissible controls and their state: the equation is pathwise unique on the
fixed Brownian space, with no regular-rate bound on the controls.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, admissibility (a)–(c).
-/
def IsAdmissible {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω} (m : Model d) (P : Measure Ω)
    (F : Filtration ℝ≥0 ms) (W : Process d Ω) (x : Stock d) (Y Z : Cumulative d Ω)
    (X : Process d Ω) : Prop :=
  IsControl F Y ∧ IsControl F Z ∧ IsStockSolution m P F W x Y Z X ∧
    ∀ X', IsStockSolution m P F W x Y Z X' → (∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω)

/-- The state immediately before an intervention; the state before time zero is `x`.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, notation after Eq. (2.3). -/
noncomputable def preStock {d : ℕ} {Ω : Type*} (x : Stock d) (X : Process d Ω)
    (s : ℝ) (ω : Ω) : Stock d :=
  if s ≤ 0 then x else Function.leftLim (fun r : ℝ => X r.toNNReal ω) s

/-- The size of the Stieltjes atom at the time of an intervention.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, notation after Eq. (2.3). -/
noncomputable def controlJump {d : ℕ} {Ω : Type*} (Y : Cumulative d Ω) (s : ℝ) (ω : Ω) :
    Stock d := fun i => ((Y ω i).measure {s}).toReal

/-- The continuous part of a cumulative control's measure, excluding its atoms.

Derived here by restricting its Stieltjes measure off the jump times.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, definition of `Yᶜ,Zᶜ` after (2.3).
-/
noncomputable def continuousPart (Y : StieltjesFunction ℝ) : Measure ℝ :=
  Y.measure.restrict {s | Y.measure {s} = 0}

/-- The expected discounted gross revenue or cost. The Stieltjes integral starts
at the closed endpoint, and evaluates prices at the pre-jump state.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.4). -/
noncomputable def gross {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : Model d) (price : Stock d → Stock d) (x : Stock d) (X : Process d Ω)
    (Y : Cumulative d Ω) : ℝ≥0∞ :=
  ∫⁻ ω, (∑ i, ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal
    (Real.exp (-m.discount * s) * price (preStock x X s ω) i) ∂(Y ω i).measure) ∂P

/-- The extended reward exists when the difference of gross expected revenue
and gross expected cost is defined. This rules out `∞−∞`, not one-sided infinity.

Derived here to avoid inventing a payoff for strategies where Eq. (2.4) is undefined.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (2.4)–(2.5). -/
def HasPayoff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m : Model d)
    (x : Stock d) (X : Process d Ω) (Y Z : Cumulative d Ω) : Prop :=
  gross P m m.harvestPrice x X Y < ∞ ∨ gross P m m.seedCost x X Z < ∞

/-- The performance of a control for which the extended difference is defined.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.4). -/
noncomputable def payoff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m : Model d)
    (x : Stock d) (X : Process d Ω) (Y Z : Cumulative d Ω) : EReal :=
  (gross P m m.harvestPrice x X Y : EReal) - (gross P m m.seedCost x X Z : EReal)

/-- The extended value on any specified set of permitted state paths, with the
full orthant or the upper-capped box as the two applications below.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eqs. (2.5), (2.16).
-/
noncomputable def valueOn {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω} (m : Model d) (P : Measure Ω)
    (F : Filtration ℝ≥0 ms) (W : Process d Ω) (S : Set (Stock d)) (x : Stock d) : EReal :=
  sSup {r | ∃ Y Z X, IsAdmissible m P F W x Y Z X ∧
    (∀ᵐ ω ∂P, ∀ t, X t ω ∈ S) ∧ HasPayoff P m x X Y Z ∧ r = payoff P m x X Y Z}

/-- The value with no cap other than nonnegative stocks.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.5). -/
noncomputable def value {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω} (m : Model d) (P : Measure Ω)
    (F : Filtration ℝ≥0 ms) (W : Process d Ω) (x : Stock d) : EReal :=
  valueOn m P F W (orthant d) x

/-- The zero control has no atoms, including at time zero.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, uncontrolled Eq. (2.1). -/
noncomputable def zeroControl {d : ℕ} {Ω : Type*} : Cumulative d Ω :=
  fun _ _ => StieltjesFunction.const ℝ 0

/-- The standing assumption on prices, coefficients, and well-posed uncontrolled solutions.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Assumption 2.2. -/
def Standing {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω} (m : Model d) (P : Measure Ω)
    (F : Filtration ℝ≥0 ms) (W : Process d Ω) : Prop :=
  PriceAssumptions m ∧ ContinuousOn m.drift (orthant d) ∧
    (∀ i j, ContinuousOn (fun x => m.noise x i j) (orthant d)) ∧
    ∀ x ∈ orthant d, ∃ X, IsAdmissible m P F W x zeroControl zeroControl X

/-- The intervention operator is the supremum of the post-jump candidate plus
cash over admissible stock displacements. It allows the zero jump.

Derived here as the nonlocal counterpart of the source's local gradient bands.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.6) and Eq. (A.7). -/
noncomputable def jumpEnvelope {d : ℕ} (m : Model d) (Φ : Stock d → ℝ) (x : Stock d) : EReal :=
  sSup {r | ∃ H Z : Stock d, 0 ≤ H ∧ 0 ≤ Z ∧ x - H + Z ∈ orthant d ∧
    r = ((Φ (x - H + Z) + jumpPayoff m x H Z : ℝ) : EReal)}

/-- The finite-jump inequalities are equivalent to the candidate dominating the
intervention operator. The supremum convention also covers unbounded rewards.

Derived here directly by the supremum order laws.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.6) and Eq. (A.7). -/
theorem jumpEnvelope_le_iff {d : ℕ} (m : Model d) (Φ : Stock d → ℝ) :
    (∀ x ∈ orthant d, jumpEnvelope m Φ x ≤ (Φ x : EReal)) ↔ JumpDominates m Φ := by
  constructor
  · intro h x hx H Z hH hZ hy
    have hmem : ((Φ (x - H + Z) + jumpPayoff m x H Z : ℝ) : EReal) ∈
        {r | ∃ H Z : Stock d, 0 ≤ H ∧ 0 ≤ Z ∧ x - H + Z ∈ orthant d ∧
          r = ((Φ (x - H + Z) + jumpPayoff m x H Z : ℝ) : EReal)} := ⟨H, Z, hH, hZ, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_sSup hmem).trans (h x hx))
  · intro h x hx
    apply sSup_le
    rintro _ ⟨H, Z, hH, hZ, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h x hx H Z hH hZ hy)

/-- The stopped time `N ∧ inf {t ≥ 0: |X(t)| ≥ N}`. Inserting `N` before taking
the infimum also returns `N` when the exit set is empty.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Eq. (2.15). -/
noncomputable def stoppedHorizon {d : ℕ} {Ω : Type*} (X : Process d Ω) (N : ℕ) (ω : Ω) : ℝ :=
  sInf (insert (N : ℝ) {t | 0 ≤ t ∧
    (N : ℝ) ≤ Real.sqrt (∑ i, (X t.toNNReal ω i) ^ 2)})

end Domains.Biology.Ecology.SingularHarvesting
