/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Sub.Unbundled.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public noncomputable section

namespace WantedExt.Economics.NonBayesianUpdatingTemptationWanted

open MeasureTheory
open scoped BigOperators ENNReal NNReal

abbrev Lottery (X : Type*) [MeasurableSpace X] := ProbabilityMeasure X

abbrev Act (X S₂ : Type*) [MeasurableSpace X] := S₂ → ProbabilityMeasure X

abbrev ContMenu (X S₁ S₂ : Type*) [MeasurableSpace X] := S₁ → Set (Act X S₂)

def IsValidMenu (X S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (M : Set (Act X S₂)) : Prop :=
  M.Nonempty ∧ IsClosed M

def IsValidLotteryMenu (X : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (L : Set (Lottery X)) : Prop :=
  L.Nonempty ∧ IsClosed L

def IsValidCont (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (F : ContMenu X S₁ S₂) : Prop :=
  ∀ s₁, IsValidMenu X S₂ (F s₁)

def mixLottery (X : Type*) [MeasurableSpace X] (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (mu nu : Lottery X) : Lottery X :=
  let a : ℝ≥0 := ⟨lam, h0⟩
  have ha : a ≤ 1 := h1
  have hsum : a + (1 - a) = 1 := add_tsub_cancel_of_le ha
  ⟨(a • (mu : Measure X) + (1 - a) • (nu : Measure X) : Measure X), by
    refine IsProbabilityMeasure.mk ?_
    have hmu : (mu : Measure X) Set.univ = 1 := mu.property.measure_univ
    have hnu : (nu : Measure X) Set.univ = 1 := nu.property.measure_univ
    simp only [add_apply, MeasureTheory.Measure.coe_nnreal_smul_apply, hmu, hnu,
      mul_one]
    calc ((a : ℝ≥0∞) + ((1 - a : ℝ≥0) : ℝ≥0∞))
        = (((a + (1 - a) : ℝ≥0)) : ℝ≥0∞) := by rw [ENNReal.coe_add]
      _ = 1 := by rw [hsum, ENNReal.coe_one]⟩

def mixAct (X S₂ : Type*) [MeasurableSpace X] (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f g : Act X S₂) : Act X S₂ :=
  fun s₂ => mixLottery X lam h0 h1 (f s₂) (g s₂)

def mixMenu (X S₂ : Type*) [MeasurableSpace X] (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (M N : Set (Act X S₂)) : Set (Act X S₂) :=
  {h | ∃ f ∈ M, ∃ g ∈ N, h = mixAct X S₂ lam h0 h1 f g}

def mixCont (X S₁ S₂ : Type*) [MeasurableSpace X] (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (F G : ContMenu X S₁ S₂) : ContMenu X S₁ S₂ :=
  fun s₁ => mixMenu X S₂ lam h0 h1 (F s₁) (G s₁)

def unionCont (X S₁ S₂ : Type*) [MeasurableSpace X] (F G : ContMenu X S₁ S₂) :
    ContMenu X S₁ S₂ :=
  fun s₁ => F s₁ ∪ G s₁

def diracLottery (X : Type*) [MeasurableSpace X] (x : X) : Lottery X :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

def constAct (X S₂ : Type*) [MeasurableSpace X] (ell : Lottery X) : Act X S₂ :=
  fun _ => ell

def embedLotteryMenu (X S₁ S₂ : Type*) [MeasurableSpace X] (L : Set (Lottery X)) :
    ContMenu X S₁ S₂ :=
  fun _ => {f | ∃ ell ∈ L, f = constAct X S₂ ell}

def embedOutcome (X S₁ S₂ : Type*) [MeasurableSpace X] (x : X) : ContMenu X S₁ S₂ :=
  fun _ => {constAct X S₂ (diracLottery X x)}

def actDrop (X S₂ : Type*) [MeasurableSpace X] (f : Act X S₂) (s₂ : S₂) :
    {s₂' : S₂ // s₂' ≠ s₂} → Lottery X :=
  fun s₂' => f s₂'.val

def spliceAct (X S₂ : Type*) [MeasurableSpace X] [DecidableEq S₂] (ell : Lottery X)
    (s₂ : S₂) (f : Act X S₂) : Act X S₂ :=
  Function.update f s₂ ell

def spliceMenu (X S₂ : Type*) [MeasurableSpace X] [DecidableEq S₂] (L : Set (Lottery X))
    (s₂ : S₂) (M : Set (Act X S₂)) : Set (Act X S₂) :=
  {h | ∃ ell ∈ L, ∃ f ∈ M, h = spliceAct X S₂ ell s₂ f}

def replaceCont (X S₁ S₂ : Type*) [MeasurableSpace X] [DecidableEq S₁]
    (F : ContMenu X S₁ S₂) (s₁ : S₁) (M : Set (Act X S₂)) : ContMenu X S₁ S₂ :=
  Function.update F s₁ M

def Indiff (X S₁ S₂ : Type*) [MeasurableSpace X]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) (F G : ContMenu X S₁ S₂) :
    Prop :=
  R F G ∧ R G F

def IsNull (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) (s₁ : S₁) (s₂ : S₂) : Prop :=
  ∀ F F' : ContMenu X S₁ S₂, IsValidCont X S₁ S₂ F → IsValidCont X S₁ S₂ F' →
    (∀ s₁', s₁' ≠ s₁ → F' s₁' = F s₁') →
    ((fun f => actDrop X S₂ f s₂) '' (F' s₁) =
      (fun f => actDrop X S₂ f s₂) '' (F s₁)) →
    Indiff X S₁ S₂ R F' F

abbrev vietorisTop (X S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] : TopologicalSpace (Set (Act X S₂)) :=
  TopologicalSpace.generateFrom
    {s | ∃ U : Set (Act X S₂), IsOpen U ∧
      (s = {M | M ⊆ U} ∨ s = {M | (M ∩ U).Nonempty})}

abbrev contTop (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] : TopologicalSpace (ContMenu X S₁ S₂) :=
  @Pi.topologicalSpace S₁ (fun _ => Set (Act X S₂)) (fun _ => vietorisTop X S₂)

abbrev validSubTop (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] :
    TopologicalSpace {F : ContMenu X S₁ S₂ // IsValidCont X S₁ S₂ F} :=
  TopologicalSpace.induced Subtype.val (contTop X S₁ S₂)

def AxOrder (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) : Prop :=
  (∀ F G, IsValidCont X S₁ S₂ F → IsValidCont X S₁ S₂ G → R F G ∨ R G F) ∧
    (∀ F G H, IsValidCont X S₁ S₂ F → IsValidCont X S₁ S₂ G →
      IsValidCont X S₁ S₂ H → R F G → R G H → R F H)

def AxContinuity (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) : Prop :=
  ∀ G, IsValidCont X S₁ S₂ G →
    @IsClosed _ (validSubTop X S₁ S₂) {c | R c.val G} ∧
    @IsClosed _ (validSubTop X S₁ S₂) {c | R G c.val}

def AxIndependence (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) : Prop :=
  ∀ F G F', IsValidCont X S₁ S₂ F → IsValidCont X S₁ S₂ G →
    IsValidCont X S₁ S₂ F' →
    ∀ lam : ℝ, ∀ hpos : 0 < lam, ∀ hle : lam ≤ 1,
      (R F G ↔ R (mixCont X S₁ S₂ lam (le_of_lt hpos) hle F F')
        (mixCont X S₁ S₂ lam (le_of_lt hpos) hle G F'))

def AxNondegeneracy (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) : Prop :=
  ∃ x y : X, R (embedOutcome X S₁ S₂ x) (embedOutcome X S₁ S₂ y) ∧
    ¬ R (embedOutcome X S₁ S₂ y) (embedOutcome X S₁ S₂ x)

def AxSetBetweenness (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) : Prop :=
  ∀ s₁, ∀ F G, IsValidCont X S₁ S₂ F → IsValidCont X S₁ S₂ G →
    (∀ s₁', s₁' ≠ s₁ → F s₁' = G s₁') → R F G →
    (R F (unionCont X S₁ S₂ F G) ∧ R (unionCont X S₁ S₂ F G) G)

def AxStrategicRationality (X S₁ S₂ : Type*) [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) : Prop :=
  ∀ L L', IsValidLotteryMenu X L → IsValidLotteryMenu X L' →
    R (embedLotteryMenu X S₁ S₂ L') (embedLotteryMenu X S₁ S₂ L) →
    Indiff X S₁ S₂ R (embedLotteryMenu X S₁ S₂ L')
      (embedLotteryMenu X S₁ S₂ (L' ∪ L))

def AxStateIndependence (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [DecidableEq S₁] [DecidableEq S₂]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) : Prop :=
  ∀ s₁ s₂, ¬ IsNull X S₁ S₂ R s₁ s₂ → ∀ F, IsValidCont X S₁ S₂ F →
    ∀ L L', IsValidLotteryMenu X L → IsValidLotteryMenu X L' →
      (R (embedLotteryMenu X S₁ S₂ L') (embedLotteryMenu X S₁ S₂ L) ↔
        R (replaceCont X S₁ S₂ F s₁ (spliceMenu X S₂ L' s₂ (F s₁)))
          (replaceCont X S₁ S₂ F s₁ (spliceMenu X S₂ L s₂ (F s₁))))

def AxFullSupport (X S₁ S₂ : Type*) [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) : Prop :=
  ∀ s₁, ∃ F' F, IsValidCont X S₁ S₂ F' ∧ IsValidCont X S₁ S₂ F ∧
    (∀ s₁', s₁' ≠ s₁ → F' s₁' = F s₁') ∧ ¬ Indiff X S₁ S₂ R F' F

def expU (X S₂ : Type*) [MeasurableSpace X] [Fintype S₂] (u : Lottery X → ℝ)
    (w : S₂ → ℝ) (f : Act X S₂) : ℝ :=
  ∑ s₂, w s₂ * u (f s₂)

def jointVal (X S₂ : Type*) [MeasurableSpace X] [Fintype S₂] (u : Lottery X → ℝ)
    (p q : S₂ → ℝ) (a : ℝ) (f : Act X S₂) : ℝ :=
  expU X S₂ u p f + a * expU X S₂ u q f

def temptVal (X S₂ : Type*) [MeasurableSpace X] [Fintype S₂] (u : Lottery X → ℝ)
    (q : S₂ → ℝ) (a : ℝ) (f : Act X S₂) : ℝ :=
  a * expU X S₂ u q f

def menuSupJoint (X S₂ : Type*) [MeasurableSpace X] [Fintype S₂] (u : Lottery X → ℝ)
    (p q : S₂ → ℝ) (a : ℝ) (M : Set (Act X S₂)) : ℝ :=
  sSup ((fun f => jointVal X S₂ u p q a f) '' M)

def menuSupTempt (X S₂ : Type*) [MeasurableSpace X] [Fintype S₂] (u : Lottery X → ℝ)
    (q : S₂ → ℝ) (a : ℝ) (M : Set (Act X S₂)) : ℝ :=
  sSup ((fun f => temptVal X S₂ u q a f) '' M)

def menuU (X S₂ : Type*) [MeasurableSpace X] [Fintype S₂] (u : Lottery X → ℝ)
    (p q : S₂ → ℝ) (a : ℝ) (M : Set (Act X S₂)) : ℝ :=
  menuSupJoint X S₂ u p q a M - menuSupTempt X S₂ u q a M

def repU (X S₁ S₂ : Type*) [MeasurableSpace X] [Fintype S₁] [Fintype S₂]
    (u : Lottery X → ℝ) (p₁ : S₁ → ℝ) (p q : S₁ → S₂ → ℝ) (a : S₁ → ℝ)
    (F : ContMenu X S₁ S₂) : ℝ :=
  ∑ s₁, p₁ s₁ * menuU X S₂ u (p s₁) (q s₁) (a s₁) (F s₁)

def HasTemptationRepresentation (X S₁ S₂ : Type*) [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [Fintype S₁] [Fintype S₂]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) : Prop :=
  ∃ (u : Lottery X → ℝ) (p₁ : S₁ → ℝ) (p q : S₁ → S₂ → ℝ) (a : S₁ → ℝ),
    (∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (mu nu : Lottery X),
      u (mixLottery X lam h0 h1 mu nu) = lam * u mu + (1 - lam) * u nu) ∧
    Continuous u ∧
    (∃ mu nu, u mu ≠ u nu) ∧
    (∀ s₁, 0 ≤ p₁ s₁) ∧ (∑ s₁, p₁ s₁ = 1) ∧ (∀ s₁, 0 < p₁ s₁) ∧
    (∀ s₁, (∀ s₂, 0 ≤ p s₁ s₂) ∧ ∑ s₂, p s₁ s₂ = 1) ∧
    (∀ s₁, (∀ s₂, 0 ≤ q s₁ s₂) ∧ ∑ s₂, q s₁ s₂ = 1) ∧
    (∀ s₁ s₂, q s₁ s₂ ≠ 0 → p s₁ s₂ ≠ 0) ∧
    (∀ s₁, 0 ≤ a s₁) ∧
    (∀ M s₁, IsValidMenu X S₂ M →
      (∃ f ∈ M, jointVal X S₂ u (p s₁) (q s₁) (a s₁) f =
        menuSupJoint X S₂ u (p s₁) (q s₁) (a s₁) M) ∧
      (∃ f ∈ M, temptVal X S₂ u (q s₁) (a s₁) f =
        menuSupTempt X S₂ u (q s₁) (a s₁) M)) ∧
    (∀ F G, IsValidCont X S₁ S₂ F → IsValidCont X S₁ S₂ G →
      (R F G ↔ repU X S₁ S₂ u p₁ p q a G ≤ repU X S₁ S₂ u p₁ p q a F))

/-- **Axiomatization of non-Bayesian updating with temptation.** Let `X` be a compact metric
space of outcomes with its Borel σ-algebra, `Lottery X` the Borel probability measures `Δ(X)`
with the topology of weak convergence, and `S₁`, `S₂` nonempty finite sets of states resolved at
times 1 and 2 (the source's finite state spaces, taken nonempty). Acts (`Act`) are maps
`S₂ → Δ(X)`; menus are nonempty closed sets of acts (`IsValidMenu`); contingent menus
(`ContMenu`, valid ones `IsValidCont`) are maps `S₁ →` menus; and `R` is a preference on
contingent menus. Menus mix by `mixMenu`/`mixCont` through `mixLottery`, unite statewise by
`unionCont`, outcomes and lottery menus are identified with contingent menus of constant acts by
`embedOutcome`/`embedLotteryMenu`, `actDrop` is `f_{-s₂}`, `IsNull` is nullity of `(s₁, s₂)`,
`spliceAct`/`spliceMenu` are `ℓ s₂ f`/`L s₂ M`, and `replaceCont` is `(F_{-s₁}, M)`. Then `R`
satisfies Axioms 1–8 — `AxOrder` (completeness and transitivity), `AxContinuity` (upper and lower
contour sets closed for the Vietoris topology on menus, which is the page's Hausdorff-metric
topology on the compact act space, in the subspace of valid contingent menus), `AxIndependence`,
`AxNondegeneracy`, `AxSetBetweenness`, `AxStrategicRationality`, `AxStateIndependence` and
`AxFullSupport` — if and only if `R` admits a temptation representation
(`HasTemptationRepresentation`): a mixture-linear continuous nonconstant `u`, a full-support
probability `p₁` on `S₁`, probabilities `p(·|s₁)` and `q(·|s₁)` on `S₂` with `q ≪ p` stated
pointwise (equivalent on finite `S₂`), and `α : S₁ → [0, ∞)`, such that
`R F G ↔ repU G ≤ repU F` with `repU F = ∑ s₁, p₁ s₁ * menuU (F s₁)`, where the page's integrals
over the finite set `S₂` are finite sums (`expU`) and each `max` is the `sSup` over the menu,
stated attained.

Source: L. G. Epstein, "An axiomatic model of non-Bayesian updating", _Review of Economic
Studies_ 73(2) (2006), 413–436, https://doi.org/10.1111/j.1467-937X.2006.00381.x, Section 2.1
(primitives, footnote 8), Section 2.2 ((4)–(6) and the regularity conditions Reg1–Reg4),
Section 3.1 (Axioms 1–8, nullity and the notation (15)) and Section 3.2 (Theorem 1). 417–425. -/
theorem_wanted nonBayesianUpdating_temptation_axiomatization
    (X S₁ S₂ : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype S₁] [Fintype S₂] [DecidableEq S₁] [DecidableEq S₂] [Nonempty S₁] [Nonempty S₂]
    (R : ContMenu X S₁ S₂ → ContMenu X S₁ S₂ → Prop) :
    (AxOrder X S₁ S₂ R ∧ AxContinuity X S₁ S₂ R ∧ AxIndependence X S₁ S₂ R ∧
      AxNondegeneracy X S₁ S₂ R ∧ AxSetBetweenness X S₁ S₂ R ∧
      AxStrategicRationality X S₁ S₂ R ∧ AxStateIndependence X S₁ S₂ R ∧
      AxFullSupport X S₁ S₂ R) ↔
    HasTemptationRepresentation X S₁ S₂ R

end WantedExt.Economics.NonBayesianUpdatingTemptationWanted
