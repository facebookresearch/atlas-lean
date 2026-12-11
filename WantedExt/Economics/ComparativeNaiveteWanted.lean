/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Preference.UtilityRepresentation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sets.Compacts

@[expose] public section

open MeasureTheory TopologicalSpace

namespace MathlibExt.Economics.ComparativeNaiveteWanted

abbrev Menu (C : Type*) [TopologicalSpace C] [MeasurableSpace C]
    [OpensMeasurableSpace C] :=
  NonemptyCompacts (ProbabilityMeasure C)

noncomputable def lotteryMixture {C : Type*} [MeasurableSpace C] (α : unitInterval)
    (p q : ProbabilityMeasure C) : ProbabilityMeasure C :=
  ⟨unitInterval.toNNReal α • (p : Measure C) +
    unitInterval.toNNReal (unitInterval.symm α) • (q : Measure C), inferInstance⟩

def IsExpectedUtility {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    [OpensMeasurableSpace C]
    (u : C(ProbabilityMeasure C, ℝ)) : Prop :=
  ∀ (α : unitInterval) (p q : ProbabilityMeasure C),
    u (lotteryMixture α p q) = (α : ℝ) * u p + (1 - (α : ℝ)) * u q

def IsNontrivial {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    [OpensMeasurableSpace C]
    (u : C(ProbabilityMeasure C, ℝ)) : Prop :=
  ∃ p q, u p ≠ u q

def PosAffineEquiv {X : Type*} (u v : X → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ p, u p = a * v p + b

noncomputable def menuMax {X : Type*} [TopologicalSpace X]
    (u : C(X, ℝ)) (x : NonemptyCompacts X) : ℝ :=
  u (x.isCompact.exists_isMaxOn x.nonempty u.continuous.continuousOn).choose

noncomputable def best {X : Type*} [TopologicalSpace X]
    (u : C(X, ℝ)) (x : NonemptyCompacts X) : NonemptyCompacts X :=
  ⟨⟨(x : Set X) ∩ {p | u p = menuMax u x},
    x.isCompact.inter_right (isClosed_eq u.continuous continuous_const)⟩,
    ⟨(x.isCompact.exists_isMaxOn x.nonempty u.continuous.continuousOn).choose,
      (x.isCompact.exists_isMaxOn x.nonempty u.continuous.continuousOn).choose_spec.1,
      rfl⟩⟩

def IsStrotzRepresentation {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    [OpensMeasurableSpace C]
    (P : Preference (Menu C)) (ch : Menu C → ProbabilityMeasure C)
    (u v vhat : C(ProbabilityMeasure C, ℝ)) : Prop :=
  IsExpectedUtility u ∧ IsNontrivial u ∧
  IsExpectedUtility v ∧ IsNontrivial v ∧
  IsExpectedUtility vhat ∧ IsNontrivial vhat ∧
  P.Represents (fun x => menuMax u (best vhat x)) ∧
  ∀ x, ch x ∈ best u (best v x)

def IsNaive {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    [OpensMeasurableSpace C]
    (P : Preference (Menu C)) (ch : Menu C → ProbabilityMeasure C) : Prop :=
  ∀ x, P.R x {ch x}

def IsSophisticated {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    [OpensMeasurableSpace C]
    (P : Preference (Menu C)) (ch : Menu C → ProbabilityMeasure C) : Prop :=
  ∀ x, P.Indiff x {ch x}

def MoreAligned {X : Type*} (u vhat v : X → ℝ) : Prop :=
  (∃ α ∈ Set.Icc (0 : ℝ) 1,
    PosAffineEquiv vhat (fun p => α * u p + (1 - α) * v p)) ∨
  PosAffineEquiv v (fun p => -u p)

def MoreNaive {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    [OpensMeasurableSpace C]
    (P₁ P₂ : Preference (Menu C)) (ch₁ ch₂ : Menu C → ProbabilityMeasure C) : Prop :=
  ∀ (x : Menu C) (p : ProbabilityMeasure C),
    P₂.StrictPref x {p} ∧ P₂.StrictPref {p} {ch₂ x} →
    P₁.StrictPref x {p} ∧ P₁.StrictPref {p} {ch₁ x}

noncomputable def overvaluation {C : Type*} [TopologicalSpace C] [MeasurableSpace C]
    [OpensMeasurableSpace C]
    (u v vhat : C(ProbabilityMeasure C, ℝ)) (x : Menu C) : ℝ :=
  menuMax u (best vhat x) - menuMax u (best v x)

/-- **Comparative naivete: underdemand for commitment, overvaluation and alignment.**
Let `C` be a compact metrizable outcome space, with its Borel sigma algebra, and let menus
be nonempty compact sets of Borel probability measures with the weak topology. Suppose two
naive individuals have Strotz representations `(u, v₁, vhat₁)` and `(u, v₂, vhat₂)` sharing
`u`, with all utilities continuous, mixture preserving and nonconstant. The following are
equivalent: individual 1 is more naive than individual 2; every menu has at least as much
overvaluation for individual 1; and the three comparisons `vhat₁ ≫ᵤ vhat₂`, `vhat₂ ≫ᵤ v₂`,
and `v₂ ≫ᵤ v₁` hold, or `vhat₂` is positive affinely equivalent to `v₂`.

Here strict preference is weak preference together with failure of the reverse comparison;
choice maximizes `u` among the `v`-maximizers. Alignment includes both endpoints of `[0, 1]`
and the exceptional case where the less aligned utility is positive affinely equivalent to
`-u`. The three-way equivalence is recorded as two biconditionals.

Source: D. S. Ahn, R. Iijima, Y. Le Yaouanq and T. Sarver,
*Behavioural characterizations of naivete for time-inconsistent preferences*,
Review of Economic Studies 86(6) (2019), 2319–2355,
https://doi.org/10.1093/restud/rdy076, Section 3.3, Definitions 4–5 and Theorem 2,
pp. 2333–2335. -/
theorem_wanted moreNaive_iff_overvaluation_iff_alignment
    {C : Type*} [TopologicalSpace C] [CompactSpace C] [MetrizableSpace C]
    [MeasurableSpace C] [BorelSpace C]
    (P₁ P₂ : Preference (Menu C)) (ch₁ ch₂ : Menu C → ProbabilityMeasure C)
    (u v₁ v₂ vhat₁ vhat₂ : C(ProbabilityMeasure C, ℝ))
    (hrep₁ : IsStrotzRepresentation P₁ ch₁ u v₁ vhat₁)
    (hrep₂ : IsStrotzRepresentation P₂ ch₂ u v₂ vhat₂)
    (hnaive₁ : IsNaive P₁ ch₁) (hnaive₂ : IsNaive P₂ ch₂) :
    (MoreNaive P₁ P₂ ch₁ ch₂ ↔
      ∀ x, overvaluation u v₂ vhat₂ x ≤ overvaluation u v₁ vhat₁ x) ∧
    ((∀ x, overvaluation u v₂ vhat₂ x ≤ overvaluation u v₁ vhat₁ x) ↔
      (MoreAligned u vhat₁ vhat₂ ∧ MoreAligned u vhat₂ v₂ ∧ MoreAligned u v₂ v₁) ∨
        PosAffineEquiv vhat₂ v₂)

end MathlibExt.Economics.ComparativeNaiveteWanted
