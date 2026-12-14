/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Topology.UnitInterval

/-!
# Vector expected utility

The setting of Siniscalchi's vector expected utility (VEU): a measurable state space `Ω`, a convex
set `X` of consequences inside a real vector space, the simple acts `Ω → X` mixed pointwise, and a
preference relation on them. This module defines the eight axioms of the axiomatization, the
crisp acts, and the VEU representations `(u, p, n, ζ, A)`, sharp or not.

## Main definitions

* `ConsequenceSet`, `SimpleAct`: the convex set of consequences and the acts of finite range with
  measurable fibers, with the pointwise mixture `SimpleAct.mix`.
* `WeakOrder`, `Monotonicity`, `Continuity`, `Nondegeneracy`, `WeakCertaintyIndependence`,
  `MonotoneContinuity`, `ComplementaryIndependence`, `ComplementaryTranslationInvariance` and
  `SatisfiesAxioms`: Axioms 1–8.
* `IsVEURepresentation`, `IsSharp`, `HasVEURepresentation`, `HasSharpVEURepresentation`.

## References

* [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation*, Econometrica 77(3)
  (2009), 801–855][siniscalchi2009veu]: Section 2 (notation, Definitions 1 and 2) and Section 3
  (Axioms 1–8, Definition 3).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped unitInterval

namespace Domains.Economics.VectorExpectedUtility

universe u v

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

/-- **Convex set of consequences.** A convex subset `carrier` of the real vector space `V`, whose
elements are the consequences (outcomes, prizes), mixed by `α x + (1 - α) y`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
2)][siniscalchi2009veu]. -/
structure ConsequenceSet (V : Type v) [AddCommGroup V] [Module ℝ V] where
  /-- The consequences. -/
  carrier : Set V
  /-- The set of consequences is convex. -/
  convex : Convex ℝ carrier

namespace ConsequenceSet

instance : CoeSort (ConsequenceSet V) (Type v) := ⟨fun X => X.carrier⟩

/-- **Mixture of consequences.** `X.mix α x y = α x + (1 - α) y`, for `α ∈ [0, 1]`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
2)][siniscalchi2009veu]. -/
def mix (X : ConsequenceSet V) (α : I) (x y : X) : X :=
  ⟨(α : ℝ) • (x : V) + (1 - (α : ℝ)) • (y : V),
    X.convex x.2 y.2 α.2.1 (sub_nonneg.2 α.2.2) (by ring)⟩

/-- The weight `1 / 2` of the half-and-half mixture. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

end ConsequenceSet

/-- **Simple act.** A simple act on the measurable space `Ω` with consequences in `X` is a map
`Ω → X` of finite range whose fibers are events; for a map of finite range this is
`Σ`-measurability. The set of simple acts is `F₀`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
2)][siniscalchi2009veu]. -/
@[ext]
structure SimpleAct (Ω : Type u) [MeasurableSpace Ω] (X : ConsequenceSet V) where
  /-- The consequence at each state. -/
  toFun : Ω → X
  /-- The act has finite range. -/
  finite_range : (Set.range toFun).Finite
  /-- Each fiber of the act is an event. -/
  measurableSet_fiber : ∀ x : X, MeasurableSet (toFun ⁻¹' {x})

namespace SimpleAct

variable {Ω : Type u} [MeasurableSpace Ω] {X : ConsequenceSet V}

instance : CoeFun (SimpleAct Ω X) (fun _ => Ω → X) := ⟨toFun⟩

/-- **Constant act.** The act giving the consequence `x` at every state, identified with `x`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
2)][siniscalchi2009veu]. -/
def const (x : X) : SimpleAct Ω X where
  toFun _ := x
  finite_range := (Set.finite_singleton x).subset (by rintro _ ⟨_, rfl⟩; rfl)
  measurableSet_fiber y := by
    by_cases h : y = x
    · simp [h]
    · have : (fun _ : Ω => x) ⁻¹' {y} = ∅ := by
        ext ω
        simp [Ne.symm h]
      rw [this]
      exact MeasurableSet.empty

/-- **Pointwise mixture of acts.** `mix α f g` is the act assigning `α f ω + (1 - α) g ω` to each
state `ω`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
3)][siniscalchi2009veu]. -/
def mix (α : I) (f g : SimpleAct Ω X) : SimpleAct Ω X where
  toFun ω := X.mix α (f ω) (g ω)
  finite_range := by
    refine (f.finite_range.image2 (X.mix α) g.finite_range).subset ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨f ω, ⟨ω, rfl⟩, g ω, ⟨ω, rfl⟩, rfl⟩
  measurableSet_fiber v := by
    have : (fun ω => X.mix α (f ω) (g ω)) ⁻¹' {v} =
        ⋃ x ∈ Set.range f, ⋃ y ∈ Set.range g, ⋃ (_ : X.mix α x y = v),
          (f ⁻¹' {x} ∩ g ⁻¹' {y}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        exists_prop, Set.mem_range]
      constructor
      · intro h
        exact ⟨f ω, ⟨ω, rfl⟩, g ω, ⟨ω, rfl⟩, h, rfl, rfl⟩
      · rintro ⟨x, _, y, _, hxy, hx, hy⟩
        rw [hx, hy]
        exact hxy
    rw [this]
    refine f.finite_range.measurableSet_biUnion fun x _ => ?_
    refine g.finite_range.measurableSet_biUnion fun y _ => ?_
    refine MeasurableSet.iUnion fun _ => ?_
    exact (f.measurableSet_fiber x).inter (g.measurableSet_fiber y)

/-- **Two-valued act.** `xEy`, which yields `x` on the event `E` and `y` elsewhere.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
3, before Axiom 6)][siniscalchi2009veu]. -/
def ite (E : Set Ω) (hE : MeasurableSet E) (x y : X) : SimpleAct Ω X where
  toFun ω := open Classical in if ω ∈ E then x else y
  finite_range := by
    refine (Set.toFinite {x, y}).subset ?_
    rintro _ ⟨ω, rfl⟩
    by_cases h : ω ∈ E <;> simp [h]
  measurableSet_fiber v := by
    classical
    have : (fun ω => if ω ∈ E then x else y) ⁻¹' {v} =
        (E ∩ {_ω | x = v}) ∪ (Eᶜ ∩ {_ω | y = v}) := by
      ext ω
      by_cases h : ω ∈ E <;> simp [h]
    rw [this]
    exact (hE.inter (MeasurableSet.const _)).union (hE.compl.inter (MeasurableSet.const _))

end SimpleAct

section Preference

variable {Ω : Type u} [MeasurableSpace Ω] {X : ConsequenceSet V}

/-- **Indifference.** The symmetric part `f ∼ g` of the preference `R`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
2)][siniscalchi2009veu]. -/
def Indiff (R : SimpleAct Ω X → SimpleAct Ω X → Prop) (f g : SimpleAct Ω X) : Prop :=
  R f g ∧ R g f

/-- **Strict preference.** The asymmetric part `f ≻ g` of the preference `R`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
2)][siniscalchi2009veu]. -/
def StrictPref (R : SimpleAct Ω X → SimpleAct Ω X → Prop) (f g : SimpleAct Ω X) : Prop :=
  R f g ∧ ¬ R g f

/-- **Axiom 1 (weak order).** The preference `R` is transitive and complete on the simple acts.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 3,
Axiom 1)][siniscalchi2009veu]. -/
def WeakOrder (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  (∀ f g, R f g ∨ R g f) ∧ ∀ f g h, R f g → R g h → R f h

/-- **Axiom 2 (monotonicity).** If `f ω ≿ g ω` for every state `ω`, comparing the constant acts,
then `f ≿ g`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 3,
Axiom 2)][siniscalchi2009veu]. -/
def Monotonicity (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  ∀ f g : SimpleAct Ω X, (∀ ω, R (SimpleAct.const (f ω)) (SimpleAct.const (g ω))) → R f g

/-- **Axiom 3 (continuity).** For all acts `f`, `g`, `h`, the sets of `α ∈ [0, 1]` with
`α f + (1 - α) g ≿ h` and with `h ≿ α f + (1 - α) g` are closed.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 3,
Axiom 3)][siniscalchi2009veu]. -/
def Continuity (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  ∀ f g h : SimpleAct Ω X, IsClosed {α : I | R (SimpleAct.mix α f g) h} ∧
    IsClosed {α : I | R h (SimpleAct.mix α f g)}

/-- **Axiom 4 (nondegeneracy).** Not every act is preferred to every act.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 3,
Axiom 4)][siniscalchi2009veu]. -/
def Nondegeneracy (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  ¬ ∀ f g, R f g

/-- **Axiom 5 (weak certainty independence).** For acts `f`, `g`, consequences `x`, `y` and
`α ∈ (0, 1)`, `α f + (1 - α) x ≿ α g + (1 - α) x` implies `α f + (1 - α) y ≿ α g + (1 - α) y`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 3,
Axiom 5)][siniscalchi2009veu]. -/
def WeakCertaintyIndependence (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  ∀ (f g : SimpleAct Ω X) (x y : X) (α : I), 0 < α → α < 1 →
    R (SimpleAct.mix α f (SimpleAct.const x)) (SimpleAct.mix α g (SimpleAct.const x)) →
      R (SimpleAct.mix α f (SimpleAct.const y)) (SimpleAct.mix α g (SimpleAct.const y))

/-- **Axiom 6 (monotone continuity).** For decreasing events `A₀ ⊇ A₁ ⊇ ⋯` with empty
intersection and consequences `x ≻ y ≻ z`, there is `k` with `z Aₖ x ≻ y ≻ x Aₖ z`, where
`z A x` is the act yielding `z` on `A` and `x` elsewhere. The source numbers the events from `1`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 3,
Axiom 6)][siniscalchi2009veu]. -/
def MonotoneContinuity (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  ∀ (A : ℕ → Set Ω) (hA : ∀ k, MeasurableSet (A k)), (∀ k, A (k + 1) ⊆ A k) →
    (⋂ k, A k) = ∅ → ∀ x y z : X,
      StrictPref R (SimpleAct.const x) (SimpleAct.const y) →
      StrictPref R (SimpleAct.const y) (SimpleAct.const z) →
        ∃ k, StrictPref R (SimpleAct.ite (A k) (hA k) z x) (SimpleAct.const y) ∧
          StrictPref R (SimpleAct.const y) (SimpleAct.ite (A k) (hA k) x z)

/-- **Complementary acts.** The acts `f` and `f̄` are complementary if
`1/2 f ω + 1/2 f̄ ω ∼ 1/2 f ω' + 1/2 f̄ ω'` for all states `ω`, `ω'`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 3,
Definition 3)][siniscalchi2009veu]. -/
def Complementary (R : SimpleAct Ω X → SimpleAct Ω X → Prop) (f f' : SimpleAct Ω X) : Prop :=
  ∀ ω ω', Indiff R (SimpleAct.const (X.mix ConsequenceSet.half (f ω) (f' ω)))
    (SimpleAct.const (X.mix ConsequenceSet.half (f ω') (f' ω')))

/-- **Axiom 7 (complementary independence).** For complementary pairs `(f, f̄)` and `(g, ḡ)` and
`α ∈ [0, 1]`, `f ≿ f̄` and `g ≿ ḡ` imply `α f + (1 - α) g ≿ α f̄ + (1 - α) ḡ`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 3,
Axiom 7)][siniscalchi2009veu]. -/
def ComplementaryIndependence (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  ∀ f f' g g' : SimpleAct Ω X, Complementary R f f' → Complementary R g g' → ∀ α : I,
    R f f' → R g g' → R (SimpleAct.mix α f g) (SimpleAct.mix α f' g')

/-- **Axiom 8 (complementary translation invariance).** For a complementary pair `(f, f̄)` and
consequences `x`, `x̄` with `f ∼ x` and `f̄ ∼ x̄`, `1/2 f + 1/2 x̄ ∼ 1/2 f̄ + 1/2 x`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 3,
Axiom 8)][siniscalchi2009veu]. -/
def ComplementaryTranslationInvariance (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  ∀ f f' : SimpleAct Ω X, Complementary R f f' → ∀ x x' : X,
    Indiff R f (SimpleAct.const x) → Indiff R f' (SimpleAct.const x') →
      Indiff R (SimpleAct.mix ConsequenceSet.half f (SimpleAct.const x'))
        (SimpleAct.mix ConsequenceSet.half f' (SimpleAct.const x))

/-- **Axioms 1–8** on the simple acts `F₀`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
3)][siniscalchi2009veu]. -/
def SatisfiesAxioms (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  WeakOrder R ∧ Monotonicity R ∧ Continuity R ∧ Nondegeneracy R ∧ WeakCertaintyIndependence R ∧
    MonotoneContinuity R ∧ ComplementaryIndependence R ∧ ComplementaryTranslationInvariance R

/-- **Crisp act.** The act `f` is crisp if, for every consequence `x` with `f ∼ x`, every act `g`
and every `λ ∈ (0, 1]`, `λ g + (1 - λ) x ∼ λ g + (1 - λ) f`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 2,
equation (4))][siniscalchi2009veu]. -/
def IsCrisp (R : SimpleAct Ω X → SimpleAct Ω X → Prop) (f : SimpleAct Ω X) : Prop :=
  ∀ x : X, Indiff R f (SimpleAct.const x) → ∀ (g : SimpleAct Ω X) (l : I), 0 < l →
    Indiff R (SimpleAct.mix l g (SimpleAct.const x)) (SimpleAct.mix l g f)

end Preference

section Representation

variable {Ω : Type u} [MeasurableSpace Ω] {X : ConsequenceSet V}

/-- **Bounded measurable functions.** The set `B(Σ)` of the source is the sup-norm closure of the
`Σ`-measurable real functions of finite range; a real function is in it if and only if it is
measurable and bounded (derived here, not proved).

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
2)][siniscalchi2009veu]. -/
def IsBoundedMeasurable (a : Ω → ℝ) : Prop :=
  Measurable a ∧ ∃ C : ℝ, ∀ ω, |a ω| ≤ C

/-- **Adjustment vector.** The vector `E_p[ζ · a] = (E_p[ζᵢ a])_{i < n}` of the expectations of
the products of the adjustment factors with `a`, written as a sequence with the entries from
index `n` on equal to `0`, so that for `n = 0` it is `0`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section
2)][siniscalchi2009veu]. -/
def adjVec (p : ProbabilityMeasure Ω) (n : ℕ∞) (ζ : ℕ → Ω → ℝ) (a : Ω → ℝ) : ℕ → ℝ :=
  fun i => if (i : ℕ∞) < n then ∫ ω, ζ i ω * a ω ∂(p : Measure Ω) else 0

/-- **VEU evaluation.** `E_p[u ∘ f] + A (E_p[ζ · u ∘ f])`, the evaluation of an act `f` by the
tuple `(u, p, n, ζ, A)`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 2,
equation (3))][siniscalchi2009veu]. -/
def veuValue (u : X → ℝ) (p : ProbabilityMeasure Ω) (n : ℕ∞) (ζ : ℕ → Ω → ℝ)
    (A : (ℕ → ℝ) → ℝ) (f : SimpleAct Ω X) : ℝ :=
  (∫ ω, u (f ω) ∂(p : Measure Ω)) + A (adjVec p n ζ fun ω => u (f ω))

/-- **VEU representation.** The tuple `(u, p, n, ζ, A)` represents the preference `R`: `u` is
nonconstant and affine, `p` is a countably additive probability measure, `n ∈ ℕ ∪ {∞}` counts the
adjustment factors `ζᵢ`, `i < n`, which are bounded (uniformly if `n = ∞`) with `E_p[ζᵢ] = 0`, the
adjustment `A` satisfies `A 0 = 0` and `A φ = A (-φ)` on the adjustment vectors, the evaluation is
monotone for the utility profiles, and `R f g` holds exactly when the evaluation of `f` is at
least that of `g`. The source takes `A` on the set of adjustment vectors; here it is a function on
all sequences, of which only its values on adjustment vectors matter.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 2,
Definition 1)][siniscalchi2009veu]. -/
structure IsVEURepresentation (R : SimpleAct Ω X → SimpleAct Ω X → Prop) (u : X → ℝ)
    (p : ProbabilityMeasure Ω) (n : ℕ∞) (ζ : ℕ → Ω → ℝ) (A : (ℕ → ℝ) → ℝ) : Prop where
  /-- `u` is affine. -/
  affine : ∀ (α : I) (x y : X), u (X.mix α x y) = α * u x + (1 - (α : ℝ)) * u y
  /-- `u` is nonconstant. -/
  nonconstant : ∃ x y, u x ≠ u y
  /-- The adjustment factors are bounded and measurable. -/
  factor_bounded : ∀ i : ℕ, (i : ℕ∞) < n → IsBoundedMeasurable (ζ i)
  /-- If there are infinitely many adjustment factors, they are uniformly bounded. -/
  factor_uniformly_bounded : n = ⊤ → ∃ C : ℝ, ∀ i ω, |ζ i ω| ≤ C
  /-- The adjustment factors have mean zero under `p`. -/
  factor_mean_zero : ∀ i : ℕ, (i : ℕ∞) < n → ∫ ω, ζ i ω ∂(p : Measure Ω) = 0
  /-- The adjustment of the zero vector is zero. -/
  adjustment_zero : A 0 = 0
  /-- The adjustment is symmetric. -/
  adjustment_symm : ∀ f : SimpleAct Ω X,
    A (-adjVec p n ζ fun ω => u (f ω)) = A (adjVec p n ζ fun ω => u (f ω))
  /-- The evaluation is monotone in the utility profile. -/
  monotone : ∀ f g : SimpleAct Ω X, (∀ ω, u (g ω) ≤ u (f ω)) →
    veuValue u p n ζ A g ≤ veuValue u p n ζ A f
  /-- The evaluation represents the preference. -/
  represents : ∀ f g : SimpleAct Ω X, R f g ↔ veuValue u p n ζ A g ≤ veuValue u p n ζ A f

/-- **Sharp VEU representation.** The adjustment factors `ζᵢ`, `i < n`, are orthonormal in
`L²(p)`, and every crisp act has the zero adjustment vector.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 2,
Definition 2)][siniscalchi2009veu]. -/
structure IsSharp (R : SimpleAct Ω X → SimpleAct Ω X → Prop) (u : X → ℝ)
    (p : ProbabilityMeasure Ω) (n : ℕ∞) (ζ : ℕ → Ω → ℝ) : Prop where
  /-- The adjustment factors are orthonormal. -/
  orthonormal : ∀ i j : ℕ, (i : ℕ∞) < n → (j : ℕ∞) < n →
    ∫ ω, ζ i ω * ζ j ω ∂(p : Measure Ω) = if i = j then 1 else 0
  /-- Crisp acts have the zero adjustment vector. -/
  crisp_zero : ∀ f : SimpleAct Ω X, IsCrisp R f → adjVec p n ζ (fun ω => u (f ω)) = 0

/-- **The preference has a VEU representation.**

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 2,
Definition 1)][siniscalchi2009veu]. -/
def HasVEURepresentation (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  ∃ (u : X → ℝ) (p : ProbabilityMeasure Ω) (n : ℕ∞) (ζ : ℕ → Ω → ℝ) (A : (ℕ → ℝ) → ℝ),
    IsVEURepresentation R u p n ζ A

/-- **The preference has a sharp VEU representation.**

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Section 2,
Definition 2)][siniscalchi2009veu]. -/
def HasSharpVEURepresentation (R : SimpleAct Ω X → SimpleAct Ω X → Prop) : Prop :=
  ∃ (u : X → ℝ) (p : ProbabilityMeasure Ω) (n : ℕ∞) (ζ : ℕ → Ω → ℝ) (A : (ℕ → ℝ) → ℝ),
    IsVEURepresentation R u p n ζ A ∧ IsSharp R u p n ζ

end Representation

end Domains.Economics.VectorExpectedUtility
