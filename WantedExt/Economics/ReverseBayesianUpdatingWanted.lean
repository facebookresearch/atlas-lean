/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module

@[expose] public noncomputable section

namespace WantedExt.Economics.ReverseBayesianUpdatingWanted

open Convexity

abbrev Lottery (C : Type*) := StdSimplex ℝ C

abbrev Act (F C : Type*) := (F → C) → Lottery C

theorem mixture_weight_nonneg (α : Set.Icc (0 : ℝ) 1) : 0 ≤ (α : ℝ) :=
  α.property.1

theorem mixture_complement_nonneg (α : Set.Icc (0 : ℝ) 1) : 0 ≤ 1 - (α : ℝ) :=
  sub_nonneg.mpr α.property.2

theorem mixture_weights_total (α : Set.Icc (0 : ℝ) 1) :
    (α : ℝ) + (1 - (α : ℝ)) = 1 := by
  simp

def mixLottery {C : Type*} (α : Set.Icc (0 : ℝ) 1) (p q : Lottery C) : Lottery C :=
  convexCombPair (α : ℝ) (1 - (α : ℝ)) (mixture_weight_nonneg α)
    (mixture_complement_nonneg α) (mixture_weights_total α) p q

def mixAct {F C : Type*} (α : Set.Icc (0 : ℝ) 1) (f g : Act F C) : Act F C :=
  fun s => mixLottery α (f s) (g s)

def constantAct {F C : Type*} (p : Lottery C) : Act F C :=
  fun _ => p

open Classical in
def patch {F C : Type*} (f : Act F C) (E : Set (F → C)) (p : Lottery C) : Act F C :=
  E.piecewise (fun _ => p) f

def strictPreference {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ¬ R y x

def nullEvent {F C : Type*} (R : Act F C → Act F C → Prop)
    (E : Set (F → C)) : Prop :=
  ∀ (f : Act F C) (p q : Lottery C),
    R (patch f E p) (patch f E q) ∧ R (patch f E q) (patch f E p)

def feasibleStates {F C : Type*} (R : Act F C → Act F C → Prop) : Set (F → C) :=
  {s | ¬ nullEvent R {s}}

structure PreferenceAxioms {F C : Type*} (R : Act F C → Act F C → Prop) : Prop where
  complete : ∀ f g, R f g ∨ R g f
  transitive : ∀ f g h, R f g → R g h → R f h
  archimedean : ∀ f g h, strictPreference R f g → strictPreference R g h →
    ∃ α β : Set.Icc (0 : ℝ) 1,
      0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ 0 < (β : ℝ) ∧ (β : ℝ) < 1 ∧
        strictPreference R (mixAct α f h) g ∧ strictPreference R g (mixAct β f h)
  independence : ∀ (α : Set.Icc (0 : ℝ) 1), 0 < (α : ℝ) →
    ∀ f g h, R f g ↔ R (mixAct α f h) (mixAct α g h)
  monotonicity : ∀ (f : Act F C) (p q : Lottery C) (E : Set (F → C)),
    ¬ nullEvent R E → (R (patch f E p) (patch f E q) ↔
      R (constantAct p) (constantAct q))
  nontriviality : ∃ f g, strictPreference R f g

def liftLottery {C C' : Type*} (ι : C ↪ C') (p : Lottery C) : Lottery C' :=
  p.map ι

def liftState {F F' C C' : Type*} (e : F' ≃ F) (ι : C ↪ C') (s : F → C) : F' → C' :=
  fun a => ι (s (e a))

def invariantRiskPreferences {F F' C C' : Type*} (ι : C ↪ C')
    (R : Act F C → Act F C → Prop) (R' : Act F' C' → Act F' C' → Prop) : Prop :=
  ∀ p q : Lottery C, R (constantAct p) (constantAct q) ↔
    R' (constantAct (liftLottery ι p)) (constantAct (liftLottery ι q))

def awarenessConsistency {F F' C C' : Type*} (e : F' ≃ F) (ι : C ↪ C')
    (R : Act F C → Act F C → Prop) (R' : Act F' C' → Act F' C' → Prop) : Prop :=
  ∀ (f g : Act F C) (f' g' : Act F' C'),
    (∀ s ∈ feasibleStates R, f' (liftState e ι s) = liftLottery ι (f s)) →
    (∀ s ∈ feasibleStates R, g' (liftState e ι s) = liftLottery ι (g s)) →
    (∀ t ∈ feasibleStates R', t ∉ liftState e ι '' feasibleStates R → f' t = g' t) →
    (R f g ↔ R' f' g')

open Classical in
def expectedUtility {F C : Type*} [Fintype F] [Fintype C]
    (U : Lottery C → ℝ) (π : Lottery (F → C)) (f : Act F C) : ℝ :=
  ∑ s : F → C, U (f s) * π.weights s

structure Representation {F C : Type*} [Fintype F] [Fintype C]
    (R : Act F C → Act F C → Prop) (U : Lottery C → ℝ)
    (π : Lottery (F → C)) : Prop where
  affine : IsAffineMap ℝ U
  nonconstant : ∃ p q, U p ≠ U q
  represents : ∀ f g, R f g ↔ expectedUtility U π g ≤ expectedUtility U π f

structure RepresentationUniqueness {F C : Type*} [Fintype F] [Fintype C]
    (R : Act F C → Act F C → Prop) (U : Lottery C → ℝ)
    (π : Lottery (F → C)) : Prop where
  probability_unique : ∀ (V : Lottery C → ℝ) (ρ : Lottery (F → C)),
    Representation R V ρ → ρ = π
  utility_unique : ∀ (V : Lottery C → ℝ) (ρ : Lottery (F → C)),
    Representation R V ρ → ∃ a b : ℝ, 0 < a ∧ ∀ p, V p = a * U p + b

open Classical in
def eventProbability {X : Type*} (π : Lottery X) (E : Set X) : ℝ :=
  π.weights.sum (fun s w => if s ∈ E then w else 0)

/-- **Discovering new consequences: reverse Bayesian updating.** For nonempty finite feasible-act
and consequence types, extend consequences along a proper embedding and identify the expanded
feasible-act labels with the old labels by an equivalence. Old states embed by composition, and
old lotteries extend by assigning zero mass to new consequences. Suppose every old nonnull state
remains nonnull after expansion. Weak order, Archimedean continuity, independence, monotonicity
and nontriviality for both preferences, together with invariant risk preferences and awareness
consistency, are equivalent to nonconstant affine expected-utility representations with all the
following refinements: normalized expanded utility extends old utility; each utility is unique up
to a positive affine transformation; each state distribution is unique and assigns mass one to its
nonnull states; and probability ratios between old nonnull states are preserved.

Source: E. Karni and M.-L. Vierø, "‘Reverse Bayesianism’: a choice-based theory of growing
awareness",
American Economic Review 103(7) (2013), 2790–2810, Section IV.A, Theorem 1 and equations (4)–(6),
with definitions and axioms from Sections II–III and the normalization in Appendix A.
https://doi.org/10.1257/aer.103.7.2790 -/
theorem_wanted reverse_bayesian_updating
    (F F' C C' : Type*) [Fintype F] [Fintype F'] [Fintype C] [Fintype C']
    [Nonempty F] [Nonempty F'] [Nonempty C] [Nonempty C']
    (e : F' ≃ F) (ι : C ↪ C') (hproper : ∃ c' : C', c' ∉ Set.range ι)
    (R : Act F C → Act F C → Prop) (R' : Act F' C' → Act F' C' → Prop)
    (hfeasible : liftState e ι '' feasibleStates R ⊆ feasibleStates R') :
    (PreferenceAxioms R ∧ PreferenceAxioms R' ∧
      invariantRiskPreferences ι R R' ∧ awarenessConsistency e ι R R') ↔
    ∃ (U : Lottery C → ℝ) (U' : Lottery C' → ℝ)
      (π : Lottery (F → C)) (π' : Lottery (F' → C')),
      Representation R U π ∧ Representation R' U' π' ∧
      (∀ p : Lottery C, U' (liftLottery ι p) = U p) ∧
      RepresentationUniqueness R U π ∧ RepresentationUniqueness R' U' π' ∧
      eventProbability π (feasibleStates R) = 1 ∧
      eventProbability π' (feasibleStates R') = 1 ∧
      ∀ s ∈ feasibleStates R, ∀ t ∈ feasibleStates R,
        π.weights s / π.weights t =
          π'.weights (liftState e ι s) / π'.weights (liftState e ι t)

end WantedExt.Economics.ReverseBayesianUpdatingWanted
