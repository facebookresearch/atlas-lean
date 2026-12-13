/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! A bundled specification of the baseline history law and its observable functions. -/

@[expose] public section

noncomputable section

namespace WantedExt.Economics.BaselineFiniteMixtureDynamicDiscreteChoices

structure ModelData (X : Type*) (M T : ℕ) where
  weights : PMF (Fin M)
  initial : Fin M → PMF (Bool × X)
  choice : Fin M → X → PMF Bool
  transition : (t : Fin T) → (Fin t.val → Bool × X) → PMF X

def IsBaseline (X : Type*) (M T : ℕ) (q : ModelData X M T) : Prop :=
  0 < M ∧ 0 < T ∧
    (∀ m, 0 < (q.weights m).toReal) ∧
    (∀ t : Fin T, 0 < t.val → ∀ past x, 0 < (q.transition t past x).toReal) ∧
    ∃ K : (Bool × X) → PMF X,
      ∀ (t : Fin T) (ht : 0 < t.val) (past : Fin t.val → Bool × X),
        q.transition t past = K (past ⟨t.val - 1, Nat.sub_lt ht (by decide)⟩)

def transitionFactor (X : Type*) (M T : ℕ) (q : ModelData X M T)
    (h : Fin T → Bool × X) (t : Fin T) : ℝ :=
  if t.val = 0 then 1 else
    (q.transition t (fun s => h ⟨s.val, lt_trans s.isLt t.isLt⟩) (h t).2).toReal

def choiceFactor (X : Type*) (M T : ℕ) (q : ModelData X M T)
    (m : Fin M) (h : Fin T → Bool × X) (t : Fin T) : ℝ :=
  if t.val = 0 then 1 else (q.choice m (h t).2 (h t).1).toReal

def choiceMixture (X : Type*) (M T : ℕ) (hT : 0 < T)
    (q : ModelData X M T) (h : Fin T → Bool × X) : ℝ :=
  ∑ m, (q.weights m).toReal * (q.initial m (h ⟨0, hT⟩)).toReal *
    ∏ t, choiceFactor X M T q m h t

def truncateModel (X : Type*) (M T S : ℕ) (hST : S ≤ T)
    (q : ModelData X M T) : ModelData X M S where
  weights := q.weights
  initial := q.initial
  choice := q.choice
  transition t past := q.transition ⟨t.val, lt_of_lt_of_le t.isLt hST⟩ past

def appendHistory (X : Type*) (T S : ℕ) (hST : S ≤ T)
    (past : Fin S → Bool × X) (tail : Fin (T - S) → Bool × X) :
    Fin T → Bool × X :=
  fun t => Fin.addCases past tail (Fin.cast (Nat.add_sub_of_le hST).symm t)

structure BaselineFiniteMixtureModel (X : Type*) (M : ℕ) where
  models : (T : ℕ) → Set (ModelData X M T)
  models_iff : ∀ T q, q ∈ models T ↔ IsBaseline X M T q
  historyProbability : (T : ℕ) → 0 < T → ModelData X M T → (Fin T → Bool × X) → ℝ
  historyProbability_eq : ∀ T hT q h,
    historyProbability T hT q h =
      ∑ m, (q.weights m).toReal * (q.initial m (h ⟨0, hT⟩)).toReal *
        ∏ t, transitionFactor X M T q h t * choiceFactor X M T q m h t
  adjustedProbability : (T : ℕ) → 0 < T → ModelData X M T → (Fin T → Bool × X) → ℝ
  adjustedProbability_eq : ∀ T hT q h,
    adjustedProbability T hT q h =
      historyProbability T hT q h / ∏ t, transitionFactor X M T q h t
  adjustedProbability_eq_choiceMixture : ∀ T hT q, q ∈ models T → ∀ h,
    adjustedProbability T hT q h = choiceMixture X M T hT q h
  adjustedProbability_zero : ∀ T hT q h, historyProbability T hT q h = 0 →
    adjustedProbability T hT q h = 0
  prefix_marginal : ∀ T S hS hST q, q ∈ models T → ∀ h,
    historyProbability S hS (truncateModel X M T S hST q) h =
      ∑' tail, historyProbability T (lt_of_lt_of_le hS hST) q
        (appendHistory X T S hST h tail)
  transition_observable : ∀ T q, q ∈ models T → ∀ (t : Fin T) (ht : 0 < t.val) past x,
    0 < historyProbability t.val ht
      (truncateModel X M T t.val (Nat.le_of_lt t.isLt) q) past →
    (q.transition t past x).toReal =
      (∑ a : Bool, historyProbability (t.val + 1) (Nat.succ_pos t.val)
        (truncateModel X M T (t.val + 1) (Nat.succ_le_of_lt t.isLt) q)
        (Fin.snoc past (a, x))) /
      historyProbability t.val ht
        (truncateModel X M T t.val (Nat.le_of_lt t.isLt) q) past
  lambdaStar : (T : ℕ) → ModelData X M T → Fin M → X → ℝ
  lambdaStar_eq : ∀ T q m x, lambdaStar T q m x = (q.initial m (true, x)).toReal
  lambda : (T : ℕ) → ModelData X M T → Fin M → X → ℝ
  lambda_eq : ∀ T q m x, lambda T q m x = (q.choice m x true).toReal
  V : (T : ℕ) → ModelData X M T → Matrix (Fin M) (Fin M) ℝ
  V_eq : ∀ T q, V T q = Matrix.diagonal (fun m => (q.weights m).toReal)
  D : (T : ℕ) → ModelData X M T → X → Matrix (Fin M) (Fin M) ℝ
  D_eq : ∀ T q k, D T q k = Matrix.diagonal (fun m => lambdaStar T q m k)
  L : (T : ℕ) → ModelData X M T → (Fin (M - 1) → X) →
    Matrix (Fin M) (Option (Fin (M - 1))) ℝ
  L_eq : ∀ T q ξ m j, L T q ξ m j = match j with
    | none => 1
    | some i => lambda T q m (ξ i)
  FStarTriple : ModelData X M 3 → X → X → X → ℝ
  FStarTriple_eq : ∀ q k x y, FStarTriple q k x y =
    ∑ m, (q.weights m).toReal * lambdaStar 3 q m k * lambda 3 q m x * lambda 3 q m y
  FStarTriple_observable : ∀ q, q ∈ models 3 → ∀ k x y,
    FStarTriple q k x y = adjustedProbability 3 (by decide) q ![(true, k), (true, x), (true, y)]
  FPair : ModelData X M 3 → X → X → ℝ
  FPair_eq : ∀ q x y, FPair q x y =
    ∑ m, (q.weights m).toReal * lambda 3 q m x * lambda 3 q m y
  FPair_marginal : ∀ q, q ∈ models 3 → ∀ x y,
    FPair q x y = ∑' o : Bool × X,
      adjustedProbability 3 (by decide) q ![o, (true, x), (true, y)]
  FStarPair : ModelData X M 3 → X → X → ℝ
  FStarPair_eq : ∀ q k x, FStarPair q k x =
    ∑ m, (q.weights m).toReal * lambdaStar 3 q m k * lambda 3 q m x
  FStarPair_truncated : ∀ q, q ∈ models 3 → ∀ k x,
    FStarPair q k x = adjustedProbability 2 (by decide)
      (truncateModel X M 3 2 (by decide) q) ![(true, k), (true, x)]
  FStarPair_marginal : ∀ q, q ∈ models 3 → ∀ k x y,
    FStarPair q k x = ∑ a : Bool,
      adjustedProbability 3 (by decide) q ![(true, k), (true, x), (a, y)]
  FStar : ModelData X M 3 → X → ℝ
  FStar_eq : ∀ q k, FStar q k = ∑ m, (q.weights m).toReal * lambdaStar 3 q m k
  FStar_truncated : ∀ q, q ∈ models 3 → ∀ k,
    FStar q k = adjustedProbability 1 (by decide)
      (truncateModel X M 3 1 (by decide) q) ![(true, k)]
  FStar_marginal : ∀ q, q ∈ models 3 → ∀ k x y,
    FStar q k = ∑ a : Bool, ∑ b : Bool,
      adjustedProbability 3 (by decide) q ![(true, k), (a, x), (b, y)]
  F : ModelData X M 3 → X → ℝ
  F_eq : ∀ q x, F q x = ∑ m, (q.weights m).toReal * lambda 3 q m x
  F_truncated_marginal : ∀ q, q ∈ models 3 → ∀ x,
    F q x = ∑' o : Bool × X, adjustedProbability 2 (by decide)
      (truncateModel X M 3 2 (by decide) q) ![o, (true, x)]
  F_marginal : ∀ q, q ∈ models 3 → ∀ x y,
    F q x = ∑' o : Bool × X, ∑ a : Bool,
      adjustedProbability 3 (by decide) q ![o, (true, x), (a, y)]
  observableMatrix : ModelData X M 3 → (Fin (M - 1) → X) →
    Matrix (Option (Fin (M - 1))) (Option (Fin (M - 1))) ℝ
  observableMatrix_eq : ∀ q ξ i j, observableMatrix q ξ i j = match i, j with
    | none, none => 1
    | none, some j => F q (ξ j)
    | some i, none => F q (ξ i)
    | some i, some j => FPair q (ξ i) (ξ j)
  initialObservableMatrix : ModelData X M 3 → (Fin (M - 1) → X) → X →
    Matrix (Option (Fin (M - 1))) (Option (Fin (M - 1))) ℝ
  initialObservableMatrix_eq : ∀ q ξ k i j, initialObservableMatrix q ξ k i j =
    match i, j with
    | none, none => FStar q k
    | none, some j => FStarPair q k (ξ j)
    | some i, none => FStarPair q k (ξ i)
    | some i, some j => FStarTriple q k (ξ i) (ξ j)
  ParametersIdentified : (T : ℕ) → 0 < T → ModelData X M T → Prop
  ParametersIdentified_iff : ∀ T hT q, ParametersIdentified T hT q ↔
    q ∈ models T ∧ ∀ q' : ModelData X M T, q' ∈ models T →
      (∀ h, historyProbability T hT q' h = historyProbability T hT q h) →
      ∃ σ : Equiv.Perm (Fin M), ∀ m,
        q'.weights m = q.weights (σ m) ∧
        q'.initial m = q.initial (σ m) ∧ q'.choice m = q.choice (σ m)

/-- **Baseline finite mixture model of dynamic discrete choices.** The bundle specifies
the baseline model class and its history law, adjusted law, parameter notation,
observable functions and matrices, and nonparametric identification predicate by the
equations in `BaselineFiniteMixtureModel`.

For every positive number `M` of types and positive period count `T`, the primitives are normalized
PMFs: positive mixing weights, initial joint laws on `Bool × X`, state-only type-specific choices,
and one strictly positive transition kernel shared by all types and all periods after the first,
depending only on the immediately preceding action-state pair. The discrete space `X` need not be
finite. Periods are zero-based, `true` means action `1`, and the period-zero factors are `1`,
including the empty-product convention for `T = 1`.

The history law is `Σₘ πₘ p*ᵐ(a₁,x₁) Πₜ₌₂ᵀ fₜ(xₜ | h<t) Pᵐ(aₜ | xₜ)`.
The adjusted law divides by the transition product; on baseline models it is
`Σₘ πₘ p*ᵐ(a₁,x₁) Πₜ₌₂ᵀ Pᵐ(aₜ | xₜ)`, and it is zero on histories of probability
zero. Prefix laws are marginals of the full observed law, and transitions are its
conditional state probabilities on positive-probability preceding histories.

Here `λ*ᵐₓ = p*ᵐ(1,x)`, `λᵐₓ = Pᵐ(1 | x)`, `V = diag(π)`, `Dₖ = diag(λ*ₖ)`, and
row `m` of `L` is `(1, λᵐξ₁, …, λᵐξ₍M₋₁₎)`. For three-period models,
`F*ₖₓᵧ = Σₘ πₘ λ*ᵐₖ λᵐₓ λᵐᵧ` is the adjusted all-ones history probability;
`Fₓᵧ = Σₘ πₘ λᵐₓ λᵐᵧ` sums the adjusted history law
over both initial actions and all initial states, with the two later actions fixed at one.
`F*ₖₓ = Σₘ πₘ λ*ᵐₖ λᵐₓ` and `F*ₖ = Σₘ πₘ λ*ᵐₖ` are adjusted
two- and one-period prefix probabilities. They are also action marginals of the
adjusted three-period law with omitted-period states fixed. `Fₓ = Σₘ πₘ λᵐₓ`
sums the adjusted two-period prefix over the initial observation; equivalently it
sums the adjusted triple over that observation and the last action at a fixed
last state. State sums use `tsum`; no summation over a fixed later state is implied.

The observable matrices have blocks `(1, Fξⱼ; Fξᵢ, Fξᵢξⱼ)` and
`(F*ₖ, F*ₖξⱼ; F*ₖξᵢ, F*ₖξᵢξⱼ)`, indexed by `none` and `some j` with
`j : Fin (M - 1)`. For baseline models this gives `M` indices. Identification means
that every baseline model with the same `M`, `T`, and observed history law has
the same `(weights, initial, choice)` under one common permutation of types.

Source: H. Kasahara and K. Shimotsu, "Nonparametric identification of finite mixture
models of dynamic discrete choices", Econometrica 77(1):135–175 (2009), Section 2,
the definition of nonparametric identification, Assumption 1, equations (8)–(17).
https://doi.org/10.3982/ECTA6763 -/
def_wanted baselineFiniteMixtureModel (X : Type*) (M : ℕ) :
    BaselineFiniteMixtureModel X M

end WantedExt.Economics.BaselineFiniteMixtureDynamicDiscreteChoices
