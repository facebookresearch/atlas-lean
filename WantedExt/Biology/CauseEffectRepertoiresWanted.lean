/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators

/-! # Cause and effect repertoires under causal marginalization -/

@[expose] public noncomputable section

namespace WantedExt.Biology.CauseEffectRepertoiresWanted

open scoped BigOperators

/-- A sub-state on a set of finite-state variables. -/
abbrev State {n : ℕ} (q : Fin n → ℕ) (X : Finset (Fin n)) :=
  (i : X) → Fin (q i)

/-- A state of an entire time slice. -/
abbrev FullState {n : ℕ} (q : Fin n → ℕ) := (i : Fin n) → Fin (q i)

/-- The occurrence obtained by restricting a realised state to its variables. -/
def occurrence {n : ℕ} (q : Fin n → ℕ) (X : Finset (Fin n))
    (v : FullState q) : State q X := fun i => v i

/-- The full intervention combining an occurrence with a state of its complement. -/
def intervention {n : ℕ} (q : Fin n → ℕ) (X : Finset (Fin n))
    (x : State q X) (w : State q Xᶜ) : FullState q :=
  fun i => if h : i ∈ X then x ⟨i, h⟩ else w ⟨i, by simpa using h⟩

/-- A real-valued node kernel: for each node `i` of the next slice and each full state `z` of the
past slice, a number `K i z a` for each value `a` of node `i`. It stands for the interventional
probabilities `p_u(a | do(z))` of Albantakis et al. 2019, Eq. (1); the type does not require these
numbers to be nonnegative or to sum to one. -/
abbrev NodeKernel {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ) :=
  (i : Fin n) → FullState q → Fin (r i) → ℝ

/-- The effect repertoire of the occurrence `x` on one node `i` of the next slice (Albantakis et
al. 2019, Eq. (2)): the kernel's value `K i z a` at the value `a` of node `i`, averaged uniformly
over the states `w` of the past variables outside `X`, where `z` is the full past state equal to
`x` on `X` and to `w` outside `X`. -/
def effectNode {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (x : State q X)
    (i : Fin n) (a : Fin (r i)) : ℝ :=
  (Fintype.card (State q Xᶜ) : ℝ)⁻¹ * ∑ w, K i (intervention q X x w) a

/-- The effect repertoire of the occurrence `x` on the next-slice nodes `Y` (Albantakis et al. 2019,
Eq. (3)): its value at the state `y` of `Y` is the product, over the nodes `i` in `Y`, of the
single-node effect repertoires `effectNode q r K X x i (y i)` of `x` on node `i`, each taken at the
value `y i`. -/
def effect {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (x : State q X) (y : State r Y) : ℝ :=
  ∏ i : Y, effectNode q r K X x i (y i)

/-- Bayes' rule for one observed node, with a uniform prior on the past slice (the single-node
cause repertoire of Albantakis et al. 2019, Section 2.3). -/
def causeNode {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (i : Fin n)
    (a : Fin (r i)) (x : State q X) : ℝ :=
  (∑ w, K i (intervention q X x w) a) / (∑ z : FullState q, K i z a)

/-- The unnormalized product of single-node cause repertoires (the numerator of Albantakis et al.
2019, Eq. (4)). -/
def causeWeight {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (y : State r Y) (x : State q X) : ℝ :=
  ∏ i : Y, causeNode q r K X i (y i) x

/-- The cause repertoire of the state `y` of the next-slice nodes `Y` over the past variables `X`
(Albantakis et al. 2019, Eq. (4)): its value at the past state `x` of `X` is
`causeWeight q r K X Y y x` (the product, over the nodes `i` in `Y`, of the single-node cause
repertoires `causeNode q r K X i (y i) x`) divided by the sum of `causeWeight q r K X Y y z` over
all states `z` of `X`; when that sum is 0, the value is 0. -/
def cause {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (y : State r Y) (x : State q X) : ℝ :=
  causeWeight q r K X Y y x / ∑ z : State q X, causeWeight q r K X Y y z

/-- The unconstrained cause repertoire (Albantakis et al. 2019, Eq. (5)): the uniform probability
`1 / (q i₁ ⋯ q iₖ)` of each state of the past variables `X = {i₁, …, iₖ}`, the reciprocal of their
number of joint states. -/
def unconstrainedCause {m : ℕ} (q : Fin m → ℕ) (X : Finset (Fin m)) : ℝ :=
  (Fintype.card (State q X) : ℝ)⁻¹

/-- The unconstrained effect repertoire, with all past inputs uniformly marginalized (Albantakis
et al. 2019, Eq. (6)). -/
def unconstrainedEffect {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (Y : Finset (Fin n)) (y : State r Y) : ℝ :=
  ∏ i : Y, (Fintype.card (FullState q) : ℝ)⁻¹ * ∑ z : FullState q, K i z (y i)

/-- The effect information of the occurrence `x` about `y`, in bits (Albantakis et al. 2019,
Eq. (11)): `log₂` of the effect repertoire of `y` given `x` divided by the unconstrained effect
repertoire of `y`. -/
def effectInformation {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (x : State q X) (y : State r Y) : ℝ :=
  Real.logb 2 (effect q r K X Y x y / unconstrainedEffect q r K Y y)

/-- The cause information of the occurrence `y` about `x`, in bits (Albantakis et al. 2019,
Eq. (12)): `log₂` of the cause repertoire of `x` given `y` divided by the unconstrained cause
repertoire of `x`. -/
def causeInformation {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (x : State q X) (y : State r Y) : ℝ :=
  Real.logb 2 (cause q r K X Y y x / unconstrainedCause q X)

/-- **Cause and effect repertoires under causal marginalization.** The finite node state
spaces are nonempty (`hq`, `hr`). All parents belong to the past slice, and `hParents` says
that a node's interventional law depends only on those parents. At fixed background `U = u`,
the causal Markov condition and causal sufficiency are represented by the interventional
factorization `hFactorization`. `hTransition` restricts the observed states to a realization
of positive probability; occurrences are their restrictions to `X` and `Y`. The kernel is
nonnegative (`hNonneg`) and sums to one over each node's values (`hNormalized`).

The effect repertoire uniformly averages over the complement of `X` separately for every
future node, then multiplies. The cause repertoire uses a uniform-prior Bayes distribution
for each observed node, then normalizes their product. Its normalization is positive for
every observed occurrence. Empty conditioning gives the unconstrained repertoires, and the
empty target has probability one. Both information quantities are the stated base-two log
ratios and vanish under empty conditioning; for the observed occurrences they are positive
exactly when the constrained probability exceeds its unconstrained value.

Source: L. Albantakis, W. Marshall, E. Hoel and G. Tononi, "What Caused What? A Quantitative
Account of Actual Causation Using Dynamical Causal Networks", Entropy 21 (2019), 459,
Sections 2.1–2.4, Eqs. 1–6, 11–12, https://doi.org/10.3390/e21050459. -/
theorem_wanted causeEffectRepertoires
    (m n : ℕ) (q : Fin m → ℕ) (r : Fin n → ℕ)
    (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (parents : Fin n → Finset (Fin m)) (K : NodeKernel q r)
    (hParents : ∀ i z z', (∀ j ∈ parents i, z j = z' j) → K i z = K i z')
    (hNonneg : ∀ i z a, 0 ≤ K i z a)
    (hNormalized : ∀ i z, ∑ a, K i z a = 1)
    (p : FullState q → FullState r → ℝ)
    (hFactorization : ∀ z v, p z v = ∏ i, K i z (v i))
    (vPast : FullState q) (vFuture : FullState r)
    (hTransition : 0 < p vPast vFuture) :
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)) (x : State q X),
      let y := occurrence r Y vFuture
      effect q r K X Y x y =
        ∏ i : Y, (Fintype.card (State q Xᶜ) : ℝ)⁻¹ *
          ∑ w, K i (intervention q X x w) (y i)) ∧
    (∀ (X : Finset (Fin m)) (x : State q X) (i : Fin n),
      effect q r K X {i} x (occurrence r {i} vFuture) =
        effectNode q r K X x i (vFuture i) ∧
      cause q r K X {i} (occurrence r {i} vFuture) x =
        (∑ w, K i (intervention q X x w) (vFuture i)) /
          (∑ z : FullState q, K i z (vFuture i))) ∧
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)),
      let y := occurrence r Y vFuture
      0 < ∑ x : State q X, causeWeight q r K X Y y x) ∧
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)) (x : State q X),
      let y := occurrence r Y vFuture
      cause q r K X Y y x =
        (∏ i : Y, causeNode q r K X i (y i) x) /
          (∑ z : State q X, ∏ i : Y, causeNode q r K X i (y i) z) ∧
      0 ≤ effect q r K X Y x y ∧ 0 ≤ cause q r K X Y y x) ∧
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)) (x : State q X),
      (∑ y : State r Y, effect q r K X Y x y) = 1 ∧
      (∑ z : State q X, cause q r K X Y (occurrence r Y vFuture) z) = 1) ∧
    (∀ (X : Finset (Fin m)) (x : State q X),
      cause q r K X ∅ (occurrence r ∅ vFuture) x = unconstrainedCause q X ∧
      effect q r K X ∅ x (occurrence r ∅ vFuture) = 1 ∧
      causeInformation q r K X ∅ x (occurrence r ∅ vFuture) = 0) ∧
    (∀ (Y : Finset (Fin n)),
      let y := occurrence r Y vFuture
      effect q r K ∅ Y (occurrence q ∅ vPast) y = unconstrainedEffect q r K Y y ∧
      cause q r K ∅ Y y (occurrence q ∅ vPast) = 1 ∧
      effectInformation q r K ∅ Y (occurrence q ∅ vPast) y = 0) ∧
    (∀ (X : Finset (Fin m)) (Y : Finset (Fin n)),
      let x := occurrence q X vPast
      let y := occurrence r Y vFuture
      (0 < effectInformation q r K X Y x y ↔
        unconstrainedEffect q r K Y y < effect q r K X Y x y) ∧
      (0 < causeInformation q r K X Y x y ↔
        unconstrainedCause q X < cause q r K X Y y x))

end WantedExt.Biology.CauseEffectRepertoiresWanted
