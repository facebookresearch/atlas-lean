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

/-- Nodewise interventional probabilities at fixed background conditions. -/
abbrev NodeKernel {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ) :=
  (i : Fin n) → FullState q → Fin (r i) → ℝ

/-- Uniform causal marginalization for one future node. -/
def effectNode {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (x : State q X)
    (i : Fin n) (a : Fin (r i)) : ℝ :=
  (Fintype.card (State q Xᶜ) : ℝ)⁻¹ * ∑ w, K i (intervention q X x w) a

/-- The product of separately marginalized node repertoires. -/
def effect {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (x : State q X) (y : State r Y) : ℝ :=
  ∏ i : Y, effectNode q r K X x i (y i)

/-- Bayes' rule for one observed node, with a uniform prior on the past slice. -/
def causeNode {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (i : Fin n)
    (a : Fin (r i)) (x : State q X) : ℝ :=
  (∑ w, K i (intervention q X x w) a) / (∑ z : FullState q, K i z a)

/-- The unnormalized product of single-node cause repertoires. -/
def causeWeight {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (y : State r Y) (x : State q X) : ℝ :=
  ∏ i : Y, causeNode q r K X i (y i) x

/-- The normalized product cause repertoire. -/
def cause {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (y : State r Y) (x : State q X) : ℝ :=
  causeWeight q r K X Y y x / ∑ z : State q X, causeWeight q r K X Y y z

/-- The unconstrained cause probability of each state of the past variables. -/
def unconstrainedCause {m : ℕ} (q : Fin m → ℕ) (X : Finset (Fin m)) : ℝ :=
  (Fintype.card (State q X) : ℝ)⁻¹

/-- The unconstrained effect repertoire, with all past inputs uniformly marginalized. -/
def unconstrainedEffect {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (Y : Finset (Fin n)) (y : State r Y) : ℝ :=
  ∏ i : Y, (Fintype.card (FullState q) : ℝ)⁻¹ * ∑ z : FullState q, K i z (y i)

/-- Effect information in bits. -/
def effectInformation {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (x : State q X) (y : State r Y) : ℝ :=
  Real.logb 2 (effect q r K X Y x y / unconstrainedEffect q r K Y y)

/-- Cause information in bits. -/
def causeInformation {m n : ℕ} (q : Fin m → ℕ) (r : Fin n → ℕ)
    (K : NodeKernel q r) (X : Finset (Fin m)) (Y : Finset (Fin n))
    (x : State q X) (y : State r Y) : ℝ :=
  Real.logb 2 (cause q r K X Y y x / unconstrainedCause q X)

/-- Two binary variables in each time slice. -/
abbrev binarySizes : Fin 2 → ℕ := fun _ => 2

/-- Both future nodes deterministically copy the first past node. -/
def copyKernel : NodeKernel binarySizes binarySizes :=
  fun _ z a => if a = z 0 then 1 else 0

/-- The all-on occurrence in the binary copy network. -/
def allOn (X : Finset (Fin 2)) : State binarySizes X := fun _ => 1

/-- **Cause and effect repertoires under causal marginalization.** The finite node state
spaces are nonempty (`hq`, `hr`). All parents belong to the past slice, and `hParents` says
that a node's interventional law depends only on those parents. At fixed background `U = u`,
the causal Markov condition and causal sufficiency are represented by the interventional
factorization `hFactorization`. `hTransition` restricts the observed states to a realization
of positive probability; occurrences are their restrictions to `X` and `Y`.

The effect repertoire uniformly averages over the complement of `X` separately for every
future node, then multiplies. The cause repertoire uses a uniform-prior Bayes distribution
for each observed node, then normalizes their product. Its normalization is positive for
every observed occurrence. Empty conditioning gives the unconstrained repertoires, and the
empty target has probability one. Both information quantities are the stated base-two log
ratios, vanish under empty conditioning, and are positive exactly when the constrained
probability exceeds its unconstrained value.

The binary copy network witnesses that the two information quantities can differ because
the effect construction discards correlations from common inputs. It also witnesses why
positive information is only a necessary condition for actual causation: a positive effect
can have zero loss under a permissible partition, and a positive single-node cause can
have a proper subset with the same information. Integration and exclusion are additional
requirements; this declaration does not define actual causal links.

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
        unconstrainedCause q X < cause q r K X Y y x)) ∧
    (effectInformation binarySizes binarySizes copyKernel {0} Finset.univ
        (allOn {0}) (allOn Finset.univ) ≠
      causeInformation binarySizes binarySizes copyKernel {0} Finset.univ
        (allOn {0}) (allOn Finset.univ)) ∧
    (0 < effectInformation binarySizes binarySizes copyKernel Finset.univ {0}
        (allOn Finset.univ) (allOn {0}) ∧
      effect binarySizes binarySizes copyKernel Finset.univ {0}
          (allOn Finset.univ) (allOn {0}) =
        effect binarySizes binarySizes copyKernel {0} {0} (allOn {0}) (allOn {0}) *
          effect binarySizes binarySizes copyKernel {1} ∅ (allOn {1}) (allOn ∅)) ∧
    (0 < causeInformation binarySizes binarySizes copyKernel Finset.univ {0}
        (allOn Finset.univ) (allOn {0}) ∧
      causeInformation binarySizes binarySizes copyKernel Finset.univ {0}
          (allOn Finset.univ) (allOn {0}) =
        causeInformation binarySizes binarySizes copyKernel {0} {0}
          (allOn {0}) (allOn {0}))

end WantedExt.Biology.CauseEffectRepertoiresWanted
