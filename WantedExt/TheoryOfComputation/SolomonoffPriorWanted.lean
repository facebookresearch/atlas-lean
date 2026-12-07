/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace Cslib.SolomonoffPriorWanted

open Filter MeasureTheory

/-- Internal step, binary read with two successor states, output symbol with successor state,
or halt. The natural-number state encodes the work tapes and finite control. -/
abbrev Instruction (X : Type) := Option (ℕ ⊕ ((ℕ × ℕ) ⊕ (X × ℕ)))

/-- An effective transition model of a monotone Turing machine: its binary input can only be
consumed, and its output can only be appended. Recognizability of the total transition graph
ensures that the transition function is Turing computable. -/
structure MonotoneMachine (X : Type) [Primcodable X] where
  initial : ℕ
  step : ℕ → Instruction X
  effective : Cslib.Decidability.TM2Recognizable
    (fun z : ℕ × Instruction X ↦ step z.1 = z.2)

/-- A finite-input computation blocks when it requests an unavailable bit. -/
def advance {X : Type} [Primcodable X] (T : MonotoneMachine X)
    (c : ℕ × List Bool × List X) : ℕ × List Bool × List X :=
  match T.step c.1 with
  | none => c
  | some (.inl s) => (s, c.2.1, c.2.2)
  | some (.inr (.inl (s₀, s₁))) =>
    match c.2.1 with
    | [] => c
    | b :: p => (if b then s₁ else s₀, p, c.2.2)
  | some (.inr (.inr (a, s))) => (s, c.2.1, c.2.2 ++ [a])

/-- The machine writes a string beginning with `x` using only the finite input `p`.
No halting requirement is imposed. -/
def Produces {X : Type} [Primcodable X] (T : MonotoneMachine X)
    (p : List Bool) (x : List X) : Prop :=
  ∃ t : ℕ, x.IsPrefix ((advance T)^[t] (T.initial, p, [])).2.2

/-- The first `n` symbols of an infinite string. -/
def streamPrefix {X : Type} (ω : ℕ → X) (n : ℕ) : List X :=
  List.ofFn fun i : Fin n ↦ ω i

/-- A finite output prefix is witnessed after reading finitely many bits of an infinite input. -/
def Emits {X : Type} [Primcodable X] (T : MonotoneMachine X)
    (ω : ℕ → Bool) (x : List X) : Prop :=
  ∃ n : ℕ, Produces T (streamPrefix ω n) x

/-- Universality by a fixed input prefix, with equality of all finite output prefixes.
This includes simulations on infinite inputs through `Emits`. -/
def IsUniversal {X : Type} [Primcodable X] (U : MonotoneMachine X) : Prop :=
  ∀ T : MonotoneMachine X, ∃ q : List Bool,
    ∀ (p : List Bool) (x : List X), Produces U (q ++ p) x ↔ Produces T p x

/-- Minimal successful programs; proper successful prefixes are excluded. -/
def minimalPrograms {X : Type} [Primcodable X] (U : MonotoneMachine X)
    (x : List X) : Set (List Bool) :=
  {p | Produces U p x ∧ ∀ q : List Bool, q.IsPrefix p → q ≠ p → ¬Produces U q x}

/-- Independent uniformly distributed binary input bits. -/
noncomputable def binaryMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩

/-- Solomonoff's prior for the reference machine `U`. -/
noncomputable def solomonoffPrior {X : Type} [Primcodable X] (U : MonotoneMachine X)
    (x : List X) : ℝ :=
  binaryMeasure.real {ω | Emits U ω x}

/-- Infinite output means that output prefixes of every length are written. -/
def InfiniteOutput {X : Type} [Primcodable X] (U : MonotoneMachine X)
    (ω : ℕ → Bool) : Prop :=
  ∀ n : ℕ, ∃ x : List X, x.length = n ∧ Emits U ω x

/-- The unnormalised measure mixture keeps only infinite-output contributions. -/
noncomputable def measureMixture {X : Type} [Primcodable X] (U : MonotoneMachine X)
    (x : List X) : ℝ :=
  binaryMeasure.real {ω | Emits U ω x ∧ InfiniteOutput U ω}

/-- A semimeasure on finite strings over a finite alphabet. -/
def IsSemimeasure {X : Type} [Fintype X] (ν : List X → ℝ) : Prop :=
  (∀ x, 0 ≤ ν x ∧ ν x ≤ 1) ∧ ν [] ≤ 1 ∧ ∀ x, (∑ a : X, ν (x ++ [a])) ≤ ν x

/-- A normalised measure on finite-string cylinders. -/
def IsStringMeasure {X : Type} [Fintype X] (ν : List X → ℝ) : Prop :=
  (∀ x, 0 ≤ ν x ∧ ν x ≤ 1) ∧ ν [] = 1 ∧ ∀ x, (∑ a : X, ν (x ++ [a])) = ν x

/-- Conditional mass of the continuation `y` after `x`. -/
noncomputable def conditional {X : Type} (ν : List X → ℝ) (x y : List X) : ℝ :=
  ν (x ++ y) / ν x

/-- Natural-number encoding of the strict rational lower cut. Positive-denominator integer
pairs represent all rationals, avoiding any assumption that real comparisons are decidable. -/
def lowerCut {X : Type} [Primcodable X] (f : List X → ℝ) (n : ℕ) : Prop :=
  ∃ (x : List X) (z : ℤ) (d : ℕ),
    Encodable.decode₂ (List X × (ℤ × ℕ)) n = some (x, z, d) ∧
      0 < d ∧ (mkRat z d : ℚ) < f x

/-- Sigma computability is the Sigma classification of the strict rational lower cut. -/
def IsSigmaComputable {X : Type} [Primcodable X] (n : ℕ) (f : List X → ℝ) : Prop :=
  Cslib.Decidability.IsSigma n (lowerCut f)

/-- Pi computability is the Pi classification of the strict rational lower cut. -/
def IsPiComputable {X : Type} [Primcodable X] (n : ℕ) (f : List X → ℝ) : Prop :=
  Cslib.Decidability.IsPi n (lowerCut f)

/-- Delta computability is the Delta classification of the strict rational lower cut. -/
def IsDeltaComputable {X : Type} [Primcodable X] (n : ℕ) (f : List X → ℝ) : Prop :=
  Cslib.Decidability.IsDelta n (lowerCut f)

/-- Lower semicomputability is Sigma-one computability. -/
def IsLowerSemicomputable {X : Type} [Primcodable X] (f : List X → ℝ) : Prop :=
  IsSigmaComputable 1 f

/-- Limit computability is Delta-two computability, in the source's lower-cut convention. -/
def IsLimitComputable {X : Type} [Primcodable X] (f : List X → ℝ) : Prop :=
  IsDeltaComputable 2 f

/-- **Solomonoff's prior and the measure mixture.** For a universal effective monotone
machine, the prior is the probability of an output prefix and the sum of the weights of
minimal programs. It is a positive lower semicomputable semimeasure, but neither a measure
nor computable in the source's sense: its strict rational lower cut is not in Delta-one.
The measure mixture is the limit of masses of longer extensions and retains exactly the
infinite-output contributions. Both conditional masses
are ratios with positive denominators. The finite alphabet has at least two symbols, as
required by the source's constructions using distinct symbols `0` and `1`; `Primcodable`
fixes an effective encoding of this finite alphabet. The mixture is not normalised.

Source: J. Leike and M. Hutter, "On the computability of Solomonoff induction and
knowledge-seeking", ALT 2015, LNCS 9355, pp. 364–378, doi:10.1007/978-3-319-24486-0_24;
arXiv:1507.04124v1, Section 2.2, Definition 1, Section 3, Eq. (2), and Theorem 4's proof. -/
theorem_wanted solomonoff_prior_and_measure_mixture :
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Primcodable X],
    2 ≤ Fintype.card X → ∀ U : MonotoneMachine X, IsUniversal U →
      (∀ (p q : List Bool) (x : List X), p.IsPrefix q →
        Produces U p x → Produces U q x) ∧
      (∀ x : List X, MeasurableSet {ω | Emits U ω x} ∧
        InformationTheory.IsPrefixFree (minimalPrograms U x) ∧
        Summable (fun p : minimalPrograms U x ↦ ((2 : ℝ) ^ p.val.length)⁻¹) ∧
        solomonoffPrior U x =
          ∑' p : minimalPrograms U x, ((2 : ℝ) ^ p.val.length)⁻¹) ∧
      IsSemimeasure (solomonoffPrior U) ∧ ¬IsStringMeasure (solomonoffPrior U) ∧
      (∀ x : List X, 0 < solomonoffPrior U x ∧ 0 < measureMixture U x) ∧
      (∀ x : List X, MeasurableSet {ω | Emits U ω x ∧ InfiniteOutput U ω} ∧
        Tendsto (fun n : ℕ ↦ ∑ y : Fin n → X, solomonoffPrior U (x ++ List.ofFn y))
          atTop (nhds (measureMixture U x))) ∧
      (∀ x y : List X,
        conditional (solomonoffPrior U) x y = solomonoffPrior U (x ++ y) / solomonoffPrior U x ∧
        conditional (measureMixture U) x y = measureMixture U (x ++ y) / measureMixture U x) ∧
      IsLowerSemicomputable (solomonoffPrior U) ∧ ¬IsDeltaComputable 1 (solomonoffPrior U)

end Cslib.SolomonoffPriorWanted
