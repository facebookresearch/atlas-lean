/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.ConditionalEntropy
public import MathlibExt.Complexity.AffineHash
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Algebra.Basic

@[expose] public section

set_option autoImplicit false

open MathlibExt.Complexity.AffineHash (Bits)
open Cslib.Probability.PMF (uniformOfFintype)

namespace InformationTheory
namespace UniversalHashing

open scoped BigOperators ENNReal

open Classical in
/-- The number of inputs `x'` with `f x' = f x`, counting `x` itself. -/
noncomputable def fiberSize {In Im : Type*} [Fintype In] (f : In → Im) (x : In) : ℕ :=
  (Finset.univ.filter fun x' => f x' = f x).card

/-- Another input gives the same function value and hash value. -/
def ambiguous {In Im S Out : Type*} (f : In → Im) (h : S → In → Out)
    (s : S) (x : In) : Prop :=
  ∃ x', x' ≠ x ∧ f x' = f x ∧ h s x' = h s x

open Classical in
/-- Non-isolation probability over the seed law `q`, with the input fixed. -/
noncomputable def ambiguityProbability {In Im S Out : Type*} [Fintype S]
    (f : In → Im) (h : S → In → Out) (q : PMF S) (x : In) : ℝ :=
  ∑ s with ambiguous f h s x, (q s).toReal

/-- Binary inner product, with its sum taken modulo two. -/
def innerProduct {n : ℕ} (x r : Bits n) : ZMod 2 :=
  ∑ j, x j * r j

/-- The first `i + 1` bits of the product in the field specified by `repr`. -/
def truncatedProduct {n : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (i : Fin n) (a x : Bits n) : Bits (i.val + 1) :=
  fun j => repr (repr.symm a * repr.symm x)
    (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)

/-- Samples `(x, i, a, r)` with `x`, `a` and `r` `n`-bit strings and `i ∈ {0, …, n - 1}`, the
index of the hash length `i + 1`. -/
abbrev FieldSample (n : ℕ) := Bits n × Fin n × Bits n × Bits n

/-- Observations `(y, i, a, z, r)` with `y` an `m`-bit string, `i ∈ {0, …, n - 1}`, `a` and `r`
`n`-bit strings and `z` an `(i + 1)`-bit string; the index `i` records the hash length. -/
abbrev FieldObservation (n m : ℕ) :=
  Bits m × (Σ i : Fin n, Bits n × Bits (i.val + 1) × Bits n)

/-- The observation `g(x,i,a,r) = (f(x),i,a,(ax)|_i,r)`, with length `i.val + 1`. -/
def fieldObservation {n m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m)
    (w : FieldSample n) : FieldObservation n m :=
  (f w.1, ⟨w.2.1, (w.2.2.1, truncatedProduct repr w.2.1 w.2.2.1 w.1, w.2.2.2)⟩)

/-- The joint law of `g(W)` and `P(W) = X ⊙ R`, the binary inner product of `X` and `R`, for
`W = (X, I, A, R)` uniform on samples, that is with `X`, `I`, `A` and `R` independent and
uniform. -/
noncomputable def fieldLaw {n m : ℕ} [NeZero n] {K : Type*}
    [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) :
    PMF (FieldObservation n m × ZMod 2) :=
  (uniformOfFintype (FieldSample n)).map fun w =>
    (fieldObservation repr f w, innerProduct w.1 w.2.2.2)

end UniversalHashing

open UniversalHashing
open scoped BigOperators ENNReal

open Classical in
/-- Universal hashing isolates preimages and bounds the remaining entropy, in bits.
For positive `n`, `repr` fixes a linear bit representation of a finite field of order
`2^n`; for the index `i`, the hash length is `ℓ = i + 1`, ranging from one through `n`. For
every input and length `ℓ` exceeding the base-two logarithm of its fiber size `N`, the field hash
fails to isolate that input with probability at most `2^(-(ℓ - log₂ N))`. The independent
uniform experiment with observation `g` and binary inner-product predicate `P` has
conditional entropy at most `(E log₂ N + 2) / n`.

Source: T. Holenstein, "Pseudorandom Generators from One-Way Functions: A Simple
Construction for Any Hardness", TCC 2006, Section 3.1, equation (1), and Section 4,
equations (4) and (5), Lemma 3 and its proof. -/
theorem_wanted universalHashingIsolationEntropy
    {n m : ℕ} [NeZero n] {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (repr : K ≃ₗ[ZMod 2] Bits n) (f : Bits n → Bits m) :
    (∀ (x : Bits n) (i : Fin n),
      Real.logb 2 (fiberSize f x) < (i.val + 1 : ℕ) →
        ambiguityProbability f (truncatedProduct repr i) (uniformOfFintype (Bits n)) x ≤
          (2 : ℝ) ^ (-((i.val + 1 : ℕ) - Real.logb 2 (fiberSize f x)))) ∧
    (finiteConditionalEntropy (fieldLaw repr f) ≤
      ((∑ x : Bits n, ((uniformOfFintype (Bits n)) x).toReal * Real.logb 2 (fiberSize f x)) + 2) /
        (n : ℝ))

end InformationTheory
