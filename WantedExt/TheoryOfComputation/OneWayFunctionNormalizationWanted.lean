/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

namespace Cslib.OneWayFunctionNormalizationWanted

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- If a one-way function family exists, there is a one-way function family whose output
length depends only on the input length through a polynomial-time computable function `m`.
Moreover, there is a length-preserving one-way function family. Both length equalities hold
for every input length and every input. Polynomial-time computability of `m : ℕ → ℕ` uses
the canonical binary encodings of natural numbers.

Sources: O. Goldreich, Computational Complexity: A Conceptual Perspective, Cambridge
University Press, 2008; O. Goldreich, Foundations of Cryptography, Volume 1: Basic Tools,
Cambridge University Press, 2001. -/
public theorem_wanted exists_normalized_and_length_preserving
    (f : (n : ℕ) → (Fin n → Bool) → List Bool) (hf : IsOneWayFunction f) :
    (∃ (g : (n : ℕ) → (Fin n → Bool) → List Bool) (m : ℕ → ℕ),
      IsOneWayFunction g ∧ IsPolyTime m ∧
        ∀ (n : ℕ) (x : Fin n → Bool), (g n x).length = m n) ∧
    (∃ g' : (n : ℕ) → (Fin n → Bool) → List Bool,
      IsOneWayFunction g' ∧ ∀ (n : ℕ) (x : Fin n → Bool), (g' n x).length = n)

end Cslib.OneWayFunctionNormalizationWanted
