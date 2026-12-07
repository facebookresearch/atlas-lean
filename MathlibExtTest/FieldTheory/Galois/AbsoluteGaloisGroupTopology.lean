/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.AbsoluteGaloisGroupTopology

universe u

variable (K : Type u) [Field K]

-- Hausdorffness follows from total separatedness, for every field.
example : T2Space (Field.absoluteGaloisGroup K) := inferInstance

-- For a perfect field, compactness and Hausdorffness give local compactness.
example [PerfectField K] : LocallyCompactSpace (Field.absoluteGaloisGroup K) := inferInstance

-- Fields of characteristic zero are perfect, so their absolute Galois groups are compact.
example [CharZero K] : CompactSpace (Field.absoluteGaloisGroup K) := inferInstance

example : CompactSpace (Field.absoluteGaloisGroup ℚ) := inferInstance

-- The action evaluates the underlying automorphism of the algebraic closure.
example (σ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure K) :
    σ • x = AlgEquiv.toEquiv (R := K) σ x := rfl

-- The action respects the group law of the absolute Galois group.
example (σ τ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure K) :
    (σ * τ) • x = σ • τ • x := mul_smul σ τ x

-- The stabilizer, written as a set of automorphisms fixing `x`, is open.
example (x : AlgebraicClosure K) :
    IsOpen {σ : Field.absoluteGaloisGroup K | σ • x = x} :=
  Field.absoluteGaloisGroup.isOpen_stabilizer x

-- Elements of `K` are fixed by every element of the absolute Galois group.
example (σ : Field.absoluteGaloisGroup K) (a : K) :
    σ • (algebraMap K (AlgebraicClosure K) a) = algebraMap K (AlgebraicClosure K) a :=
  AlgEquiv.commutes (R := K) σ a
