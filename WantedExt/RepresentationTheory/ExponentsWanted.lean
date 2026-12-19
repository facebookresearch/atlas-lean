/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.RootSystem.Base

@[expose] public section

namespace WantedExt.RepresentationTheory.ExponentsWanted

noncomputable def positiveRootHeightCount (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) (m : ℕ) : ℕ :=
  Nat.card {α : H.root // b.IsPos α ∧ b.height α = (m : ℤ)}

/-- **Exponents of a simple Lie algebra by root height.** Let `L` be a finite-dimensional
simple complex Lie algebra, `H` a Cartan subalgebra, and `b` a base of its associated root
system. Put `r_m = #{α ∈ Φ⁺ : height_b(α) = m}`, where `Φ⁺` consists of the roots positive
relative to `b`. The exponents form a multiset `E` of positive integers defined by
`m ∈ E ↔ r_m > r_{m+1}` and `E.count m = r_m - r_{m+1}` for every positive integer `m`.
The subtraction is in the natural numbers.

Source authors: T. Abe, M. Barakat, M. Cuntz, T. Hoge and H. Terao,
*The freeness of ideal subarrangements of Weyl arrangements*,
https://arxiv.org/pdf/1304.8033v4, §1, height distribution and its dual-partition formula,
pp. 1–2; Corollary 1.2, p. 2, for the full positive root system. -/
def_wanted exponents (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) :
    {E : Multiset ℕ+ // ∀ m : ℕ+,
      (m ∈ E ↔ positiveRootHeightCount L H b (m : ℕ) >
        positiveRootHeightCount L H b ((m : ℕ) + 1)) ∧
      E.count m = positiveRootHeightCount L H b (m : ℕ) -
        positiveRootHeightCount L H b ((m : ℕ) + 1)}

end WantedExt.RepresentationTheory.ExponentsWanted
