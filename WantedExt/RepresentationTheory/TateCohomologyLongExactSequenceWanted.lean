/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

open CategoryTheory

namespace WantedExt.RepresentationTheory.TateCohomologyLongExactSequenceWanted

universe u

/-- The long exact Tate cohomology sequence of a finite group.
For a short exact sequence `0 → A → B → C → 0` of representations of a finite group `G`,
the coefficient maps and connecting homomorphisms
`TateCohomology.δ hS n : tateCohomology C n ⟶ tateCohomology A (n + 1)` form an exact
sequence unbounded in both directions. The three conjuncts assert exactness at
`Ĥⁿ(G, B)`, `Ĥⁿ(G, C)`, and `Ĥⁿ⁺¹(G, A)` for every integer `n`, including `-1` and `0`.

The connecting homomorphisms are those of the short exact sequence of complete standard
complexes obtained using `tateComplexFunctor R G`. Mathlib constructs these complexes by
joining inhomogeneous chains and cochains with the norm map. Coefficients in a commutative
ring `R` generalize the classical statement for abelian groups, recovered by taking `R = ℤ`.

Sources: Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
version 2.3 (May 2020), Chapter I, §3, remark after Theorem (1.3.2), p. 27,
<https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>;
Sharifi, *Group and Galois Cohomology*, Theorem 1.6.6,
<https://www.math.ucla.edu/~sharifi/groupcoh.pdf>;
Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Chapter I, §0,
<https://www.jmilne.org/math/Books/ADTnot.pdf>. -/
public theorem_wanted longExactSequence
    (R G : Type u) [CommRing R] [Group G] [Fintype G]
    (S : ShortComplex (Rep R G)) (hS : S.ShortExact) :
    ∀ n : ℤ,
      ((S.map (tateComplexFunctor R G)).map
        (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n)).Exact ∧
      (ShortComplex.mk
        ((tateCohomologyFunctor n).map S.g)
        (TateCohomology.δ hS n)
        (TateCohomology.map_δ hS n)).Exact ∧
      (ShortComplex.mk
        (TateCohomology.δ hS n)
        ((tateCohomologyFunctor (n + 1)).map S.f)
        (TateCohomology.δ_map hS n)).Exact

end WantedExt.RepresentationTheory.TateCohomologyLongExactSequenceWanted
