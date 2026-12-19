/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace WantedExt.Geometry.IncidencePairsPointsLinesWanted

/-- **Incidence pairs of points and lines.** Let $P$ be a finite set of points in the real plane
and $L$ a finite set of lines in that plane, each line an affine subspace with one-dimensional
direction. The incidence set $I(P, L)$ consists of the ordered pairs $(p, \ell) \in P \times L$
for which the line $\ell$ passes through the point $p$, and the number of incidences is the
cardinality $|I(P, L)|$: the value is the pair $(I, n)$ with
$(p, \ell) \in I \iff p \in P \land \ell \in L \land p \in \ell$ for every point $p$ and line
$\ell$, and $n = |I|$.

Source: Zeev Dvir, *Incidence Theorems and Their Applications*, overview of Chapter 2, p. 5, and
§2.1, p. 9, definition before Theorem 2.1.1, https://arxiv.org/pdf/1208.5073v2#page=6. -/
public def_wanted incidence_pairs
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    { data : Finset (EuclideanSpace ℝ (Fin 2) × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) × ℕ //
      (∀ (p : EuclideanSpace ℝ (Fin 2)) (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        (p, ℓ) ∈ data.1 ↔ p ∈ P ∧ ℓ ∈ L ∧ p ∈ ℓ) ∧
      data.2 = data.1.card }

end WantedExt.Geometry.IncidencePairsPointsLinesWanted
