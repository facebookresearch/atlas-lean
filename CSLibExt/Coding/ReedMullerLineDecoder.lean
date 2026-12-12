/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Line decoder for Reed–Muller codes

The line interpolant of a received word along the line through $x$ with direction $v$, through
the nodes $\nu_0, \dots, \nu_d$, and the line decoder that outputs its value at $0$.

## References

* S. Yekhanin, *Locally Decodable Codes*, Foundations and Trends in Theoretical Computer Science
  6(3), 2012, Section 2.2.1, Proposition 2.4 and its proof.
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller

/-- **Line interpolant of a received word.** The polynomial defined by
$h(T) = \sum_{i=0}^{d} w(x + \nu_i v) L_i(T)$, where
$L_i(T) = \prod_{j \ne i} (\nu_i - \nu_j)^{-1}(T - \nu_j)$ and the product runs over
$j \in \{0, \dots, d\} \setminus \{i\}$. Field inverses use the convention $0^{-1} = 0$,
so this formula is defined even when nodes repeat. Only when `ν` is injective is this
asserted to be the unique polynomial of degree at most `d` matching all queried values
`w (x + ν i • v)` at the nodes `ν i`. -/
noncomputable def lineInterpolant {F : Type*} [Field F] {m d : ℕ}
    (ν : Fin (d + 1) → F) (w : (Fin m → F) → F) (x v : Fin m → F) :
    Polynomial F :=
  Lagrange.interpolate Finset.univ ν (fun i ↦ w (x + ν i • v))

/-- **Line decoder for Reed–Muller codes.** The value at `0` of `lineInterpolant ν w x v`. -/
noncomputable def lineDecode {F : Type*} [Field F] {m d : ℕ}
    (ν : Fin (d + 1) → F) (w : (Fin m → F) → F) (x v : Fin m → F) : F :=
  (lineInterpolant ν w x v).eval 0

end Cslib.CodingTheory.ReedMuller
