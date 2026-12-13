/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.LinearAlgebra.Matrix.DetDerivative
public import MathlibExt.LinearAlgebra.Matrix.TracePowClosedWalks
public import WantedExt.Combinatorics.WalkLengthGeneratingFunctionsWanted

/-!
# Rooted circuit generating function
-/

@[expose] public section

namespace WantedExt.Combinatorics.RootedCircuitGeneratingFunctionWanted

open scoped BigOperators

/-- **Rooted circuit generating function.** Let $R$ be a commutative ring, $k$ a natural
number, and $G$ an arbitrary weighted adjacency matrix on $V = \{0, …, k-1\}$; loops are
permitted and absent edges have weight zero. Let $F_{ij}(z)$ sum the product weights of all
ordered walks from $i$ to $j$ by length, including length zero, and put
$C_G(z) = \operatorname{tr}(F(z)) - k$ and $D(z) = \det(I-zG)$.
Then $D(0)=1$ and $C_G(0)=0$, and for every $n \ge 1$ the coefficient of $z^n$ in $C_G$
is $\sum_{f : \operatorname{Fin}(n) \to V} \prod_{j : \operatorname{Fin}(n)}
G_{f(j),f(j+1)}$, with $j+1$ read modulo $n$. Thus circuits have a chosen starting vertex
and ordered steps, rotations are not identified, and each contributes its product of edge
weights. As formal power series,
$C_G(z)=\operatorname{tr}((I-zG)^{-1})-k=-zD'(z)D(z)^{-1}$,
where $D'$ is the formal derivative and $D^{-1}$ is the formal inverse with unit constant
coefficient, expressed by `PowerSeries.invOfUnit D 1`.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition,
Cambridge University Press, 2009, §V.5.1, rooted circuit convention, printed p. 336,
and Proposition V.6(ii), equations (81)–(83), printed pp. 337–338. -/
theorem_wanted rootedCircuitGeneratingFunction {k : ℕ} {R : Type*} [CommRing R]
    (G : Matrix (Fin k) (Fin k) R) :
    let C := Matrix.trace (MetaMathlibExt.walkGenMatrix G) - PowerSeries.C (k : R)
    let D := Matrix.det (MetaMathlibExt.walkGenDenominator G)
    PowerSeries.constantCoeff D = 1 ∧
    PowerSeries.constantCoeff C = 0 ∧
    (∀ n : ℕ, PowerSeries.coeff (n + 1) C =
      ∑ f : Fin (n + 1) → Fin k, ∏ j : Fin (n + 1), G (f j) (f (j + 1))) ∧
    C = Matrix.trace ((MetaMathlibExt.walkGenDenominator G)⁻¹) - PowerSeries.C (k : R) ∧
    C = -(PowerSeries.X : PowerSeries R) * PowerSeries.derivative D *
      PowerSeries.invOfUnit D 1

end WantedExt.Combinatorics.RootedCircuitGeneratingFunctionWanted
