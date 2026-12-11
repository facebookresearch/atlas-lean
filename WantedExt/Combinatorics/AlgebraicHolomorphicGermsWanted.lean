/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.AtPoint

@[expose] public section

open Filter MathlibExt.SeveralComplexVariables Set
open scoped Topology

namespace Combinatorics.AlgebraicHolomorphicGerms

/-- **Algebraic holomorphic germs.** Identify one complex coordinate with `Fin 1 → ℂ` and use
`holomorphicGermsAt` at the point with coordinate $a$. A germ $f$ is algebraic if a nonzero
$P\in\mathbb C[z,y]$, written as a polynomial in $y$ with coefficients in $\mathbb C[z]$,
vanishes on its graph near $a$: some analytic representative $F$ of $f$ satisfies
$P(z,F(z))=0$ on a neighbourhood of $a$. Its degree is the least outer degree of such a nonzero
polynomial; `none` records that a germ has no algebraic degree.

For a formal series $A\in\mathbb C[[z]]$, the formal predicate instead asks for a nonzero $P$
with $P(z,A)=0$ in the formal series ring, substituting its indeterminate for $z$. No convergence
requirement is part of this predicate. For a nonzero relation $P$ and an open simply connected
set $U\subseteq\mathbb C$, a branch on $U$ is a specified single-valued holomorphic function
$F$ satisfying $P(z,F(z))=0$ for every $z\in U$. Its values off $U$ are unconstrained.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press
(2009), §VII.7, Definition VII.6, Eq. (76) and Note VII.32 (p. 494), and §VII.7.1, the branch
convention after Eq. (78) (p. 495). [Authors' book page](https://ac.cs.princeton.edu/). -/
public def_wanted algebraicHolomorphicGerms :
    let G (a : ℂ) := ↥(holomorphicGermsAt (fun _ : Fin 1 => a))
    let vanishesNear (a : ℂ) (f : G a) (P : Polynomial (Polynomial ℂ)) : Prop :=
      let point := fun _ : Fin 1 => a
      ∃ F : (Fin 1 → ℂ) → ℂ, AnalyticAt ℂ F point ∧
        (F : Germ (𝓝 point) ℂ) = (f : Germ (𝓝 point) ℂ) ∧
        ∀ᶠ z in 𝓝 point, P.eval₂ (Polynomial.evalRingHom (z 0)) (F z) = 0
    let degrees (a : ℂ) (f : G a) : Set ℕ :=
      {d | ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧ vanishesNear a f P ∧ P.natDegree = d}
    { spec : ((a : ℂ) → G a → Prop) × ((a : ℂ) → G a → Option ℕ) ×
        (PowerSeries ℂ → Prop) × (Polynomial (Polynomial ℂ) → Set ℂ → (ℂ → ℂ) → Prop) //
      let (isAlgebraic, degree, isFormalAlgebraic, isBranch) := spec
      (∀ a f, isAlgebraic a f ↔ ∃ P, P ≠ 0 ∧ vanishesNear a f P) ∧
      (∀ a f d, degree a f = some d ↔ IsLeast (degrees a f) d) ∧
      (∀ a f, degree a f = none ↔ ¬ isAlgebraic a f) ∧
      (∀ A, isFormalAlgebraic A ↔ ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧
        P.eval₂ (Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X) A = 0) ∧
      (∀ P U F, isBranch P U F ↔ P ≠ 0 ∧ IsOpen U ∧ IsSimplyConnected U ∧
        AnalyticOnNhd ℂ F U ∧ ∀ z ∈ U, P.eval₂ (Polynomial.evalRingHom z) (F z) = 0) }

end Combinatorics.AlgebraicHolomorphicGerms
