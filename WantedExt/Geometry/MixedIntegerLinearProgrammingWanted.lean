/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.MixedIntegerLinearProgramming

/-!
# Mixed-integer linear programs

The existing mixed-integer model is characterized by its underlying LP and selected integral
coordinates, including the ordinary and pure integer cases and the limitation of LP relaxation.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.MixedIntegerLinearProgrammingWanted

open MathlibExt.Geometry LinearProgrammingWanted.ConvexGeometry

/-- **Mixed-integer linear programs.** For an LP with `m` variables and `n` constraints, selecting
`I : Finset (Fin m)` requires precisely those coordinates to be real casts of integers; other
coordinates remain real. The objective to maximize is `p.relaxation.objective`, and `p.relaxation`
is the original LP, retaining its objective, matrix inequalities and nonnegativity constraints.
The case `I.Nonempty ∧ I ≠ Finset.univ` is genuinely mixed. Selecting no coordinates recovers the
LP, while selecting all coordinates requires an integer vector. Dropping integrality enlarges
the feasible region, but even a genuinely mixed program can have a nonempty LP relaxation and
no feasible assignment.

Sources: S. P. Bradley, A. C. Hax and T. L. Magnanti, *Applied Mathematical Programming*
(Addison-Wesley, 1977), chapter 9, opening formulation and §§9.5–9.6
(https://web.mit.edu/15.053/www/AMP-Chapter-09.pdf); MOSEK, *Modeling Cookbook*, version 3.4.0,
chapter 9, formulation (9.1) (https://docs.mosek.com/modeling-cookbook/mio.html). -/
theorem_wanted mixedIntegerLinearProgram_specification :
    (∀ (m n : ℕ) (lp : LinearProgram m n) (I : Finset (Fin m)),
      let p : MixedIntegerLinearProgram m n := ⟨lp, I⟩
      (∀ x : Fin m → ℝ,
        x ∈ p.feasible ↔
          x ∈ lp.feasible ∧ ∀ j ∈ I, ∃ z : ℤ, (z : ℝ) = x j) ∧
      p.relaxation = lp ∧
      p.feasible ⊆ lp.feasible ∧
      (I = ∅ → p.feasible = lp.feasible) ∧
      (I = Finset.univ → ∀ x : Fin m → ℝ,
        x ∈ p.feasible ↔ x ∈ lp.feasible ∧ ∃ z : Fin m → ℤ, ∀ j, (z j : ℝ) = x j)) ∧
    ∃ p : MixedIntegerLinearProgram 2 2,
      p.integralCoordinates.Nonempty ∧ p.integralCoordinates ≠ Finset.univ ∧
      p.relaxation.feasible.Nonempty ∧ ¬p.feasible.Nonempty

end MathlibExt.Geometry.MixedIntegerLinearProgrammingWanted
