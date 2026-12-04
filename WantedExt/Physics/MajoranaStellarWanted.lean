/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Majorana stellar representation of spin states -/

namespace WantedExt.Physics

/-- The zeros of `P` in the Riemann sphere, with multiplicity: the roots of the dehomogenized
polynomial `P(t, 1)` (the zeros `[t : 1]` with `t ∈ ℂ`), together with `n - deg` copies of the
point at infinity (modelled by `none`), where `deg` is the degree of `P(t, 1)`. -/
noncomputable def majoranaZeros (n : ℕ) (P : MvPolynomial (Fin 2) ℂ) : Multiset (Option ℂ) :=
  let p : Polynomial ℂ := P.eval₂ Polynomial.C ![Polynomial.X, 1]
  p.roots.map Option.some + Multiset.replicate (n - p.natDegree) (none : Option ℂ)

/-- The action of `SU(2)` on the Riemann sphere (modelled as `Option ℂ`) by Möbius
transformations: `g = !![a, b; c, d]` sends `w` to `(a * w + b) / (c * w + d)` and infinity to
`a / c`, with the value `none` when the denominator vanishes. This is the action by rotations
of the sphere through `SU(2) → SO(3)`. -/
noncomputable def su2Moebius (g : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    Option ℂ → Option ℂ :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  fun z =>
    match z with
    | none => if c = 0 then none else some (a / c)
    | some w => if c * w + d = 0 then none else some ((a * w + b) / (c * w + d))

/-- The action of `SU(2)` on homogeneous polynomials by `(g · P)(u, v) = P(g⁻¹(u, v))`: the
variables are substituted by the rows of `g⁻¹`. -/
noncomputable def su2ActOnPoly (g : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  let G : Matrix (Fin 2) (Fin 2) ℂ := ↑(g⁻¹)
  P.eval₂ MvPolynomial.C fun i => ∑ j, MvPolynomial.C (G i j) * MvPolynomial.X j

/-- For `n = 2 * j ≥ 1` (with `j` integral or half-integral, so `n` ranges over the positive
naturals), every pure spin-`j` state, realized as a nonzero homogeneous polynomial `P(u, v)` of
degree `n` in two complex variables, determines up to a nonzero scalar a unique unordered
collection of `n` points of the Riemann sphere counted with multiplicity (the zeros `[u : v]` of
`P`), and this correspondence intertwines the `SU(2)` action on states with rotations of the
sphere.

The Riemann sphere `ℂP¹` is modelled as `Option ℂ`, with `none` the point at infinity; the zeros
are `majoranaZeros`. `SU(2)` acts on states by `(g · P)(u, v) = P(g⁻¹(u, v))` (`su2ActOnPoly`)
and on the sphere by Möbius transformations (`su2Moebius`). Then:

1. the zeros of a nonzero homogeneous `P` of degree `n` form a multiset of cardinal `n`;
2. two such polynomials have the same zeros if and only if they differ by a nonzero scalar, so
   the zeros descend to a well-defined injective map `Φ` on projective classes;
3. every `n`-element multiset of sphere points arises this way, so `Φ` is a bijection;
4. the action preserves homogeneity and nonvanishing, and zeros intertwine the two actions.

Sources: E. Majorana, "Atomi orientati in campo magnetico variabile", Il Nuovo Cimento 9 (1932),
43–50, https://doi.org/10.1007/BF02960953; H. Bacry, "Orbits of the rotation group on spin
states", Journal of Mathematical Physics 15 (1974), 1686–1688,
https://doi.org/10.1063/1.1666525; M. R. Dennis, "Canonical representation of spherical
functions: Sylvester's theorem, Maxwell's multipoles and Majorana's sphere", Journal of Physics
A 37 (2004), 9487–9500, https://doi.org/10.1088/0305-4470/37/40/011 (arXiv:math-ph/0408046,
eq. (2.9) and Section 3, eq. (3.1)). -/
public theorem_wanted majorana_stellar_representation {n : ℕ} (hn : 1 ≤ n) :
    (∀ P : MvPolynomial (Fin 2) ℂ, P.IsHomogeneous n → P ≠ 0 →
      (majoranaZeros n P).card = n) ∧
    (∀ P Q : MvPolynomial (Fin 2) ℂ, P.IsHomogeneous n → Q.IsHomogeneous n →
      P ≠ 0 → Q ≠ 0 →
      (majoranaZeros n P = majoranaZeros n Q ↔
        ∃ c : ℂ, c ≠ 0 ∧ Q = MvPolynomial.C c * P)) ∧
    (∀ s : Multiset (Option ℂ), s.card = n →
      ∃ P : MvPolynomial (Fin 2) ℂ, P.IsHomogeneous n ∧ P ≠ 0 ∧ majoranaZeros n P = s) ∧
    ∀ g : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ), ∀ P : MvPolynomial (Fin 2) ℂ,
      P.IsHomogeneous n → P ≠ 0 →
      (su2ActOnPoly g P).IsHomogeneous n ∧ su2ActOnPoly g P ≠ 0 ∧
      majoranaZeros n (su2ActOnPoly g P) = (majoranaZeros n P).map (su2Moebius g)

end WantedExt.Physics
