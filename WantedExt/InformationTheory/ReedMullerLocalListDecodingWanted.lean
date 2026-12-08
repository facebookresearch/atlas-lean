/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.ReedMuller
public import CSLibExt.Coding.GuruswamiSudan
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller

open Polynomial Finset

/-- **Points of the line through two points.**
`linePoints m x z = univ.image (AffineMap.lineMap x z)` is the set of points
`AffineMap.lineMap x z t = x + t • (z - x)` for all `t : F`. It is the line through `x` and
`z` when `x ≠ z`, and the singleton `{x}` when `x = z`. -/
noncomputable def linePoints {F : Type*} [Field F] [Fintype F] (m : ℕ)
    (x z : Fin m → F) : Finset (Fin m → F) := by
  classical
  exact univ.image (AffineMap.lineMap x z : F → (Fin m → F))

/-- **Sudan list-decoding candidates.**
The distinct polynomial roots `P : F[X]` of `B` in its outer variable, satisfying
`B.eval P = 0`, `P.natDegree ≤ d`, and `D < #{t : F | P.eval t = y t}`. The definition
filters `B.roots.toFinset` by the degree bound and strict agreement threshold; it is empty
when `B = 0`. -/
noncomputable def sudanCandidates {F : Type*} [Field F] [Fintype F]
    (d D : ℕ) (y : F → F) (B : F[X][X]) : Finset F[X] := by
  classical
  exact B.roots.toFinset.filter fun P =>
    P.natDegree ≤ d ∧ D < (univ.filter fun t => P.eval t = y t).card

/-- **Candidate selected by the advice.**
Return `some P` precisely when exactly one `P ∈ sudanCandidates d D y B` satisfies
`P.eval t = b`, choosing that unique candidate. Return `none` when no candidate or more
than one candidate satisfies the advice. -/
noncomputable def adviceCandidate {F : Type*} [Field F] [Fintype F]
    (d D : ℕ) (y : F → F) (B : F[X][X]) (t b : F) : Option F[X] := by
  classical
  exact if h : ∃! P, P ∈ sudanCandidates d D y B ∧ P.eval t = b then
    some (Classical.choose h) else none

/-- **Reed–Muller local decoder along a line with advice.**
Return `some b` when `x = z`. Otherwise set `e = chart (linePoints m x z)` and
`y = g ∘ e`, select using advice at `Function.invFun e z`, and evaluate at
`Function.invFun e x`. The result is
`(adviceCandidate d D y (interpolate y) (Function.invFun e z) b).map
  (fun P => P.eval (Function.invFun e x))`, hence `none` if no unique candidate exists. -/
noncomputable def localDecode {F : Type*} [Field F] [Fintype F] (m d D : ℕ)
    (chart : Finset (Fin m → F) → (F →ᵃ[F] (Fin m → F)))
    (interpolate : (F → F) → F[X][X]) (g : (Fin m → F) → F)
    (x z : Fin m → F) (b : F) : Option F := by
  classical
  exact if x = z then some b else
    let e := chart (linePoints m x z)
    let y := g ∘ e
    (adviceCandidate d D y (interpolate y) (Function.invFun e z) b).map
      fun P => P.eval (Function.invFun e x)

/-- **Newton–Hensel lifting of the advice.**
Coefficient-wise Newton–Hensel lifting: `A₀ = C b` and
`Aₙ₊₁ = Aₙ - C ((B(X + t, Aₙ)).coeff (n + 1) / ∂Y B(t, b)) * X ^ (n + 1)`.
Here `B(X + t, Y)` is `B.map (taylorAlgHom t).toRingHom`, obtained by Taylor-shifting
its coefficients, and `∂Y B(t, b) = (B.derivative.eval (C b)).eval t` is the fixed
derivative at the advice point, not a derivative re-evaluated at `Aₙ`. Division is total:
when this derivative is zero the quotient is zero in Lean; recovery requires it to be nonzero. -/
noncomputable def henselApprox {F : Type*} [Field F] (B : F[X][X]) (t b : F) :
    ℕ → F[X]
  | 0 => C b
  | n + 1 =>
    let A := henselApprox B t b n
    let shifted := B.map (taylorAlgHom t).toRingHom
    let delta := (B.derivative.eval (C b)).eval t
    A - C ((shifted.eval A).coeff (n + 1) / delta) * X ^ (n + 1)

/-- **Local list decoding of Reed–Muller codes along lines with advice.** For every fixed
family of affine charts and every Sudan interpolation procedure satisfying `hchart` and
`hinterpolate`, every received word and degree-at-most-`d` polynomial with `a` agreements
has an advice point $z$ such that `localDecode` with advice $p(z)$ fails to return $p(x)$
at no more than $1 + \frac{1}{Q}\bigl(\frac{q a (Q-1)}{(\mu - D)^2} +
\frac{Q(Q-1)(D-d)}{q-1}\bigr)$ points $x$, where $q = |F|$, $Q = q^m$ and $\mu = q a / Q$
when `1 ≤ d`, `D < q`, there are more than
`q` monomials of `(1,d)`-weighted degree at most `D`, and `D < q*a/q^m`. Failure and
ambiguous advice count as errors; at the advice point the decoder returns the advice
directly. All fractions and differences in the bound are rational. The finite-field
assumption supplies `q ≥ 2`; no positive-dimension assumption is needed. The list uses
the strict agreement threshold `D < agreements`. Candidate divisibility follows from
the Guruswami–Sudan root-finding lemma applied to the interpolation specifications.

For every such interpolation procedure and any selected candidate whose advice root of the
interpolant is simple, coefficient-wise Newton–Hensel iteration lifts the advice modulo
successive powers of `X`, recovers the translated candidate after `d` steps, and computes
its value at every line parameter using only field arithmetic and polynomial coefficients,
without finding roots.

Sources: M. Sudan, L. Trevisan, S. Vadhan, "Pseudorandom Generators without the XOR Lemma",
Journal of Computer and System Sciences (2001); M. Sudan, "Decoding of Reed Solomon Codes
beyond the Error-Correction Bound", Journal of Complexity (1997); V. Guruswami, M. Sudan,
"Improved Decoding of Reed–Solomon and Algebraic-Geometry Codes", IEEE Transactions on
Information Theory (1999). -/
theorem_wanted localListDecodingAlongLines {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (m d D : ℕ) (hd : 1 ≤ d) (hDq : D < Fintype.card F)
    (hmonomials : Fintype.card F <
      ((range (D + 1) ×ˢ range (D + 1)).filter
        fun ij : ℕ × ℕ => ij.1 + d * ij.2 ≤ D).card)
    (chart : Finset (Fin m → F) → (F →ᵃ[F] (Fin m → F)))
    (interpolate : (F → F) → F[X][X])
    (hchart : ∀ x z : Fin m → F, x ≠ z →
      Function.Injective (chart (linePoints m x z)) ∧
      univ.image (chart (linePoints m x z)) = linePoints m x z)
    (hinterpolate : ∀ y : F → F, interpolate y ≠ 0 ∧
      GuruswamiSudan.WeightedDegLE d D (interpolate y) ∧
      ∀ t : F, GuruswamiSudan.HasRootMult (interpolate y) t (y t) 1) :
    (∀ (g : (Fin m → F) → F) (p : MvPolynomial (Fin m) F) (a : ℕ),
      ∀ (hdegree : p.totalDegree ≤ d)
        (hagree :
          (univ.filter fun x : Fin m → F => MvPolynomial.eval x p = g x).card = a),
      let q : ℚ := Fintype.card F
      let Q : ℚ := (Fintype.card F : ℚ) ^ m
      let mu : ℚ := q * a / Q
      ∀ (hmu : (D : ℚ) < mu),
      ∃ z : Fin m → F,
        ((univ.filter fun x : Fin m → F =>
          localDecode m d D chart interpolate g x z (MvPolynomial.eval z p) ≠
            some (MvPolynomial.eval x p)).card : ℚ) ≤
          1 + (1 / Q) *
            (q * a * (Q - 1) / (mu - D) ^ 2 +
              Q * (Q - 1) * ((D : ℚ) - (d : ℚ)) / (q - 1))) ∧
    (∀ (y : F → F) (t b : F) (P : F[X]),
      ∀ (hselected : adviceCandidate d D y (interpolate y) t b = some P)
        (hsimple : (((interpolate y).derivative.eval (C b)).eval t) ≠ 0),
      (∀ n : ℕ, X ^ (n + 1) ∣
        ((interpolate y).map (taylorAlgHom t).toRingHom).eval
          (henselApprox (interpolate y) t b n)) ∧
      henselApprox (interpolate y) t b d = taylor t P ∧
      ∀ u : F, (henselApprox (interpolate y) t b d).eval (u - t) = P.eval u)

end Cslib.CodingTheory.ReedMuller
