/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.GuruswamiSudan
public import CSLibExt.Coding.ReedMullerLocalDecoding
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller

open Polynomial Finset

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
