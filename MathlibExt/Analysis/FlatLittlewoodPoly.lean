/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
import MathlibExt.Analysis.FlatLittlewood.Assembly
import MathlibExt.Analysis.FlatLittlewood.Cosine
import MathlibExt.Analysis.FlatLittlewood.DividedDifference
import MathlibExt.Analysis.FlatLittlewood.Discrepancy
import MathlibExt.Analysis.FlatLittlewood.OddSine

/-!
# Flat Littlewood polynomials exist

We prove the main result of P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe and M. Tiba,
*Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020), 977–1004: for every $n \ge 2$ some
polynomial of degree $n$ with all coefficients $\pm 1$ has modulus between $\delta\sqrt n$ and
$\Delta\sqrt n$ on the unit circle, for absolute constants $\Delta > \delta > 0$.

The proof is split over the modules `MathlibExt.Analysis.FlatLittlewood.*`: the Rudin–Shapiro
cosine polynomial (`Cosine`), a weighted discrepancy lemma (`Discrepancy`), the odd sine
polynomial (`OddSine`) and the assembly of the polynomial from these parts (`Assembly`).
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewoodPolyWanted

set_option autoImplicit false

namespace FlatLittlewoodPoly

open scoped Polynomial

/-- **Littlewood polynomials.** A polynomial $P$ over a ring $F$, of degree $n$ (with the zero
polynomial taken to have degree $0$), is a Littlewood polynomial if each of its coefficients of
$X^0, X^1, \ldots, X^n$ is $1$ or $-1$. -/
def IsLittlewoodPolynomial {F : Type*} [Ring F] (P : F[X]) : Prop :=
  ∀ i ≤ P.natDegree, P.coeff i = 1 ∨ P.coeff i = -1

/--
**Flat Littlewood polynomials exist.** There exist real constants $\Delta > \delta > 0$ such
that for every natural number $n \ge 2$ there is a Littlewood polynomial $P$ with complex
coefficients and of degree $n$ such that $\delta \sqrt{n} \le |P(z)| \le \Delta \sqrt{n}$ for all
$z \in \mathbb{C}$ with $|z| = 1$.

Source: P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, and M. Tiba, `Flat Littlewood polynomials exist`, Annals of Math, 192 (3) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-3-FlatLittlewoodPoly.lean Via leanprover/lean-eval@38361be, problem `annals_flat_littlewood_poly`.
-/
public theorem theorem_1_1 :
    ∃ Δ δ : ℝ, Δ > δ ∧ δ > 0 ∧ ∀ n ≥ 2,
      ∃ P : ℂ[X], IsLittlewoodPolynomial P ∧ P.natDegree = n ∧
      ∀ z : ℂ, ‖z‖ = 1 → δ * √n ≤ ‖P.eval z‖ ∧
      ‖P.eval z‖ ≤ Δ * √n :=
  MathlibExt.Analysis.FlatLittlewood.flat_of_parts
    (MathlibExt.Analysis.FlatLittlewood.cosinePart
      MathlibExt.Analysis.FlatLittlewood.dividedDifference)
    (MathlibExt.Analysis.FlatLittlewood.oddSinePart
      MathlibExt.Analysis.FlatLittlewood.discrepancy)

end FlatLittlewoodPoly

end MathlibExt.Analysis.FlatLittlewoodPolyWanted
