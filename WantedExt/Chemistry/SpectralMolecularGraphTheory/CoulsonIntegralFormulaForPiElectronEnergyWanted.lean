/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-!
# Coulson's integral formula for total π-electron energy

Coulson's integral formula expresses the energy of a graph, the sum of the absolute values of its
adjacency eigenvalues, as an integral over the real line of a rational function built from the
characteristic polynomial, in a complex and in a real form.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Coulson's integral formula, complex form.** Let $G$ be a finite simple graph with $n$
vertices, adjacency matrix $A$, adjacency eigenvalues $\lambda_1, \dots, \lambda_n$ (with
multiplicity), characteristic polynomial $\varphi(G, z) = \det(zI - A)$ over $\mathbb{C}$ and
energy $E(G) = \sum_j |\lambda_j|$. For real $x$ let $f(x) = \sum_j \lambda_j / (\lambda_j - ix)$,
where a term with $\lambda_j = 0$ is taken to be $0$, also at $x = 0$. Then:

* for every real $x \ne 0$, $\varphi(G, ix) \ne 0$ and
  $f(x) = n - ix\,\varphi'(G, ix) / \varphi(G, ix)$;
* $f$ is continuous on $\mathbb{R}$, and $f(0)$ is the rank of $A$;
* $f$ is Lebesgue integrable on $\mathbb{R}$;
* $E(G) = \frac{1}{\pi} \int_{-\infty}^{\infty} f(x)\,dx$.

The graph with no vertices is included.

Sources: C. A. Coulson, [*On the calculation of the energy in unsaturated hydrocarbon molecules*, Math. Proc. Cambridge Philos. Soc. 36(2) (1940) 201–203](https://doi.org/10.1017/s0305004100017175) (not read; unverified);
I. Gutman and O. E. Polansky, [*Mathematical Concepts in Organic Chemistry*, Springer, 1986 (Ch. 12)](https://doi.org/10.1007/978-3-642-70982-1) (not read; unverified). -/
public theorem_wanted coulson_integral_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ x : ℝ, x ≠ 0 →
      (G.adjMatrix ℂ).charpoly.eval (Complex.I * (x : ℂ)) ≠ 0 ∧
      coulsonIntegrand G x = (Fintype.card V : ℂ) - Complex.I * (x : ℂ) *
        (Polynomial.derivative (G.adjMatrix ℂ).charpoly).eval (Complex.I * (x : ℂ)) /
          (G.adjMatrix ℂ).charpoly.eval (Complex.I * (x : ℂ))) ∧
      Continuous (coulsonIntegrand G) ∧
      coulsonIntegrand G 0 = ((G.adjMatrix ℝ).rank : ℂ) ∧
      MeasureTheory.Integrable (coulsonIntegrand G) ∧
      (graphEnergy G : ℂ) = (1 / (Real.pi : ℂ)) * ∫ x : ℝ, coulsonIntegrand G x

/-- **Coulson's integral formula, real form.** Let $G$ be a finite simple graph with $n$ vertices,
$m$ edges and energy $E(G)$, and let $a_k$ be the coefficient of $x^{n-k}$ in $\det(xI - A)$, with
$a_k = 0$ for $k > n$. Let $g(x)$ be

$$\frac{1}{x^2} \ln \Big[ \Big( \sum_{j=0}^{n} (-1)^j a_{2j} x^{2j} \Big)^2 +
\Big( \sum_{j=0}^{n} (-1)^j a_{2j+1} x^{2j+1} \Big)^2 \Big]$$

for real $x \ne 0$, and $g(0) = 2m$. Then $g$ is continuous on $\mathbb{R}$, so that the
expression above tends to $2m$ as $x \to 0$; $g$ is Lebesgue integrable on $\mathbb{R}$; and
$E(G) = \frac{1}{2\pi} \int_{-\infty}^{\infty} g(x)\,dx$.

Sources: C. A. Coulson, [*On the calculation of the energy in unsaturated hydrocarbon molecules*, Math. Proc. Cambridge Philos. Soc. 36(2) (1940) 201–203](https://doi.org/10.1017/s0305004100017175) (not read; unverified);
I. Gutman and O. E. Polansky, [*Mathematical Concepts in Organic Chemistry*, Springer, 1986 (Ch. 12)](https://doi.org/10.1007/978-3-642-70982-1) (not read; unverified). -/
public theorem_wanted coulson_integral_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Continuous (coulsonRealIntegrand G) ∧
      MeasureTheory.Integrable (coulsonRealIntegrand G) ∧
      graphEnergy G = (1 / (2 * Real.pi)) * ∫ x : ℝ, coulsonRealIntegrand G x

end WantedExt.Chemistry.SpectralMolecularGraphTheory
