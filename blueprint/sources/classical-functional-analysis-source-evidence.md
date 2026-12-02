# Classical functional-analysis source evidence

This bibliography separates edition and chapter identifications from the mathematical
clauses supported by the inspected passages. Chapter links give the broad reading route;
the passage table gives the precise source location.

## Editions and chapter reading

| Work | Edition | Chapter reading |
|---|---|---|
| Jöran Bergh and Jörgen Löfström, *Interpolation Spaces: An Introduction* | Springer-Verlag, 1976; first hardcover edition, identified in the publisher's front matter | [The Real Interpolation Method](https://link.springer.com/chapter/10.1007/978-3-642-66451-9_3); [The Complex Interpolation Method](https://link.springer.com/chapter/10.1007/978-3-642-66451-9_4); [Some Classical Theorems](https://link.springer.com/chapter/10.1007/978-3-642-66451-9_1) |
| H. H. Schaefer and M. P. Wolff, *Topological Vector Spaces* | Springer, second edition, 1999; identified by the title page and contents | [Duality](https://link.springer.com/chapter/10.1007/978-1-4612-1468-7_5) |
| Klaus-Jochen Engel and Rainer Nagel, *One-Parameter Semigroups for Linear Evolution Equations* | Springer-Verlag, 2000; identified by the publisher's front matter | [Semigroups, Generators, and Resolvents](https://link.springer.com/chapter/10.1007/0-387-22642-7_2); [Perturbation and Approximation of Semigroups](https://link.springer.com/chapter/10.1007/0-387-22642-7_3) |

Edition and contents records identify a work and its reading chapters; they do not establish
the hypotheses or conclusions of an individual theorem.

## Inspected mathematical passages

| Statement | Inspected source | Clauses supported |
|---|---|---|
| [Complex interpolation of Banach couples](../roadmap/Analysis/banach-spaces/interpolation-of-banach-couples/complex-interpolation/main.md) | Bergh–Löfström, 1976, §4.1, printed pp. 87–88, Lemma 4.1.1 and Theorem 4.1.2; [publisher's two-page preview](https://page-one.springer.com/pdf/preview/10.1007/978-3-642-66451-9_4) | The strip functions are bounded and continuous in the Banach sum, analytic in the interior, and continuous with vanishing boundary traces in the endpoint norms. Their function space is Banach; evaluation gives the quotient interpolation space, which is Banach; the interpolation functor is exact with exponent θ. |
| [Hadamard three-lines inequality](../roadmap/Analysis/banach-spaces/interpolation-of-banach-couples/complex-interpolation/three-lines.md) | [Pinned Mathlib source, Hadamard.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Hadamard.lean#L483-L487), `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'` | Normed complex targets need not be complete. Continuity on the closed strip, differentiability on the open strip, boundedness and the two boundary bounds imply the stated real-power estimate at every point of the closed strip. |

## Derived boundary convention

The complex-interpolation estimate permits zero endpoint bounds. For bounds M₀,M₁ ≥ 0,
apply the positive-bound estimate with Mⱼ + ε, then let ε decrease to zero. Since
0 < θ < 1, both exponents are positive; the limiting formula uses 0ᵅ = 0 for α > 0.
This is a consequence of the estimate, not a claim that its printed proof uses zero bounds directly.
