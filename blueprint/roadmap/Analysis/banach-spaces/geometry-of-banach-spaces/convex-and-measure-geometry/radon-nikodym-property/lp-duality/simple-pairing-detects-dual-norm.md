# Simple test functions detect Bochner dual norms

Let \(E\) be a real or complex Banach space, \(\mu\) a finite positive measure, \(C\ge0\), and \(g:\Omega\to E^*\) strongly measurable and Bochner integrable. For \(1\le p<\infty\) and conjugate \(q\), assume \(\left|\int_\Omega g(t)(f(t))\,d\mu(t)\right|\le C\lVert f\rVert_{L^p}\) for every \(E\)-valued measurable simple \(f\). Then \(g\in L^q(\mu;E^*)\) and \(\lVert g\rVert_{L^q}\le C\).

## Proof outline

Fix a nonnegative scalar simple weight \(w\) and finite-valued \(s_n\to g\) in \(L^1\). On a common partition for \(s_n,w\), choose unit-ball vectors \(x\) with \(\operatorname{Re}(s_n(x))\ge\lVert s_n\rVert-\eta\), using signs or unit phases. The resulting test \(f=wx\) has \(\lVert f\rVert_{L^p}\le\lVert w\rVert_{L^p}\); the error replacing \(g\) by \(s_n\) is at most \(\lVert w\rVert_\infty\lVert g-s_n\rVert_{L^1}\). Passing to the limit and then taking \(\eta\downarrow0\) gives \(\int w\lVert g\rVert\,d\mu\le C\lVert w\rVert_{L^p}\). Scalar simple-test duality yields the bound, using superlevel-set indicators at \(p=1\).

## Depends on

- [Continuous dual of a topological module](../../../../../../Topology/topological-modules/dual-space.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Simple Bochner functions are dense in finite-exponent Lp](bochner-lp-simple-density.md)

## Sources

- M. Florencio, P. J. Paúl and C. Sáez, [*Duals of vectorvalued Köthe function spaces*](https://doi.org/10.1017/S0305004100070845), Math. Proc. Cambridge Philos. Soc. 112 (1992), 165–174, §3, norming lemma before Theorem 1, p. 167, and weighted use in its proof, p. 169. Finite-valued approximants in the argument above keep the norming tests simple.
- G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley, 1999, §6.2, Theorem 6.14 and proof, p. 189, for scalar simple-test duality, including the essential-supremum endpoint.
