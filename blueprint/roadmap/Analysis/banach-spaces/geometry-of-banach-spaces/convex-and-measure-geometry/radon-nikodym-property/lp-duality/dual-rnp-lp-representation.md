# RNP of the dual represents every Lp functional

Let \(E\) be a real or complex Banach space whose dual \(E^*\) has RNP. Let \(\mu\) be finite and positive, \(1\le p<\infty\), and \(q\) the conjugate exponent, with \(q=\infty\) at \(p=1\). Every continuous linear functional \(\Phi\) on Bochner \(L^p(\mu;E)\) has a unique representative class \(g\in L^q(\mu;E^*)\) satisfying \(\Phi(f)=\int_\Omega g(t)(f(t))\,d\mu(t)\) for all \(f\).

## Proof outline

Apply RNP to \(m_\Phi\) to get an integrable dual-valued density. Simple pairing bounds put it in \(L^q\); equality on simple functions extends by \(L^p\) density, and canonical isometry gives uniqueness.

## Depends on

- [The Radon–Nikodym property of a Banach space](../characterizations/radon-nikodym-property.md)
- [Continuous dual of a topological module](../../../../../../Topology/topological-modules/dual-space.md)
- [Hölder pairing for Bochner functions and continuous duals](holder-dual-pairing.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The vector measure of an Lp functional](lp-functional-vector-measure.md)
- [Simple test functions detect Bochner dual norms](simple-pairing-detects-dual-norm.md)
- [The canonical Bochner dual map is isometric](canonical-lp-dual-isometry.md)
- [Simple Bochner functions are dense in finite-exponent Lp](bochner-lp-simple-density.md)

## Sources

- B. Cengiz, [*The Dual of the Bochner Space $L^p(\mu,E)$ for Arbitrary $\mu$*](https://journals.tubitak.gov.tr/math/vol22/iss3/8/), Turkish J. Math. 22 (1998), 343–348, pp. 343–344, opening finite-measure duality result and its evaluation pairing.
