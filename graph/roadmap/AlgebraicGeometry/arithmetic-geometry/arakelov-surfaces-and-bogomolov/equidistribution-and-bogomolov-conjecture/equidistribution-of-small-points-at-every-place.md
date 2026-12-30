# Equidistribution of small points at every place (Yuan)

Let $K$ be a number field, $X$ a geometrically integral projective variety over $K$ of dimension $d \ge 1$, and $\overline L$ a semipositive [adelic line bundle](adelic-line-bundles-and-their-heights.md) on $X$ whose underlying line bundle $L$ is ample, so that $\deg_L(X) > 0$. Let $(x_n)_{n \ge 1}$ be a [generic](generic-sequence-of-small-points.md) sequence of algebraic points of $X$ that is small: $h_{\overline L}(x_n)$ tends to $h_{\overline L}(X) = \hat c_1(\overline L)^{d+1}/((d+1) \deg_L(X))$, with the heights of adelic line bundles. Fix a place $v$ of $K$, archimedean or not, and view the Galois orbit $O(x_n)$ in the analytic space $X_v^{\mathrm{an}}$ of the page [Canonical measure of a semipositive metric at a place](canonical-measure-of-a-semipositive-adelic-line-bundle.md), through an embedding of $\overline K$ into $\mathbb C$ extending the chosen complex embedding when $v$ is archimedean, and through an embedding of $\overline K$ into an algebraic closure of $K_v$ when $v$ is not. Then for every real continuous function $f$ on $X_v^{\mathrm{an}}$,

$$
\lim_{n \to \infty} \frac{1}{|O(x_n)|} \sum_{y \in O(x_n)} f(y) = \frac{1}{\deg_L(X)} \int_{X_v^{\mathrm{an}}} f\, c_1(\overline L)_v^d.
$$

## Remarks

The source's claims beyond the statement above. The theorem also holds on the analytic space over the completion of an algebraic closure of $K_v$ (Theorem 3.1, p. 34) and for closed points of $X$ (Theorem 3.2, p. 35), and these two forms are equivalent (pp. 35–36).

## Depends on

- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Adelic line bundles, their heights and intersection numbers (Zhang)](adelic-line-bundles-and-their-heights.md)
- [Canonical measure of a semipositive metric at a place](canonical-measure-of-a-semipositive-adelic-line-bundle.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Smooth tests for weak convergence at an archimedean place](smooth-tests-for-weak-convergence.md)
- [Model functions are dense among continuous functions on a Berkovich analytification](density-of-model-functions-on-berkovich-spaces.md)
- [Every model function on a Berkovich analytification comes from a global projective model](model-functions-come-from-global-projective-models.md)
- [First variation of heights under a twist at one place](first-variation-of-heights-under-a-twist-at-one-place.md)
- [Lower bound for twisted heights of a generic small sequence](lower-bound-for-twisted-heights-of-generic-sequences.md)

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, doi:10.1007/s00222-008-0127-9 (not read; unverified); read in arXiv:math/0612424v2: §3.1, pp. 32–36 (the adelic setting, Theorems 3.1 and 3.2 and the equivalence after them); §3.2, pp. 36–38; §3.3, pp. 39–42. <https://arxiv.org/abs/math/0612424v2>
