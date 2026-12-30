# First variation of heights under a twist at one place

Let $K$ be a number field, $X$ a projective variety over $K$ of dimension $d \ge 1$, and $\overline L$ a semipositive [adelic line bundle](adelic-line-bundles-and-their-heights.md) on $X$ whose underlying line bundle $L$ is ample, with heights and intersection numbers as on that page. Fix a place $v$, let $X_v^{\mathrm{an}}$ be the analytic space of the page [Canonical measure of a semipositive metric at a place](canonical-measure-of-a-semipositive-adelic-line-bundle.md), and let $f$ be a real function on $X_v^{\mathrm{an}}$ that is a [smooth test](smooth-tests-for-weak-convergence.md), invariant under complex conjugation if $v$ is real, when $v$ is archimedean, and a model function arising from a global projective model, as on [Every model function on a Berkovich analytification comes from a global projective model](model-functions-come-from-global-projective-models.md), when $v$ is non-archimedean. For a rational number $\varepsilon$, the twist $\overline L(\varepsilon f)$ is $L$ with the norm at $v$ multiplied by $e^{-\varepsilon f}$ and the norms at the other places unchanged. Then:

- for every algebraic point $x$ of $X$, with Galois orbit $O(x)$ viewed in $X_v^{\mathrm{an}}$,

$$
h_{\overline L(\varepsilon f)}(x) = h_{\overline L}(x) + \frac{\varepsilon}{|O(x)|} \sum_{y \in O(x)} f(y);
$$

- as $\varepsilon \to 0$ through rational numbers,

$$
\frac{\hat c_1(\overline L(\varepsilon f))^{d+1}}{(d+1) \deg_L(X)} = \frac{\hat c_1(\overline L)^{d+1}}{(d+1) \deg_L(X)} + \frac{\varepsilon}{\deg_L(X)} \int_{X_v^{\mathrm{an}}} f\, c_1(\overline L)_v^d + O(\varepsilon^2),
$$

  where $c_1(\overline L)_v^d$ is the canonical measure at $v$.

## Depends on

- [Adelic line bundles, their heights and intersection numbers (Zhang)](adelic-line-bundles-and-their-heights.md)
- [Canonical measure of a semipositive metric at a place](canonical-measure-of-a-semipositive-adelic-line-bundle.md)
- [Smooth tests for weak convergence at an archimedean place](smooth-tests-for-weak-convergence.md)
- [Model functions are dense among continuous functions on a Berkovich analytification](density-of-model-functions-on-berkovich-spaces.md)
- [Every model function on a Berkovich analytification comes from a global projective model](model-functions-come-from-global-projective-models.md)

## Proof depends on

- [First variation of an arithmetic self-intersection](first-variation-of-arithmetic-self-intersection.md)

## Expansion

A good expansion adds pages for the multilinearity and symmetry of intersection numbers of integrable adelic line bundles, and for the local height formula (Yuan, §3.3, p. 39; Chambert-Loir, §2.5, p. 6).

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, doi:10.1007/s00222-008-0127-9 (not read; unverified); read in arXiv:math/0612424v2: §3.2, pp. 36 and 38, and §3.3, p. 42. <https://arxiv.org/abs/math/0612424v2>
- Antoine Chambert-Loir, *Mesures et équidistribution sur les espaces de Berkovich*, Journal für die reine und angewandte Mathematik 595 (2006), 215–235, doi:10.1515/CRELLE.2006.049 (not read; unverified); read in arXiv:math/0304023v3: §2.5, p. 6. <https://arxiv.org/abs/math/0304023v3>
