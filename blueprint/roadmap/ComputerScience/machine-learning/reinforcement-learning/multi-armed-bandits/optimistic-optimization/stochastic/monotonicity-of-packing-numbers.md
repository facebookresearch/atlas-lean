# Monotonicity of packing numbers

Let $\ell$ be a [dissimilarity](dissimilarity.md) on a set $\mathcal X$, let $A \subseteq \mathcal X$ and
$0 < \varepsilon' \le \varepsilon$. If the [packing number](packing-number.md) $N(\mathcal X, \ell, \varepsilon')$ is
defined, then $N(A, \ell, \varepsilon)$ is defined and $N(A, \ell, \varepsilon) \le N(\mathcal X, \ell, \varepsilon')$.

## Proof

If the open balls $B(x_j, \varepsilon)$, $1 \le j \le m$, are pairwise disjoint and contained in $A$, the open balls
$B(x_j, \varepsilon') \subseteq B(x_j, \varepsilon)$ are pairwise disjoint and contained in $\mathcal X$, so
$m \le N(\mathcal X, \ell, \varepsilon')$. The integers $m \ge 0$ for which such points exist thus form a finite set,
which contains $0$; its maximum, which is $N(A, \ell, \varepsilon)$ by definition, is at most
$N(\mathcal X, \ell, \varepsilon')$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Appendix A.1, second step of the proof of Theorem 6, which
  uses $N(\cup P_{h,i}, \ell, \nu_2\rho^h) \le N(\mathcal X_{4\nu_1\rho^h}, \ell, \nu_2\rho^h)$ and, "given the
  definition of packing numbers", the bound by $N(\mathcal X, \ell, \varepsilon_{d'})$ for
  $\varepsilon \ge \varepsilon_{d'}$.

## Depends on

- [Dissimilarity](dissimilarity.md)
- [Packing number](packing-number.md)

## Proof depends on

- [Open ball of a dissimilarity](open-ball-of-a-dissimilarity.md)
- [Finite set](../../../../../../SetTheory/finite-sets/finite-set.md)
- [Maximum of a nonempty finite set](../../../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/max.md)
