# Monotonicity of packing numbers

Let $\ell$ be a [dissimilarity](dissimilarity.md) on a set $\mathcal X$, let $A \subseteq B \subseteq \mathcal X$
and let $\varepsilon' \le \varepsilon$ be real numbers. If the [packing number](packing-number.md)
$N(B, \ell, \varepsilon')$ is defined, then $N(A, \ell, \varepsilon)$ is defined and
$N(A, \ell, \varepsilon) \le N(B, \ell, \varepsilon')$.

The source uses two cases (see Sources): $\varepsilon' = \varepsilon > 0$ with $B$ a set of near-optimal points, and
$B = \mathcal X$ with $0 < \varepsilon' \le \varepsilon$.

## Proof

If the open balls $B(x_j, \varepsilon)$, $1 \le j \le m$, are pairwise disjoint and contained in $A$, the open balls
$B(x_j, \varepsilon') \subseteq B(x_j, \varepsilon)$ are pairwise disjoint and contained in $B$, as $A \subseteq B$, so
$m \le N(B, \ell, \varepsilon')$. The integers $m \ge 0$ for which such points exist thus form a finite set, which
contains $0$; its maximum, which is $N(A, \ell, \varepsilon)$ by definition, is at most $N(B, \ell, \varepsilon')$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Appendix A.1, second step of the proof of Theorem 6
  (pp. 1682–1683), which uses $N(\cup P_{h,i}, \ell, \nu_2\rho^h) \le N(\mathcal X_{4\nu_1\rho^h}, \ell, \nu_2\rho^h)$
  (p. 1682) and, in the sentence that opens with "Given the definition of packing numbers" (p. 1683), the bound by
  $N(\mathcal X, \ell, \varepsilon_{d'})$ for $\varepsilon \ge \varepsilon_{d'}$.
