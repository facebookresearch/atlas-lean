# Normal and special denominators in monomial Hermite reduction

Let $(F,\delta)$ be a differential field of characteristic $0$, and let $\theta$ be transcendental over $F$ with $\delta\theta\in F[\theta]$. A nonzero polynomial $p\in F[\theta]$ is **normal** when $\gcd(p,\delta p)=1$, and it is **special** when $p$ divides $\delta p$.

If $p$ is squarefree, then

$$
p_{\mathrm{sp}}=\gcd(p,\delta p),\qquad p_{\mathrm{norm}}=p/p_{\mathrm{sp}}
$$

are coprime, $p_{\mathrm{sp}}$ is special, and $p_{\mathrm{norm}}$ is normal. Combining this decomposition with squarefree factorization writes every nonzero $q\in F[\theta]$ as $q=q_{\mathrm{sp}}q_{\mathrm{norm}}$, where $q_{\mathrm{sp}}$ is special and every squarefree factor of $q_{\mathrm{norm}}$ is normal.

For every $f\in F(\theta)$, generalized Hermite reduction effectively computes $g,h_{\mathrm{norm}},h_{\mathrm{sp}}\in F(\theta)$ such that

$$
f=\delta g+h_{\mathrm{norm}}+h_{\mathrm{sp}},
$$

where $h_{\mathrm{norm}}$ has a squarefree normal denominator and every irreducible denominator factor of $h_{\mathrm{sp}}$ is special.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Hermite reduction for rational function integration](hermite-reduction-rational-integration.md)

## Proof depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Hermite reduction for rational function integration](hermite-reduction-rational-integration.md)

## Sources

- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 3 (§3.4) and Chapter 5 (§5.3), <https://doi.org/10.1007/b138171>.
