# Continuous traces at a regular Sturm–Liouville endpoint

Let $\tau$ be a Sturm–Liouville expression on $I=(a,b)$ with coefficients $p,q,r$. Suppose $e$ is a regular endpoint: $e$ is finite and $1/p,q,r$ are integrable from $e$ to an interior point. For $f$ in the maximal domain $D(\tau)$, take the locally absolutely continuous representatives of $f$ and its quasi-derivative $f^{[1]}=pf'$.

Both functions extend continuously to $I\cup\{e\}$. Their values at $e$ are the finite complex limits

$$
f(e)=\lim_{\substack{x\to e\\x\in I}} f(x),\qquad
f^{[1]}(e)=\lim_{\substack{x\to e\\x\in I}} f^{[1]}(x).
$$

The approach is from the right at $a$ and from the left at $b$. The second trace is a limit of the product, not a prescription of separate values for $p$ and $f'$ at $e$.

## Depends on

- [Sturm–Liouville expression with locally integrable coefficients](sturm-liouville-expression-with-locally-integrable-coefficients.md)
- [Regularity of a Sturm–Liouville endpoint](regularity-at-one-endpoint.md)
- [Maximal domain of the Sturm–Liouville expression](maximal-domain-in-the-weighted-square-integrable-space.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0,\infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): exponents $2,2$ for $|\tau f|$ and $1$ on the finite-measure end interval with weight $r\,dx$.
- [Sturm–Liouville initial data at an interior point](initial-data-at-an-interior-point.md): existence and uniqueness with $z=0$ and $g=\tau f$ on extending the coefficients and forcing across the regular end.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=231), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.3) and the regularity definition, pp. 217–218; remark after Theorem 9.1, p. 219, here for maximal-domain functions; §2.7, (2.117), p. 95.
