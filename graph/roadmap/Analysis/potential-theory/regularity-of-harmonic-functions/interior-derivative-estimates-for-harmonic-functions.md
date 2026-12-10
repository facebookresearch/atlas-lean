# Interior derivative estimates for harmonic functions

Let $n \ge 1$, let $\Omega \subseteq \mathbb{R}^n$ be an open set and let $u \in C^2(\Omega)$ be harmonic on
$\Omega$. Let $x \in \Omega$ and $r > 0$ be such that the closed ball $\overline{B}_r(x)$ is contained in
$\Omega$. Then for every multi-index $\alpha \in \mathbb{N}_0^n$ of order $k = |\alpha| \ge 1$,

$$|\partial^\alpha u(x)| \le \frac{n^k e^{k-1} k!}{r^k} \max_{\overline{B}_r(x)} |u|.$$

For $k = 1$ this reads $|\partial_i u(x)| \le \frac{n}{r} \max_{\overline{B}_r(x)} |u|$ for $1 \le i \le n$.

## Depends on

- [Harmonic functions on open subsets of $\mathbb{R}^n$](harmonic-function.md)
- [Harmonic functions are smooth](harmonic-functions-are-smooth.md): the partial derivatives $\partial^\alpha u$ of every order exist and are continuous.

## Proof depends on

- [Mean-value property of harmonic functions, and its converse](../maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): applied to the harmonic functions $\partial^\beta u$.
- [Harmonic functions are smooth](harmonic-functions-are-smooth.md)

## Sources

- J. K. Hunter, *Notes on Partial Differential Equations*, lecture notes, University of California, Davis (revised 2014), Theorem 2.7 (the case $k = 1$) and Theorem 2.9, §2.2, p. 23, [author's copy](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf).
