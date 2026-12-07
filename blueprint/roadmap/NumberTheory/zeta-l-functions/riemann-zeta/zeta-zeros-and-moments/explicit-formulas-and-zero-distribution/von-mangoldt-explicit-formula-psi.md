# Riemann–von Mangoldt explicit formula for the Chebyshev function

For every real $x > 1$, the normalized Chebyshev summatory function $\psi_0(x)$ equals $x - \sum_{\rho} x^\rho / \rho - \log(2\pi) - \tfrac{1}{2}\log(1 - x^{-2})$, where the zero sum is taken symmetrically over $|\operatorname{Im} \rho| \le T$ as $T \to \infty$.

Let $\Lambda$ be the von Mangoldt function, let $\psi(x) = \sum_{1 \le n \le x} \Lambda(n)$ for $x > 0$, and define its jump-normalized value for $x > 1$ by

$$
\psi_0(x) := \frac{1}{2}\lim_{\varepsilon \downarrow 0}\bigl(\psi(x + \varepsilon) + \psi(x - \varepsilon)\bigr) = \sum_{n \le x}{}^{\prime} \Lambda(n),
$$

where the prime indicates that the term $n = x$ is weighted by $\tfrac{1}{2}$ when $x \in \mathbb{Z}_{\ge 2}$. Then for every real $x > 1$,

$$
\psi_0(x) = x - \lim_{T \to \infty} \sum_{\substack{\rho \\ |\operatorname{Im} \rho| \le T}} \frac{x^\rho}{\rho} - \log(2\pi) - \frac{1}{2}\log\!\left(1 - x^{-2}\right),
$$

where $\rho$ runs over the nontrivial zeros of $\zeta(s)$ in the open critical strip $0 < \operatorname{Re}(\rho) < 1$, counted with multiplicity. Because $\sum_\rho |x^\rho / \rho| = \infty$, the symmetric grouping $|\operatorname{Im} \rho| \le T$ is essential; for fixed $x > 1$ the series converges, and uniformly on compact subintervals of $(1, \infty)$ avoiding prime powers the convergence is uniform.

## Depends on

- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/von-mangoldt-function.md)
- [The open critical strip](../../zeros-of-the-riemann-zeta-function/open-critical-strip.md)
- [Meromorphy of the Riemann zeta function](../../meromorphic-on-riemann-zeta.md)

## Proof depends on

- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/von-mangoldt-function.md)
- [Riemann–von Mangoldt formula for $N(T)$](riemann-von-mangoldt-formula.md)
- [Basic properties of the Riemann xi function](../../riemann-xi-function/riemann-xi-entire-functional-equation-an.md)
- [Truncated explicit formula for $\psi(x, \chi)$](../../../dirichlet-l-functions/truncated-explicit-formula.md)

## Expansion

Break the proof into: (1) starting from the truncated explicit formula for $\psi(x)$ at principal character $q = 1$ with horizontal contours chosen at zero-avoiding heights $T_k \in [k, k+1]$ where $|\zeta'/\zeta(\sigma + iT_k)| \ll (\log T_k)^2$; (2) pushing the left vertical boundary $\sigma = -(2N + 1)$ to $-\infty$ to collect the residues at the trivial zeros $s = -2m$ ($m \ge 1$), which sum to $-\sum_{m=1}^{\infty} x^{-2m}/(2m) = \tfrac{1}{2}\log(1 - x^{-2})$ (with opposite sign inside $-\zeta'/\zeta$), and the constant term $-\zeta'(0)/\zeta(0) = -\log(2\pi)$ at $s = 0$; and (3) showing the truncated error tends to $0$ as $T \to \infty$ for fixed $x > 1$ via Perron's exact discontinuous integral at $x$ and the local zero count $N(T + 1) - N(T) = O(\log T)$.

## Sources

- H. von Mangoldt, *Zu Riemanns Abhandlung "Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse"*, [J. Reine Angew. Math. 114 (1895), 255–305](https://doi.org/10.1515/crll.1895.114.255).
- H. Davenport, [*Multiplicative Number Theory*](https://doi.org/10.1007/978-1-4757-5927-3), 3rd ed., Springer GTM 74 (2000), Chapter 17, pp. 104–109.
- H. L. Montgomery and R. C. Vaughan, [*Multiplicative Number Theory I: Classical Theory*](https://doi.org/10.1017/CBO9780511618314), Cambridge University Press (2007), Theorem 12.5, p. 401.
