# Finite divisor support for a null-homologous cycle

**Lemma (Lebl, §5.4.1, Exercise 5.4.1, p. 138).** Let $\Omega\subseteq\mathbb C$ be open, and let $\Gamma$ consist of finitely many closed piecewise continuously differentiable paths $\gamma_1,\ldots,\gamma_m$ in $\Omega$. For a point $a$ off all the path traces, write $n(\Gamma;a)$ for the total winding number about $a$:

$$
n(\Gamma;a)=\frac{1}{2\pi i}\sum_{j=1}^{m}\int_{\gamma_j}\frac{dz}{z-a}.
$$

Suppose $\Gamma$ is homologous to zero in $\Omega$, meaning that $n(\Gamma;a)=0$ for every $a\in\mathbb C\setminus\Omega$. If $f$ is meromorphic on $\Omega$ and has no zeros or poles on the paths, then only finitely many zeros or poles $a$ of $f$ satisfy $n(\Gamma;a)\ne 0$.

## Depends on

- [Meromorphic function on a region](../../isolated-singularities/meromorphic-function-on-a-region.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*, v1.10, §5.4.1, Theorem 5.4.1 and discussion, pp. 136–137](https://www.jirka.org/ca/ca.pdf#page=136), states the finiteness of the nonzero-winding contributions; [Exercise 5.4.1, p. 138](https://www.jirka.org/ca/ca.pdf#page=138) states the localization separately.
