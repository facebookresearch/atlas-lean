# Completeness of Sobolev spaces on open domains

For any open set $U \subseteq \mathbb{R}^n$, any integer $k \ge 0$, and any exponent $1 \le p \le \infty$, the Sobolev space $W^{k,p}(U)$ equipped with the norm displayed below is a Banach space, and $H^k(U) = W^{k,2}(U)$ is a Hilbert space.

Functions equal almost everywhere on $U$ represent the same element. The norm is

$$
\|u\|_{W^{k,p}(U)} = \begin{cases} \Bigl(\sum_{|\alpha| \le k} \int_U |D^\alpha u|^p\,dx\Bigr)^{1/p}, & 1 \le p < \infty, \\ \max_{|\alpha| \le k} \|D^\alpha u\|_{L^\infty(U)}, & p = \infty. \end{cases}
$$

If $\{u_m\}_{m=1}^\infty$ is a Cauchy sequence in $W^{k,p}(U)$, then for each multi-index $|\alpha| \le k$ the sequence $\{D^\alpha u_m\}$ converges in $L^p(U)$ to a limit $u_\alpha \in L^p(U)$, the function $u = u_0$ possesses weak derivative $D^\alpha u = u_\alpha$ for every $|\alpha| \le k$, and $\|u_m - u\|_{W^{k,p}(U)} \to 0$. For $p = 2$, the inner product

$$
(u, v)_{H^k(U)} = \sum_{|\alpha| \le k} \int_U D^\alpha u \, D^\alpha v\,dx
$$

induces the displayed $W^{k,2}(U)$ norm and makes $H^k(U)$ a complete inner-product space; for $1 < p < \infty$, $W^{k,p}(U)$ has a countable dense subset in the displayed norm, and every bounded sequence has a weakly convergent subsequence.

## Expansion

Statement prerequisites:

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Weak derivative of order `m` on a set](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)

Proof prerequisites:

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Weak derivative of order `m` on a set](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.2.3, Theorem 2 (Sobolev spaces as Banach spaces), p. 262.
- [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 9.1, Proposition 9.1 ($k = 1$), p. 264, and Section 9.1 (higher-order spaces $W^{m,p}$), p. 270.
