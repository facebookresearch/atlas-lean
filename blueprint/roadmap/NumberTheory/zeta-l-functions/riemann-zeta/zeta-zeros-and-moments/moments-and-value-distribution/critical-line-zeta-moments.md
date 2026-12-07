# Moments of the Riemann zeta function on the critical line

For real $k > 0$ and $T > 0$, the $2k$-th moment of the Riemann zeta function on the critical line is $I_k(T) = \int_0^T |\zeta(\tfrac{1}{2} + it)|^{2k}\,dt$, accompanied by the arithmetic Euler product $a(k)$.

For every real number $k > 0$ and every real $T > 0$, define the $2k$-th critical-line moment of $\zeta(s)$ by

$$
I_k(T) := \int_0^T \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^{2k} dt,
$$

where the integrand is continuous on $[0, T]$ since $\zeta(s)$ is analytic on $\operatorname{Re}(s) = \tfrac{1}{2}$. For every real $k > 0$, define the associated arithmetic factor by the Euler product

$$
a(k) := \prod_p \left(1 - \frac{1}{p}\right)^{k^2} \sum_{m=0}^{\infty} \left(\frac{\Gamma(m + k)}{m!\,\Gamma(k)}\right)^2 p^{-m},
$$

where $p$ runs over all primes. Since the $m = 1$ term inside the sum equals $k^2 p^{-1}$, the local factor at $p$ equals $1 + O_k(p^{-2})$, so the infinite product converges absolutely and strictly positively for every $k > 0$. For $k = 1$ each local factor is $(1 - p^{-1})(1 - p^{-1})^{-1} = 1$, giving $a(1) = 1$; for $k = 2$, $\sum_{m=0}^{\infty} (m + 1)^2 p^{-m} = (1 + p^{-1})(1 - p^{-1})^{-3}$, giving $a(2) = \prod_p (1 - p^{-2}) = 6/\pi^2$.

## Depends on

- [Meromorphy of the Riemann zeta function](../../meromorphic-on-riemann-zeta.md)

## Proof depends on

None.

## Sources

- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Chapter 7, pp. 136–146.
- J. P. Keating and N. C. Snaith, *Random matrix theory and $\zeta(1/2 + it)$*, [Comm. Math. Phys. 214 (2000), 57–89](https://doi.org/10.1007/s002200000261), equations (4)–(5), p. 59.
