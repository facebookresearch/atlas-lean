# Arithmetic cancellation factor $\Phi_n$ via $p$-adic valuations

Given real constants $m_0 > 0$ and $m_3 \ge 1$, a $1$-periodic, right-continuous, piecewise-constant step function $\phi : \mathbb{R} \to \mathbb{Z}_{\ge 0}$ vanishing on $[0, \delta)$ for some $\delta > 0$, and a positive integer $n$, the arithmetic cancellation factor $\Phi_n$ is the positive integer

$$
\Phi_n = \prod_{\sqrt{m_0 n} < p \le m_3 n} p^{\phi(n / p)},
$$

where the product runs over all primes $p$ in the interval $(\sqrt{m_0 n}, m_3 n]$.

In hypergeometric irrationality proofs, $\phi(x)$ arises from Legendre's formula $v_p(N!) = \lfloor N/p \rfloor$ (valid for every prime $p > \sqrt{N}$) as a maximum over a permutation orbit $\mathfrak{M}$ (Rhin–Viola) or a minimum over pole indices $k$ (Zudilin) of balanced floor-sum differences $\sum \lfloor c_j x \rfloor - \sum \lfloor c'_j x \rfloor$ with $\sum c_j = \sum c'_j$, guaranteeing $1$-periodicity and nonnegativity.

## Depends on

- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../p-adic-numbers/p-adic-order-integer-additive.md)

## Proof depends on

None.

## Sources

- W. Zudilin, [*Arithmetic of linear forms involving odd zeta values*](https://doi.org/10.5802/jtnb.447), *Journal de Théorie des Nombres de Bordeaux* 16 (2004), no. 1, pp. 251–291 ([arXiv:math/0206176v2](https://arxiv.org/abs/math/0206176v2)), §5 equation (5.6) and §8 equation (8.8).
- G. Rhin and C. Viola, [*The group structure for $\zeta(3)$*](https://doi.org/10.4064/aa97-3-6), *Acta Arithmetica* 97 (2001), no. 3, pp. 269–293, §5.
