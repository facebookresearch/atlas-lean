# The coprime representation numbers of a positive definite form

Let $q(m, n) = a m^2 + b m n + c n^2$ with integers $a > 0$ and $b^2 - 4ac < 0$, and let $r^*_q(k)$ be the number of $(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}$
with $\gcd(m, n) = 1$ and $q(m, n) = k$. Then for $\operatorname{Re} s > 1$ the series $\sum_k r^*_q(k) k^{-s}$ converges absolutely, and

$$\zeta(2s) \Bigl(a^{-s} + \sum_{k \ge 1} r^*_q(k) k^{-s}\Bigr) = a^{-s} \zeta(2s) + \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} q(m, n)^{-s}.$$

The argument (recomputed). Grouping the coprime pairs by the value $q(m, n)$, $\sum_k r^*_q(k) k^{-s}$ is the sum of $q(m, n)^{-s}$ over the coprime
$(m, n)$ with $n \ge 1$, which converges absolutely by [the lattice sums of a positive definite form](positive-definite-form-lattice-sums.md). By the same page,
$a^{-s}$ plus this sum is half the coprime lattice sum, $\zeta(2s)$ times the coprime lattice sum is the full lattice sum over $(m, n) \ne (0, 0)$, and half
the full lattice sum is $a^{-s} \zeta(2s) + \sum_{n \ge 1} q(m, n)^{-s}$.

## Proof depends on

- [Lattice sums of a positive definite binary form](positive-definite-form-lattice-sums.md)

## Sources

- Recomputed from Oesterlé's (1.3.1) and (1.3.2), Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (p. 312), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
