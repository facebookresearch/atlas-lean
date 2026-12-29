# Coefficients of the equilibrium polynomial

Let $d\ge 2$ be an integer, $q$ a real number and $(a_k)_{k\ge 0}$ and
$(b_k)_{k\ge 0}$ real payoff sequences. Write $c_k$ for the coefficient of
$t^k$ in their [equilibrium polynomial](../equilibrium-poly.md) with parameter $q$.
The first two coefficients are

$$c_0=-q b_0,\qquad c_1=(q-1)(a_0-b_0)-q(d-1)b_1.$$

For $2\le k\le d-1$ (an empty range for $d=2$),

$$c_k=q a_{k-2}\binom{d-1}{k-2}+(q-1)(a_{k-1}-b_{k-1})\binom{d-1}{k-1}-q b_k\binom{d-1}{k}.$$

The remaining coefficients are

$$c_d=(q-1)(a_{d-1}-b_{d-1})+q(d-1)a_{d-2},\qquad c_{d+1}=q a_{d-1},\qquad c_k=0\quad(k>d+1).$$

## Sources

- Manh Hong Duong and The Anh Han, *On equilibrium properties of the replicator–mutator equation in deterministic and random games*, arXiv:1904.09805v2 (2019), published in [*Dynamic Games and Applications* 10, 641–663](https://doi.org/10.1007/s13235-019-00338-8), Section 2.3, equations (17)–(18) (not read; unverified)
