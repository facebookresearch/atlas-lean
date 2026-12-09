# Apéry sequences for $\zeta(2)$

For every natural number $n$, Apéry's denominator sequence $(b_n^{(2)})_{n \ge 0}$ and numerator sequence $(a_n^{(2)})_{n \ge 0}$ for $\zeta(2)$ are defined by

$$
b_n^{(2)} = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n + k}{k} \in \mathbb{Z}_{>0}
$$

and

$$
a_n^{(2)} = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n + k}{k} \left( 2 \sum_{m=1}^{n} \frac{(-1)^{m-1}}{m^2} + \sum_{m=1}^{k} \frac{(-1)^{n + m - 1}}{m^2 \binom{n}{m} \binom{n + m}{m}} \right) \in \mathbb{Q},
$$

where empty sums vanish. The initial values are $b_0^{(2)} = 1$, $b_1^{(2)} = 3$, $b_2^{(2)} = 19$, $b_3^{(2)} = 147$ and $a_0^{(2)} = 0$, $a_1^{(2)} = 5$, $a_2^{(2)} = 125/4$, $a_3^{(2)} = 8705/36$.

Every denominator term $m^2 \binom{n}{m} \binom{n+m}{m}$ in the inner sum is a positive integer because $1 \le m \le k \le n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Apéry, [*Irrationalité de $\zeta(2)$ et $\zeta(3)$*](https://www.numdam.org/item/AST_1979__61__11_0/), *Astérisque* 61 (1979), pp. 11–13, p. 11.
- A. van der Poorten, [*A proof that Euler missed … Apéry's proof of the irrationality of $\zeta(3)$*](https://doi.org/10.1007/BF03028234), *The Mathematical Intelligencer* 1 (1979), no. 4, pp. 195–203, §9, p. 201.
