# Hadamard product as a paired diagonal

Let $d\ge1$, let $F,G\in\mathbb C[[z_1,\dots,z_d]]$, and let $H(\boldsymbol z,\boldsymbol y)=F(\boldsymbol z)\,G(\boldsymbol y)$ be their product in $2d$ variables $z_1,\dots,z_d,y_1,\dots,y_d$. Then the [Hadamard product](hadamard-product-of-multivariate-series.md) is the diagonal of $H$ along the pairs $(z_i,y_i)$:

$$[\boldsymbol z^{\boldsymbol k}]\,(F\odot G)=[\boldsymbol z^{\boldsymbol k}\boldsymbol y^{\boldsymbol k}]\,H\qquad(\boldsymbol k\in\mathbb N^d).$$

Equivalently, $F\odot G$ results from $H$ by taking, for $i=1,\dots,d$ in turn, the elementary diagonal in the pair $(z_i,y_i)$ that keeps the terms whose exponents of $z_i$ and $y_i$ agree and then sets $y_i=1$.

## Depends on

- [Hadamard product of multivariate formal power series](hadamard-product-of-multivariate-series.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §2.4.1, elementary diagonals in Definition 2.28 (p. 62 of the authors’ manuscript of the second edition) and the repeated-diagonal expression in Example 2.31 (p. 63 of that manuscript). [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
