# Block triangular form from a product of polynomial Jacobians

Let $K$ be any field, $n\geq 1$, and $H=(H_1,\ldots,H_n)\in K[x_1,\ldots,x_n]^n$. Write $JH$ for the matrix with $(i,j)$ entry $\partial H_i/\partial x_j$. Fix an integer $r\geq 1$, and take $r$ independent tuples $y^{(1)},\ldots,y^{(r)}$, each consisting of $n$ commuting indeterminates. The following conditions are equivalent:

1. In the polynomial ring over $K$ in all $rn$ indeterminates, the matrix product $JH(y^{(r)})\cdots JH(y^{(1)})$ is zero. This says that the strong nilpotency index of $JH$, the least positive length for which such a product vanishes, is at most $r$.
2. Put $m=\min\{r,n\}$. There are a constant matrix $T\in\mathrm{GL}_n(K)$ and positive block sizes $s_1,\ldots,s_m$ with sum $n$ such that $J\widehat H$ for $\widehat H(x)=T^{-1}H(Tx)$ is strictly lower block triangular. In the partition with those row and column sizes, every block on or above the diagonal is zero; the blocks below it need not vanish.

The product in condition 1 is a polynomial identity, not a test restricted to tuples of elements of $K$.

## Depends on

- [Field](../../../rings-and-fields/field.md) and [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md), for a map given by a tuple of formal polynomials over $K$.
- [Jacobian matrix of a regular function](../../polynomial-maps-between-affine-spaces/jacobian.md), for the matrix evaluated at each independent tuple.
- [Linear groups, their centers and finite orders](../../../../GroupTheory/linear-groups/general-linear-groups/centers-and-orders/README.md) and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for the invertible linear change of coordinates.
- De Bondt, Definition 1.2 and the paragraph following it (v3, p. 2), for the indeterminate-tuple definition attributed there to van den Essen and Hubbers and the convention for the index.

## Proof depends on

- De Bondt, Theorem 2.1, (2.1) and its proof (v3, pp. 3–5): the block form for a polynomial matrix of a given strong index; the proof of Corollary 2.2 refines the blocks to the number required in (2.7).
- De Bondt, (2.10) (v3, p. 6): the polynomial chain rule gives $J\widehat H(x)=T^{-1}JH(Tx)T$, relating similarity of the matrix to conjugation of the polynomial map.

## Expansion

Formalize the equivalence of the independent-tuple product and the block form in Corollary 2.2(1)–(2).

## Sources

- Michiel de Bondt, [*The strong nilpotency index of a matrix*](https://doi.org/10.1080/03081087.2013.784282), *Linear and Multilinear Algebra* **62** (2014), no. 4. Locators for [arXiv:1203.6615v3](https://arxiv.org/abs/1203.6615v3): Definition 1.2, p. 2; Corollary 2.2(1)–(2) and (2.7), p. 5; their equivalence and (2.10), p. 6.
