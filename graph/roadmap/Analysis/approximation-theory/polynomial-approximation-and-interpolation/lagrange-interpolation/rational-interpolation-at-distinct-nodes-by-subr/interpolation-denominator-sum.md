# The denominator sum over node subsets

Let $K$ be a field, $\ell\ge 0$ an integer and $X\subseteq K$ a set of $\ell+1$ distinct nodes. Prescribe arbitrary values $y_x\in K$ for $x\in X$, including the possibility that all are zero. Fix an integer $0\le j\le\ell$ and put $m=\ell-j$.

The denominator sum is the polynomial

$$
B_j(t)=\sum_{\substack{V\subseteq X\\ |V|=m}}
\frac{\displaystyle\prod_{v\in V}\bigl((v-t)y_v\bigr)}
     {\displaystyle\prod_{v\in V}\prod_{u\in X\setminus V}(v-u)}
\quad\text{in }K[t].
$$

Each divisor is a nonzero scalar, since $v$ and $u$ lie in disjoint sets of distinct nodes. Empty products are $1$. When $m=0$ the sole subset is $\varnothing$ and the sole term is $1$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Subsets of prescribed finite cardinality](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/subsets-of-prescribed-finite-cardinality/subsets-of-prescribed-finite-cardinality.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

None.

## Expansion

Check that the numerator uses $v-t$ and the denominator uses $v-u$ for each ordered pair across the two sets. Verify the empty product convention and that zero data require no division by a value $y_v$.

## Sources

The convention for $B_j$ is that of the [node test](subset-sum-node-test.md). The extension to arbitrary data and all orders is derived here. See the [credits for the selected order](cofactor-identity-at-every-order.md#sources).
