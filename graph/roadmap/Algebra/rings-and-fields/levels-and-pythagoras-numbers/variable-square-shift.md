# Adding the variable square raises the square count by one in the anisotropic range

Let $k$ be a field of characteristic different from $2$, let $t$ be an indeterminate, and let $k(t)$ be the fraction field of $k[t]$. Write $s(k)$ for the least number of squares needed to represent $-1$ in $k$, or $\infty$ if there is no such representation. For every integer $n\ge1$ with $n+1\le s(k)$ and every nonzero $a\in k$, the element $a$ is a sum of $n$ squares in $k$ if and only if $t^2+a$ is a sum of $n+1$ squares in $k(t)$. Zero summands are allowed, and every finite integer is at most $\infty$.

## Depends on

- [Field](../field.md)
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Finite sums of squares](../sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [Level of a field or ring](level.md)

## Proof depends on

- [A polynomial sum of rational squares has a polynomial representation of the same length](fixed-length-polynomial-representation.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Level of a field or ring](level.md)

## Proof

Adding the square $t^2$ proves the forward implication. For the converse, the fixed-length representation theorem writes $t^2+a$ as a sum of $n+1$ polynomial squares. A sum of $n+1$ squares of constants can vanish only when all the constants vanish: dividing a nontrivial vanishing sum by one of its nonzero squares would express $-1$ as a sum of $n$ squares. Therefore the highest-degree terms of the polynomial squares cannot cancel. Since the sum has degree two, all the polynomials have degree at most one.

Write the polynomials as $u_i t+v_i$ for $1\le i\le n+1$, and let $u$ and $v$ be their coefficient tuples in $k^{n+1}$. For such tuples use the dot product $x\cdot y=\sum_{i=1}^{n+1} x_i y_i$. Comparing coefficients gives

$$
u\cdot u=1,\qquad u\cdot v=0,\qquad v\cdot v=a.
$$

Let $e_1=(1,0,\ldots,0)$ and choose $\varepsilon\in\{1,-1\}$ with $1-\varepsilon u_1\ne0$, which is possible since the characteristic is not $2$. Put $w=u-\varepsilon e_1$. Then $w\cdot w=2(1-\varepsilon u_1)\ne0$. The map

$$
R(x)=x-2\frac{x\cdot w}{w\cdot w}w
$$

preserves the dot product by expansion and sends $u$ to $\varepsilon e_1$. Thus $R(v)$ has first coordinate zero and satisfies $R(v)\cdot R(v)=a$. Its last $n$ coordinates give the required representation of $a$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, see (2.1), p. 3, for the level and (2.2)(5), p. 4, for the comparison attributed to Lam, Theorem IX.2.1. The proof above treats the range $n+1\le s(k)$ used for the lower bounds.
