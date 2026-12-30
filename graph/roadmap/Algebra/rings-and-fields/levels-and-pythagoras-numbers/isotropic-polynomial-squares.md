# An isotropic sum of squares represents every polynomial

Let $k$ be a field of characteristic different from $2$, let $t$ be an indeterminate, and let $n$ be a positive integer. Assume there is a tuple $(c_1,\ldots,c_n)\in k^n$, not all zero, such that $\sum_{i=1}^n c_i^2=0$. Then for every $f\in k[t]$ there are $y_1,\ldots,y_n\in k[t]$ with $f=\sum_{i=1}^n y_i^2$.

## Depends on

- [Field](../field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Level of a field or ring](level.md)
- [Level cannot increase along a ring homomorphism](level-under-maps.md)

## Proof

Choose an index $j$ with $c_j\ne0$. Dividing the relation by $c_j^2$ gives $-1=\sum_{i\ne j}(c_i/c_j)^2$. In particular $n\ge2$ and the level of $k$ is at most $n-1$. The inclusion of constants $k\to k[t]$ gives the same upper bound for the level of $k[t]$. Thus there are $a_1,\ldots,a_{n-1}\in k[t]$ with $-1=\sum_{i=1}^{n-1}a_i^2$, padding with zeros if needed.

Given $f\in k[t]$, put $u=(f+1)/2$ and $w=(f-1)/2$. Since $u^2-w^2=f$, we have

$$
f=u^2+\sum_{i=1}^{n-1}(wa_i)^2.
$$

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258, DOI `10.1016/j.jalgebra.2014.11.026`. In arXiv:1303.1005v2, (2.1), p. 3, defines the level and (2.2)(2), p. 4, gives its monotonicity under ring homomorphisms. The proof of Proposition 3.3, p. 6, uses the corresponding isotropic sum-of-squares form to obtain a representation over a Laurent series field; the polynomial case above follows from the displayed difference-of-squares identity.
