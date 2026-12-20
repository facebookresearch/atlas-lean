# Anisotropic sums of squares descend from rational functions to polynomials

Let $k$ be a field of characteristic different from $2$, let $t$ be an indeterminate, and let $n$ be a positive integer. Assume the sum of $n$ squares is anisotropic over $k$: if $c_1,\ldots,c_n\in k$ satisfy $\sum_{i=1}^n c_i^2=0$, then every $c_i$ is zero. If $f\in k[t]$ satisfies $f=\sum_{i=1}^n x_i^2$ in the fraction field $k(t)$ for some $x_1,\ldots,x_n\in k(t)$, then there exist $y_1,\ldots,y_n\in k[t]$ such that $f=\sum_{i=1}^n y_i^2$ in $k[t]$.

## Depends on

- [Field](../field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)

## Proof depends on

- [Every element of the fraction field is a quotient of embedded elements](../integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md)

## Proof

For an $n$-tuple $z$ over $k(t)$, write $Q(z)=\sum_{i=1}^n z_i^2$. Among representations $f=Q(a/d)$ with $a=(a_1,\ldots,a_n)\in k[t]^n$ and $0\ne d\in k[t]$, choose one with $\deg d$ minimal. Here division by $d$ is coordinatewise. Such a representation exists by taking a common denominator. If $d$ is constant, the coordinates of $a/d$ are polynomials.

Otherwise divide each $a_i$ by $d$, writing $a_i=db_i+r_i$ with $r_i=0$ or $\deg r_i<\deg d$. Let $b=(b_1,\ldots,b_n)$ and $r=(r_1,\ldots,r_n)$. If $r=0$, then $a/d=b$ and we are done. If $r\ne0$, let $m$ be the largest degree of a nonzero $r_i$. The coefficient of $t^{2m}$ in $S=Q(r)$ is the sum of squares of the coefficients of $t^m$ in the $r_i$. This coefficient tuple is nonzero, so anisotropy gives $S\ne0$ and $\deg S=2m<2\deg d$.

Set $u=f-Q(b)$ and $B=\sum_{i=1}^n b_i r_i$. Expanding $d^2 f=Q(db+r)$ gives $d^2u=2dB+S$. Thus $e=S/d$ is a nonzero polynomial, $du=2B+e$, and $\deg e<\deg d$. Now

$$
Q(b-u r/e)=Q(b)-\frac{2uB}{e}+\frac{u^2S}{e^2}=Q(b)+\frac{u(du-2B)}{e}=f.
$$

This is a representation with common denominator $e$, contradicting the minimality of $\deg d$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258, DOI `10.1016/j.jalgebra.2014.11.026`. In arXiv:1303.1005v2, (2.2)(3), p. 4, records the Pythagoras-number consequence of the Cassels–Pfister theorem and points to Lam, Theorem IX.1.3. The argument above proves the fixed-length anisotropic case directly.
