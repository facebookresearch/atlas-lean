# A polynomial sum of rational squares has a polynomial representation of the same length

Let $k$ be a field of characteristic different from $2$, let $t$ be an indeterminate, and let $k(t)$ be the fraction field of $k[t]$. For every integer $m\ge1$ and every $f\in k[t]$, if $f$ is a sum of $m$ squares in $k(t)$, then it is a sum of $m$ squares in $k[t]$. Zero summands are allowed. The converse follows from the inclusion $k[t]\subseteq k(t)$.

## Depends on

- [Field](../field.md)
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Finite sums of squares](../sums-of-squares-and-orderable-fields/sum-of-squares.md)

## Proof depends on

- [Every element of the fraction field is a quotient of embedded elements](../integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof

For $m$-tuples write $x\cdot y=\sum_{i=1}^m x_i y_i$ and $Q(x)=x\cdot x$. If a nonzero tuple $w$ over $k$ satisfies $Q(w)=0$, choose a tuple $v$ over $k$ with $w\cdot v=1$ by taking a single nonzero coordinate at an index where $w$ is nonzero. Put $v_0=v-\frac{Q(v)}2w$. Then $Q(v_0)=0$ and $w\cdot v_0=1$, so $Q(v_0+\frac f2w)=f$ gives a polynomial representation.

Otherwise $Q$ has no nonzero zero over $k$. Among rational representations of $f$, choose one with a nonzero common denominator $b\in k[t]$ of least degree. Divide the numerator of each coordinate by $b$, cancelling successive leading terms, and write the representing tuple as $h+r/b$. Here $h$ and $r$ are polynomial tuples, and every nonzero coordinate of $r$ has degree less than $\deg b$. If $r=0$, the tuple is already polynomial. Otherwise, put $\lambda=f-Q(h)$. Expanding $Q(h+r/b)=f$ gives

$$
Q(r)=bc,\qquad c=b\lambda-2h\cdot r.
$$

If $d$ is the largest degree of a nonzero coordinate of $r$, the coefficient of $t^{2d}$ in $Q(r)$ is the sum of squares of the leading coefficients at degree $d$. It is nonzero by the assumption on $Q$. Thus $c\ne0$ and $\deg c=2d-\deg b<\deg b$. But

$$
Q(h-\lambda r/c)=Q(h)+\frac{\lambda}{c}(b\lambda-2h\cdot r)=f.
$$

This is a representation with common denominator $c$, contradicting the minimality of $\deg b$. Hence $r=0$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, see (2.2)(3), p. 4, which invokes the Cassels–Pfister theorem (Lam, Theorem IX.1.3) to obtain equality of the level and Pythagoras number for $k[t]$ and $k(t)$. The fixed-length statement used for those consequences is proved above by denominator descent in the case where $Q$ has no nonzero zero.
