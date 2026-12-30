# Representation by regular quadratic forms over valuation rings

Let $A$ be a valuation ring with fraction field $K$, so for each nonzero $c\in K$ at least one of $c$ and $c^{-1}$ belongs to $A$. Assume $2$ is a unit in $A$. Let $r$ be a positive integer and let $q$ be a regular quadratic form on $A^r$: in coordinates, $q(x)=x^{\mathsf T}Mx$ for a symmetric $r\times r$ matrix $M$ over $A$ whose determinant is a unit. Write $q_K$ for the same form evaluated on $K^r$. Then for every $a\in A$,

$$
(\exists x\in A^r,\ q(x)=a)\quad\Longleftrightarrow\quad(\exists x\in K^r,\ q_K(x)=a).
$$

In rank zero, both forms represent only $0$.

## Depends on

- [Commutative ring with identity](../commutative-ring-with-identity.md)
- [Integral domain](../domain.md)
- [Field](../field.md)
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)

## Proof depends on

- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)

## Proof

The forward implication is scalar extension. For the reverse implication, take $x\in K^r$ with $q_K(x)=a$. If $x\in A^r$ there is nothing to do. Otherwise choose a nonzero coordinate $c=x_j$ such that $x_i/c\in A$ for every coordinate $i$. Such a coordinate exists because the modules $x_iA$ are linearly ordered by inclusion: for any two nonzero coordinates the valuation-ring property puts one of their two ratios in $A$. Set $t=c^{-1}$ and $y=tx$. Then $t$ is a nonunit of $A$, $y\in A^r$, $y_j=1$, and $q(y)=t^2a$.

Write $b(u,v)=q(u+v)-q(u)-q(v)$ for the polar form, also evaluated over $K$ when needed. Since $2M$ is invertible over $A$, the vector $z=(2M)^{-1}e_j$, where $e_j$ is the $j$th standard basis vector, satisfies $b(y,z)=1$. Put $v=y+tz$ and $d=1+t(a+q(z))$. The element $d$ is a unit because it reduces to $1$ in the residue field. Direct expansion gives $q(v)=td\ne 0$ and $b(x,v)=1+2ta$. The vector

$$
w=x-\frac{b(x,v)}{q(v)}v
 =\frac{q(z)-a}{d}y-\frac{1+2ta}{d}z
$$

belongs to $A^r$. The identity $q_K(x-\lambda v)=q_K(x)-\lambda b(x,v)+\lambda^2q(v)$ for $\lambda\in K$ gives $q(w)=a$ on taking $\lambda=b(x,v)/q(v)$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/html/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, §2, (2.2)(4), p. 4, states the representation criterion and attributes it to Colliot-Thélène and Kneser.
