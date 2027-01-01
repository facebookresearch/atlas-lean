# The ceiling-minimum upper bound for product spans

Let $K\subseteq L$ be commutative fields such that the minimal polynomial over $K$ of every element of $L$ algebraic over $K$ has no repeated roots in a splitting field. Fix positive integers $r,s\leq\dim_K L$. For each intermediate field $K\subseteq H\subseteq L$ of finite degree $h=[H:K]=\dim_K H$, set

$$
c_H=h\left(\left\lceil\frac rh\right\rceil+\left\lceil\frac sh\right\rceil-1\right),
$$

where $\lceil x\rceil$ is the least integer at least $x$. Let $m$ be the least of these values; they form a nonempty set of positive integers because $H=K$ is allowed. There exist $K$-subspaces $A,B\subseteq L$ of dimensions $r,s$, respectively, such that the $K$-span of all products $ab$ with $a\in A$ and $b\in B$ has dimension at most $m$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Degree of a field extension](../degree-of-a-field-extension.md)
- [Algebraic element](../algebraic-element-and-algebraic-extension.md)
- [Minimal polynomial of an algebraic element](../minimal-polynomial.md)
- [Separable extension](../../separable-and-purely-inseparable-extensions/separable-extension.md)

## Proof depends on

- [Small product spans via simple subextensions](small-products-via-simple-subextensions.md)
- [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)

## Sources

- Shalom Eliahou, Michel Kervaire and Cédric Lecouvey, *On the product of vector spaces in a commutative field extension*, *Journal of Number Theory* 129 (2009), 339–348, DOI 10.1016/j.jnt.2008.06.004; arXiv:0802.4186v1, §4, p. 5, proof of the upper inequality in Theorem 1.1.
