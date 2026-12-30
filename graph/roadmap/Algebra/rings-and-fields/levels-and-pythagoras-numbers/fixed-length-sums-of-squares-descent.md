# Sums of a fixed number of squares descend to a valuation ring

Let $A$ be a valuation ring in which $2$ is a unit, with fraction field $K$. Identify $A$ with its image in $K$. For a positive integer $n$ and $R=A$ or $R=K$, let $D_R(n)$ denote the set of elements $x_1^2+\cdots+x_n^2$ with $x_1,\ldots,x_n\in R$. Then for every $n\geq 1$,

$$
D_A(n)=A\cap D_K(n).
$$

In particular, the representation over $A$ may use the same number of squares as the representation over $K$; zero summands are allowed.

## Depends on

- [Commutative ring with identity](../commutative-ring-with-identity.md)
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Finite sums of squares](../sums-of-squares-and-orderable-fields/sum-of-squares.md)

## Proof depends on

- [Representation by regular quadratic forms over valuation rings](regular-quadratic-form-descent.md)

## Proof

The inclusion $D_A(n)\subseteq A\cap D_K(n)$ follows from the inclusion of rings. For the reverse inclusion, the quadratic form $q(x_1,\ldots,x_n)=x_1^2+\cdots+x_n^2$ on $A^n$ has identity matrix and is therefore regular. If $a\in A\cap D_K(n)$, this form represents $a$ over $K$, so the representation criterion gives $a\in D_A(n)$.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/html/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, §2, (2.1) defines $D_K(n)$, (2.2) extends the notation to rings, and (2.2)(4), p. 4, gives the representation criterion applied here to the sum-of-squares form.
