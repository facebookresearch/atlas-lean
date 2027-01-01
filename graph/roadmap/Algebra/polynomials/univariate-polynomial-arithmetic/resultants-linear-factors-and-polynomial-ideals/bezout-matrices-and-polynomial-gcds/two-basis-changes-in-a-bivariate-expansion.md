# Two basis changes in a bivariate polynomial expansion

Let $K$ be a field and let $m,n\ge1$ be integers. Take row vectors $U(t),U'(t)$
of ordered bases of $K[t]_{<m}$ and $V(x),V'(x)$ of ordered bases of $K[x]_{<n}$.
These spaces consist of zero and the polynomials of degree below the indicated
bound. Write $U'=UC$ and $V'=VD$, where $C$ and $D$ are the respective
$m\times m$ and $n\times n$ change matrices over $K$.

Every formal polynomial $F\in K[t,x]$ with only terms $t^i x^j$ for
$0\le i<m$ and $0\le j<n$ has unique $m\times n$ coefficient matrices
$A,B$ over $K$ satisfying

$$
F(t,x)=U(t)A V(x)^{\mathsf T}=U'(t)B V'(x)^{\mathsf T}.
$$

They satisfy

$$
A=C B D^{\mathsf T},\qquad
A_{ij}=\sum_{a=0}^{m-1}\sum_{b=0}^{n-1} C_{ia}B_{ab}D_{jb}.
$$

The superscript $\mathsf T$ swaps row and column indices. No symmetry of $F$
or equality of the two degree bounds is required.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Putting each vector's coordinates in a column](../../../../../LinearAlgebra/matrix-algebra/the-coordinate-matrix-of-a-vector-family/putting-each-vector-s-coordinates-in-a-column.md)

## Proof depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md), for coefficient comparison in $K[t][x]$.
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md), for unique coordinates in each of the two polynomial spaces.
- [Inverting a change of basis matrix](../../../../../LinearAlgebra/matrix-algebra/the-coordinate-matrix-of-a-vector-family/inverting-a-change-of-basis-matrix.md), for reversing each basis change independently.

## Expansion

Expand each coefficient of $x^j$ in the $t$ basis before expanding the resulting
coefficient polynomials in the $x$ basis. Track the second index in the double sum.

## Sources

Derived from uniqueness of basis coordinates and the coefficient description of
a polynomial in one variable over a polynomial ring.
