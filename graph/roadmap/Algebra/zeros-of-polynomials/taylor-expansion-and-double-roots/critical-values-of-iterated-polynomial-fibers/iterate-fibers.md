# Fibers of a composition iterate

For a nonconstant polynomial $\varphi\in K[X]$ over a field $K$, start with $\varphi^{\circ0}(X)=X$ and form the composition iterates $\varphi^{\circ(n+1)}=\varphi\circ\varphi^{\circ n}$. With an indeterminate $t$, write

$$\Phi_n(X,t)=\varphi^{\circ n}(X)-t.$$

At a specified value $t_0$, the roots in $X$ are the solutions of $\varphi^{\circ n}(X)=t_0$. The superscript denotes repeated substitution, not an ordinary power of a polynomial.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Field](../../../rings-and-fields/field.md)
- [Composition of regular functions](../../../polynomials/polynomial-maps-between-affine-spaces/comp.md), for substitution in one variable.

## Proof depends on

None; this is a definition.

## Expansion

Define the parameter-dependent polynomial by successive substitution as in Aitken–Hajir–Maire, (1.1), p. 856.

## Sources

- W. Aitken, F. Hajir and C. Maire, [IMRN 2005, no. 14, 855–880](https://doi.org/10.1155/IMRN.2005.855), (1.1) and the preceding definition of composition iterates, p. 856.
