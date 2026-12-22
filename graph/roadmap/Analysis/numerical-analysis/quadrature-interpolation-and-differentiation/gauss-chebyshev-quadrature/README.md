# Gauss–Chebyshev quadrature

For a positive integer $n$ and real polynomial $P$ of degree less than $2n$, its integral for the Chebyshev measure with density $1/\sqrt{1-x^2}$ on $(-1,1)$ equals $(π/n)∑_{j=0}^{n-1}P(\cos((2j+1)π/(2n)))$.

## Idea

The nodes are equally spaced in the angular variable rather than in $x$. This choice integrates every polynomial up to degree $2n-1$ exactly using only $n$ evaluations.

## Statements

- [Exact weighted quadrature at the Chebyshev roots](exact-weighted-quadrature-at-the-chebyshev-roots.md) (`Polynomial.Chebyshev.integral_eq_sumZeroes`)
