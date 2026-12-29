# Paley's first construction

Let $F$ be a finite field of odd characteristic with $q$ elements, where $q\equiv 3\pmod 4$.
Write $\chi$ for its quadratic character, equal to $0$ at zero, $1$ on nonzero squares and
$-1$ on nonsquares. Index the rows and columns of $H$ by $F$ and one extra symbol $\infty$.
Put $H_{\infty x}=H_{x\infty}=1$ for every index $x$, including $\infty$. For $x,y\in F$ put

$$
H_{xy}=\begin{cases}-1&x=y,\\ \chi(y-x)&x\ne y.\end{cases}
$$

Then $H$ is a [Hadamard matrix](../../../LinearAlgebra/special-matrices/hadamard-and-complex-hadamard-matrices/hadamard-matrices/is-hadamard-matrix-iff-is-hadamard.md)
of order $q+1$: its entries are signs and $HH^T=H^TH=(q+1)I$, where $I$ is the identity.

## Sources

- R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. 12 (1933), 311–320.
- D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004.
- J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, 2nd ed., Cambridge University Press, 2001.
- M. Hall, *Combinatorial Theory*, 2nd ed., Wiley, 1986.
