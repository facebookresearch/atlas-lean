# The positive pole of walk generating functions

Let $G$ be a nonnegative real matrix on a nonempty finite set $S$. Assume that for every $i,j\in S$, including $i=j$, there is a walk of positive length from $i$ to $j$ using only positive entries of $G$. Let $\lambda$ be the spectral radius of $G$, and set $F(z)=(I-zG)^{-1}$. For walks of length $n$ from $i$ to $j$, $[z^n]F_{ij}$ gives their total weight, multiplying the entries of $G$ along each walk.

Then $\lambda>0$. All the rational functions $F_{ij}$ have radius of convergence $\rho=1/\lambda$, the least positive zero of $\det(I-zG)$. Each has a simple pole there, with

$$\lim_{z\to\rho}(1-z/\rho)F_{ij}(z)=\phi_{ij}>0.$$

No uniqueness of the pole on $|z|=\rho$ is asserted.

## Depends on

- [Walk length generating functions](walk-length-resolvent.md)

## Proof depends on

- [Rooted circuit generating function](rooted-circuit-logarithmic-derivative.md)
- [Pringsheim's theorem for nonnegative Taylor coefficients](../poles-and-periodicity/pringsheim.md)
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), Cambridge University Press, first edition (2009). Proposition V.6(i), (79)–(80), pp. 337–338 (walk weights and rational entries); Definition V.5, p. 341 (connectivity); Theorem V.7, first paragraph and proof (i)–(iii), especially (86), p. 343, and the spectral-radius identification at the top of p. 344.
