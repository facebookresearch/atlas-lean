# Coefficients of walk generating functions for a primitive matrix

Let $G$ be a nonnegative real matrix on a nonempty finite set. Assume it is primitive: there is an integer $k\ge1$ for which every entry of $G^k$ is positive. Write $\lambda>0$ for its spectral radius, $\rho=1/\lambda$ and $F(z)=(I-zG)^{-1}$. For positive right and left eigenvectors $Gu=\lambda u$ and $v^{\mathsf T}G=\lambda v^{\mathsf T}$, set $\phi_{ij}=u_i v_j/(v^{\mathsf T}u)$.

For each $i,j$, the entry $F_{ij}$ has just one pole of smallest modulus, at $\rho$, and its expansion there is

$$F_{ij}(z)=\frac{\phi_{ij}}{1-\lambda z}+O(1)\qquad(z\to\rho).$$

There is a real $\eta$ with $0\le\eta<\lambda$ such that

$$(G^n)_{ij}=[z^n]F_{ij}(z)=\phi_{ij}\lambda^n+O(\eta^n)\qquad(n\to\infty),\qquad \phi_{ij}>0.$$

## Depends on

- [Walk length generating functions](walk-length-resolvent.md)

## Proof depends on

- [The positive pole of walk generating functions](perron-pole-for-walks.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
- [Rooted circuit generating function](rooted-circuit-logarithmic-derivative.md)
- [Meromorphic coefficient expansion on a disc](../poles-and-periodicity/meromorphic-disc-coefficients.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), Cambridge University Press, first edition (2009). Equation (79) and Proposition V.6(i), pp. 337–338; Definitions V.5–V.6 and the path-length congruence, p. 341, and Note V.31(ii), p. 342 (positive-power criterion); Theorem V.7, second paragraph, p. 343 (unique dominant pole and coefficient estimate), and (iv)–(vi), pp. 344–345; Lemma V.1, (91), pp. 346–347 (normalised pole coefficient).
- [Authors’ errata](https://ac.cs.princeton.edu/errata/), entries for (87) on p. 344 and (90) on p. 345.
