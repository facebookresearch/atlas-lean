# A polynomial path gives a Sullivan homotopy

For a positive relative Sullivan source, a polynomial homotopy relative to the base gives a Sullivan cylinder homotopy relative to the same base map.

## Proof sketch

Let $G:M\to A[t,dt]$ be the polynomial homotopy. Send the first endpoint copy of $M$ in its cylinder to the constant map $f_0$, and the second to $G$. Inductively choose every suspension image in $\ker e_0$. The prescribed differential is closed and belongs to that kernel, since at $e_0$ the two endpoint maps agree and the earlier suspension images vanish. The kernel contraction chooses a primitive there. The free mapping property produces a cochain-algebra map $C_B(M)\to A[t,dt]$. Postcomposition with $e_1$ has the required restrictions $f_0,f_1$. Apply the free-generator mapping property to the receiving algebra’s nonnegative subalgebra, then include it into the full receiving algebra; cohomology and kernel calculations retain the full integer-graded complex.

## Depends on

- [Polynomial paths in a cochain algebra](polynomial-path-cochain-algebra.md)
- [Sullivan homotopy relative to the base](../homotopy-and-lifting/source-cochain-algebra-homotopy.md)

## Proof depends on

- [The two polynomial endpoints on cohomology](polynomial-path-endpoint-quasi-isomorphisms.md)
- [An algebraic cylinder for a positive free extension](../cylinders-and-contractible-pairs/sullivan-algebraic-cylinder.md)
- [Maps from a free graded-commutative algebra](../algebra-and-generators/free-graded-algebra-map-extension.md)
- [The nonnegative part of an integer-graded cochain algebra](../algebra-and-generators/nonnegative-cochain-subalgebra.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §3 p283, polynomial homotopies; Proposition 3.2/Definition 3.1 pp283–284, extension using the acyclic difference construction.
