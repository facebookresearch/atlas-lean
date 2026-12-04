# Sullivan homotopy relative to the base

Let $M$ be a positive relative ordered free extension of $B$, and let $f_0,f_1:M\to A$ be cochain-algebra maps agreeing with $v:B\to A$. A Sullivan homotopy relative to $v$ is a cochain-algebra map $H:C_B(M)\to A$ with $Hi_0=f_0$ and $Hi_1=f_1$. Existence of such a homotopy is independent of the chosen cylinder differential. This is the free-cylinder homotopy of Sullivan's Definition 3.1.

The same definition and cylinder-choice independence allow an integer-graded commutative receiving cochain algebra $A$. The positive relative source cylinder is unchanged; degree-preserving maps may land in that larger receiving algebra.

## Proof sketch

The two endpoint maps together give the map on the two copies amalgamated over $B$. A homotopy extends that map over the suspension coordinates and their differential equations. Precomposition by the endpoint-preserving cylinder choice isomorphism transports such extensions between choices, proving independence.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)

- [An algebraic cylinder for a positive free extension](../cylinders-and-contractible-pairs/sullivan-algebraic-cylinder.md)
- [Maps of commutative cochain algebras](../algebra-and-generators/commutative-cochain-algebra-map.md)

## Proof depends on

- [Changing the choices in a Sullivan cylinder](../cylinders-and-contractible-pairs/sullivan-cylinder-choice-isomorphism.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Definition 3.1 and the preceding choice-independence remark p284.
