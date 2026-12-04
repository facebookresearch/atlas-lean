# Polynomial paths in a cochain algebra

For an integer-graded commutative rational cochain algebra $A$, put $A[t,dt]=A\otimes I_{\mathrm{alg}}$. The endpoint maps $e_0,e_1:A[t,dt]\to A$ evaluate $t$ at 0 and 1 and kill $dt$. A polynomial homotopy between $f_0,f_1:M\to A$ is a cochain-algebra map $M\to A[t,dt]$ with these endpoint restrictions. Relative to a base map, require its restriction on the base to be the constant polynomial map.

## Proof sketch

Use the signed cochain tensor product with the interval algebra. Its two evaluation maps are tensor products of the identity of $A$ and the interval evaluations. Cochain-algebra maps and their compositions with the two endpoints define the displayed notion, including the fixed-base condition.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)
- [The tensor product of commutative cochain algebras](../cylinders-and-contractible-pairs/graded-tensor-cochain-algebra.md)
- [The polynomial interval cochain algebra](polynomial-interval-cochain-algebra.md)
- [Maps of commutative cochain algebras](../algebra-and-generators/commutative-cochain-algebra-map.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §3 p283, polynomial path form of algebraic homotopy.
