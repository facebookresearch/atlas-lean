# Direct products of algebras

Let $\tau$ be a finite type and $(A_i)_{i \in I}$ a family of [algebras](algebras-of-a-finite-type.md) of type $\tau$, indexed by a set $I$. The *direct product* $\prod_{i \in I} A_i$ is the algebra of type $\tau$ whose universe is the set of all functions $a$ on $I$ with $a(i) \in A_i$ for every $i \in I$, and whose operations are defined coordinatewise: for each operation symbol $\omega$ of arity $n$ and all $a_1, \dots, a_n \in \prod_{i \in I} A_i$,

$$
\omega^{\prod_i A_i}(a_1, \dots, a_n)(i) = \omega^{A_i}\bigl(a_1(i), \dots, a_n(i)\bigr) \qquad (i \in I).
$$

For $j \in I$, the *projection* $\pi_j \colon \prod_{i \in I} A_i \to A_j$ is the map $a \mapsto a(j)$. When $I$ is empty, the direct product has exactly one element, the empty function.

## Remarks

Burris and Sankappanavar define the direct product of an indexed family of algebras with the coordinatewise operations, take the empty product to be the one-element algebra whose universe is $\{\varnothing\}$, and define the projection maps (Burris and Sankappanavar, Chapter II, §7, Definition 7.8, p. 53).

## Depends on

- [Algebras of a finite type](algebras-of-a-finite-type.md)

## Proof depends on

None.

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981, [doi:10.1007/978-1-4613-8130-3](https://doi.org/10.1007/978-1-4613-8130-3); read in the authors' [Millennium Edition (2012 update)](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), whose page numbers are used: Chapter II, §7, Definition 7.8, p. 53.
