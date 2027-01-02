# Quotient algebras

Let $A$ be an [algebra](algebras-of-a-finite-type.md) of a finite type $\tau$ and $\theta$ a [congruence](congruences-of-an-algebra.md) of $A$. For $a \in A$ write $a/\theta = \{b \in A : (a, b) \in \theta\}$ for its equivalence class. The *quotient algebra* $A/\theta$ is the algebra of type $\tau$ whose universe is the set $\{a/\theta : a \in A\}$ of these classes and whose operations are given by

$$
\omega^{A/\theta}(a_1/\theta, \dots, a_n/\theta) = \omega^A(a_1, \dots, a_n)/\theta
$$

for each operation symbol $\omega$ of arity $n$ and all $a_1, \dots, a_n \in A$. The *natural map* $\nu_\theta \colon A \to A/\theta$ is the map $a \mapsto a/\theta$.

## Remarks

The source's claims beyond the statement above. Burris and Sankappanavar form quotients of algebras of every algebraic type, not only of finite types (Burris and Sankappanavar, Millennium Edition (2012 update), Chapter II, §5, Definition 5.2, p. 36).

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981, [doi:10.1007/978-1-4613-8130-3](https://doi.org/10.1007/978-1-4613-8130-3); read in the authors' [Millennium Edition (2012 update)](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), whose page numbers are used: Chapter II, §5, Definition 5.2, p. 36, and §6, Definition 6.9, p. 45.
