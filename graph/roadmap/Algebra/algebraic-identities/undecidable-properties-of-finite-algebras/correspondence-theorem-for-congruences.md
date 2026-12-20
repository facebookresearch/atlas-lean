# The congruences of a quotient algebra correspond to the congruences above its kernel

Let $A$ be an [algebra](algebras-of-a-finite-type.md) of a finite type and $\theta$ a [congruence](congruences-of-an-algebra.md) of $A$, with [quotient algebra](quotient-algebras.md) $A/\theta$. For a congruence $\varphi$ of $A$ with $\theta \subseteq \varphi$, let

$$
\varphi/\theta = \{(a/\theta, b/\theta) : (a, b) \in \varphi\}.
$$

Then $\varphi/\theta$ is a congruence of $A/\theta$, and the map $\varphi \mapsto \varphi/\theta$ is a bijection from the set of congruences $\varphi$ of $A$ with $\theta \subseteq \varphi$ onto the set of congruences of $A/\theta$, such that $\varphi \subseteq \psi$ if and only if $\varphi/\theta \subseteq \psi/\theta$, for all congruences $\varphi$ and $\psi$ of $A$ that contain $\theta$.

## Remarks

Burris and Sankappanavar define $\varphi/\theta$ as above and show that it is a congruence of $A/\theta$ (Burris and Sankappanavar, Chapter II, §6, Definition 6.13 and Lemma 6.14, p. 47). Their Correspondence Theorem states that $\varphi \mapsto \varphi/\theta$ is a lattice isomorphism from the interval $[\theta, \nabla_A]$ of the congruence lattice of $A$ onto the congruence lattice of $A/\theta$; its printed proof shows that the map is injective, that it is onto (a congruence $\psi$ of $A/\theta$ is $\varphi/\theta$ for $\varphi$ the kernel of the composite of the natural maps $A \to A/\theta \to (A/\theta)/\psi$), and that it preserves and reflects inclusion (Chapter II, §6, Theorem 6.20, pp. 49–50). The page states the isomorphism of the inclusion orders.

## Depends on

- [Algebras of a finite type](algebras-of-a-finite-type.md)
- [Congruences of an algebra](congruences-of-an-algebra.md)
- [Quotient algebras](quotient-algebras.md)

## Proof depends on

- [Is Algebra Congruence ker](is-algebra-congruence-ker.md)

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981, [doi:10.1007/978-1-4613-8130-3](https://doi.org/10.1007/978-1-4613-8130-3); read in the authors' [Millennium Edition (2012 update)](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), whose page numbers are used: Chapter II, §6, Definition 6.13 and Lemma 6.14, p. 47, and Theorem 6.20 with its proof, pp. 49–50.
