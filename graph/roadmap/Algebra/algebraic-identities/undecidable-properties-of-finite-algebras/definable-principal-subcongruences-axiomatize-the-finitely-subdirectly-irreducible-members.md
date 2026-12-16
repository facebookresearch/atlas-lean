# Definable principal subcongruences axiomatize the finitely subdirectly irreducible members

A *congruence formula* of a type $\tau$ is an existential positive formula $\psi(w, x, y, z)$ such that in every [algebra](algebras-of-a-finite-type.md) $A$ of type $\tau$, $A \models \psi(a, b, c, d)$ implies $(a, b) \in \operatorname{Cg}^A(c, d)$, the [principal congruence](principal-congruences.md) of $(c, d)$. A class $\mathcal C$ of algebras of type $\tau$ has *definable principal subcongruences*, witnessed by congruence formulas $\Gamma$ and $\psi$, if for every $A \in \mathcal C$ and all $a \ne b$ in $A$ there are $c \ne d$ in $A$ with $A \models \Gamma(c, d, a, b)$ and $\operatorname{Cg}^A(c, d) = \{(r, s) \in A^2 : A \models \psi(r, s, c, d)\}$. An algebra $A$ is *finitely subdirectly irreducible* if $\operatorname{Cg}^A(a, b) \cap \operatorname{Cg}^A(a', b')$ is not the identity relation whenever $a \ne b$ and $a' \ne b'$. If a [variety](varieties-of-algebras.md) $\mathcal V$ has definable principal subcongruences witnessed by $\Gamma$ and $\psi$, then an algebra $B \in \mathcal V$ is finitely subdirectly irreducible if and only if $B$ satisfies the sentence

$$\forall a, b, a', b'\, \bigl[(a \ne b \wedge a' \ne b') \to \exists c, d, c', d'\, \bigl[\Gamma(c, d, a, b) \wedge \Gamma(c', d', a', b') \wedge \exists r, s\, [r \ne s \wedge \psi(r, s, c, d) \wedge \psi(r, s, c', d')]\bigr]\bigr].$$

## Depends on

- [Algebras of a finite type](algebras-of-a-finite-type.md)
- [Principal congruences](principal-congruences.md)
- [Varieties of algebras](varieties-of-algebras.md)

## Proof depends on

None.

## Expansion

- Prove that $A \models \Gamma(c, d, a, b)$ implies $\operatorname{Cg}^A(c, d) \subseteq \operatorname{Cg}^A(a, b)$ for a congruence formula $\Gamma$ (stated without proof in Moore, 2015, proof of Corollary 6.2).

## Sources

- Matthew Moore, "The undecidability of the definability of principal subcongruences", *The Journal of Symbolic Logic* 80 (2015), no. 2, 384–432, doi:10.1017/jsl.2014.51; read as arXiv:1301.5588v3, <https://arxiv.org/abs/1301.5588v3>: Sections 1 and 6 and the proof of Corollary 6.2.
