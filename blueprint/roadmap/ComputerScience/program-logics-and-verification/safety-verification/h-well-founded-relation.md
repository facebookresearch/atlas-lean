# H-well-founded relation

This page defines H-well-foundedness of a binary relation. It is a well-foundedness condition placed on the finite sequences that are homogeneous for the relation, rather than on the relation itself.

**Definition.** Let $R$ be a binary relation on a set $I$. A finite sequence $\langle x_1, \dots, x_n \rangle$ in $I$ is *$R$-homogeneous* (an $R$-decreasing transitive sequence) if $x_j \mathrel{R} x_i$ for all $1 \le i < j \le n$; let $H(R)$ be the set of these sequences. For a sequence $s = \langle x_1, \dots, x_n \rangle$ and an element $x \in I$, the one-step extension $\langle s, x \rangle$ of $s$ is the sequence $\langle x_1, \dots, x_n, x \rangle$. $R$ is *H-well-founded* if $H(R)$ is well-founded under one-step extension in the inductive sense: every property of sequences that holds of a sequence $s \in H(R)$ whenever it holds of all the one-step extensions $\langle s, x \rangle$ of $s$ that lie in $H(R)$ holds of every sequence in $H(R)$.

## Related topics

- [H-closure theorem](h-closure-theorem.md)

## Sources

- S. Berardi, P. Oliva and S. Steila, "Proving termination of programs having transition invariants of height ω", *Proceedings of the 15th Italian Conference on Theoretical Computer Science (ICTCS 2014)*, CEUR Workshop Proceedings 1231, 2014, pp. 237–240, <https://ceur-ws.org/Vol-1231/short1.pdf>, Section 3 (definition of $H(T)$ and of H-well-foundedness).
