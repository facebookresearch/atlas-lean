# A group action is a homomorphism to the symmetric group

Let a group $G$ [act](group-action.md) on a set $X$. For each $g \in G$ the map $x \mapsto g \cdot x$ is a permutation of $X$, and $g \mapsto (x \mapsto g \cdot x)$ is a group homomorphism $G \to \operatorname{Sym}(X)$ to the [symmetric group](../../automorphisms/automorphism-groups/symmetric-group.md) of $X$. Conversely (Milne, p. 57), every homomorphism $\rho \colon G \to \operatorname{Sym}(X)$ arises from the action $g \cdot x = \rho(g)(x)$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Definition 4.1 and equation (18).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAction.toPermHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/End.lean#L184 "MulAction.toPermHom"), in `Mathlib.Algebra.Group.Action.End`.
