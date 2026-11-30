# The isotypic projection of a complex representation

Let $G$ be a finite group, $\sigma$ an irreducible representation of $G$ on a finite-dimensional complex vector space $V_\sigma$, with
character $\chi$, and $\rho$ a representation of $G$ on a finite-dimensional complex vector space $V$. Then the operator
$$e_\chi = \frac{\dim V_\sigma}{|G|} \sum_{g \in G} \chi(g^{-1})\, \rho(g)$$
on $V$ is an idempotent commuting with every $\rho(g)$, its image is the $\sigma$-isotypic component of $V$ (the sum of the
subrepresentations isomorphic to $V_\sigma$), and it vanishes on every subrepresentation of $V$ with no subrepresentation
isomorphic to $V_\sigma$.

Proof. The operator commutes with $G$ because $\chi$ is a class function. On an irreducible subrepresentation $V'$ it acts, by Schur's
lemma, as a scalar, and computing its trace gives $\frac{\dim V_\sigma}{\dim V'} \langle \chi, \chi_{V'} \rangle$, which by the orthogonality of
irreducible characters is $1$ if $V' \cong V_\sigma$ and $0$ otherwise. Decomposing $V$ into irreducible subrepresentations (Maschke)
gives the claims.

## Depends on

This node has no prerequisites.

## Proof depends on

This node has no prerequisites.

## Sources

- J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42, Springer (1977), §2.6,
  Theorem 8, and §12.2 (cited, not read).
