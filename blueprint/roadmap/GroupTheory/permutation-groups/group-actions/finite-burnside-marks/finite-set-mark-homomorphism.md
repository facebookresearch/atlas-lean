# The mark homomorphism of finite group actions

For a finite group $G$, let $A(G)$ denote the Grothendieck ring of finite
left $G$-sets, with disjoint union and Cartesian product. Write $C(G)$ for
the ring of integer-valued functions on conjugacy classes of subgroups of
$G$, with pointwise operations. The mark homomorphism is the unital ring map
$$
m_G:A(G)\longrightarrow C(G),\qquad m_G([X])([H])=|X^H|.
$$
For a homomorphism $\alpha:K\to G$ of finite groups, restriction of an action
along $\alpha$ corresponds to pullback of functions along
$[L]\mapsto[\alpha(L)]$. That is, for $L\leq K$ the mark of $\alpha^*X$ at
$L$ is the mark of $X$ at the image subgroup $\alpha(L)$.

## Proof sketch

Translation by $g$ bijects $X^H$ with $X^{gHg^{-1}}$. Taking fixed points
commutes with finite disjoint unions and Cartesian products for the diagonal
action; the one-point trivial action has every mark equal to $1$. These
identities give the ring map on group completion. An element is fixed in
the restricted $K$-action by all of $L$ exactly when all of $\alpha(L)$
fix it. This proves the formula without requiring $\alpha$ to be injective.

## Depends on

- [Action of a monoid or a group on a set](../group-action.md)

## Sources

- Stefan Schwede, *Lectures on Equivariant Stable Homotopy Theory*, 19 October 2026 — [checked edition](https://www.math.uni-bonn.de/~schwede/equivariant.pdf), §6, the Burnside-ring restriction construction and Theorem 6.16, pp. 65–68; fixed-point counting map immediately before Proposition 6.17, p. 68.
