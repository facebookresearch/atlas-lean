# Schauder's theorem on compact adjoints

- [The adjoint of a finite-rank operator is compact](is-compact-operator-adjoint-of-finite-ra.md)
- [Schauder's theorem](is-compact-operator-adjoint.md)
- [Schauder's theorem, iff form](is-compact-operator-adjoint-iff.md)

## The continuous transpose on normed duals

Let $E$ be a Banach space and $F$ a normed space over the same field $\mathbb K$, either $\mathbb R$ or $\mathbb C$. If $T\colon E\to F$ is a compact bounded linear operator, then its continuous transpose

$$
T'\colon F'\longrightarrow E',\qquad T'\varphi=\varphi\circ T,
$$

is compact for the dual norms. Neither space needs an inner product or an identification with its dual.

**Proof.** Write $B_E$ for the closed unit ball of $E$, and let $K$ be the closure of $T(B_E)$ in $F$. Since $T$ is compact, $K$ is compact even if $F$ is not complete. Restrict the functionals in the closed dual unit ball $B_{F'}$ to $K$. Their restrictions are all $1$-Lipschitz, and at each $y\in K$ their values lie in the compact scalar disc of radius $\lVert y\rVert$. By Arzelà–Ascoli, the restrictions form a relatively compact family in $C(K,\mathbb K)$ for the uniform norm.

For $\varphi,\psi\in B_{F'}$, the definition of the dual norm and the density of $T(B_E)$ in $K$ give

$$
\lVert T'\varphi-T'\psi\rVert_{E'}
=\sup_{y\in T(B_E)}\lvert(\varphi-\psi)(y)\rvert
=\lVert\varphi|_K-\psi|_K\rVert_\infty.
$$

Thus every sequence in $T'(B_{F'})$ has a subsequence that is Cauchy in the dual norm. It converges in $E'$, since the scalar field is complete and hence so is $E'$. The image $T'(B_{F'})$ is therefore relatively compact in norm. This proves compactness of the transpose, not merely weak-* compactness of a dual ball.

**Source.** F. Paulin, *Topologie, analyse et calcul différentiel*, preliminary 2008–09 edition, [Proposition 6.47, pp. 217–218](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=217). Paulin states the forward implication with $E$ Banach; the proof uses completeness of $E'$, not of $E$ itself.
