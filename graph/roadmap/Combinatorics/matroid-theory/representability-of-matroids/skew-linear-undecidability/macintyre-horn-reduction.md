# Macintyre’s reduction from groups to division rings

There is an algorithm taking a multiplicative universal Horn sentence $H$ to a sentence $H'$ of the same form such that $H$ holds in every group if and only if $H'$ holds in every division ring. For each fixed $p$, either zero or a prime, the same equivalence holds with “every division ring” replaced by “every division ring of characteristic $p$.” In the division rings the inverse of zero is zero.

The choice of a *single* test ring works as follows. Fix a finite presentation $G=\langle s_1,\ldots,s_n\mid r_1,\ldots,r_k\rangle$. For a word $w$ in these generators, let $H_w$ be the sentence

$$
\forall s_1\cdots\forall s_n\;\left(\bigwedge_{i=1}^k r_i=1\;\Longrightarrow\;w=1\right).
$$

For each such $p$ there is a division ring $D_p$ of characteristic $p$ such that, for every $w$, the translated sentence $H'_w$ holds in $D_p$ if and only if $w=1$ in $G$. The ring may depend on the presentation and on $p$, but not on $w$. On the group side, assignments satisfying the relators are precisely the possible images of the generators under homomorphisms from $G$; the canonical generators themselves witness failure when $w\ne 1$ in $G$.

## Depends on

- [Multiplicative universal Horn sentences](multiplicative-horn-sentences.md)
- [Finitely presented groups](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)

## Proof depends on

- [Homomorphisms out of a presented group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)

## Expansion

Separate the effective translation of the equations from the construction of the characteristic-$p$ division ring and its distinguished solution of the translated premises. The latter must detect failure of the translated conclusion without changing the ring as the test word varies.

## Sources

- A. Macintyre, “The word problem for division rings”, *The Journal of Symbolic Logic* 38 (1973), no. 3, 428–436, main theorem.
- L. Kühne, R. Pendavingh and G. Yashfe, [“Von Staudt constructions for skew-linear and multilinear matroids”](https://doi.org/10.5070/C63160429), *Combinatorial Theory* 3 (2023), no. 1, article 16; §4.1 and the proof of Theorem 4.1 in §4.2, pp. 12–13 of [arXiv:2012.07361v1](https://arxiv.org/abs/2012.07361v1).
