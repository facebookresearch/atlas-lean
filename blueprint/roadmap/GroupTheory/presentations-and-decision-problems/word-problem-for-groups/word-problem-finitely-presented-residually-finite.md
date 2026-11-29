# Finitely presented residually finite groups have solvable word problem

Let $G = \langle a_1, \dots, a_n \mid r_1, \dots, r_m \rangle$ be a finitely presented group that is [residually finite](../../geometric-group-theory/branch-and-thompson-groups/just-infinite-groups/is-residually-finite.md), and let $\varphi$ be the canonical surjection from the free group on $a_1, \dots, a_n$ onto $G$. Then the [word problem](word-problem-solvable.md) is solvable for $\varphi$: some algorithm decides, given a word $w$ in the $a_i^{\pm 1}$, whether $w$ represents $1$ in $G$. The algorithm is uniform: a single algorithm takes the finite presentation and the word as input and answers correctly whenever the presented group is residually finite.

## Depends on

- [Finitely presented group](../finitely-presented-group.md)
- [Residually finite groups](../../geometric-group-theory/branch-and-thompson-groups/just-infinite-groups/is-residually-finite.md)
- [Solvable word problem](word-problem-solvable.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Separate effective enumeration of consequences of the relators and of maps to finite groups; prove termination of their interleaving under the residual-finiteness promise. No algorithm deciding whether an arbitrary presentation is residually finite is asserted.

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, *Decision problems for 3-manifolds and their fundamental groups*, [arXiv:1405.6274](https://arxiv.org/abs/1405.6274), Lemma 4.3 and its proof.
