# A finitely generated group admits a left-invariant mean if and only if it satisfies the Følner condition

Let $G$ be a finitely generated group. Then $G$ admits a left-invariant mean if and only if $G$ satisfies the Følner condition: for every finite $K\subseteq G$ and every $\varepsilon>0$ there is a finite non-empty $F\subseteq G$ with $|sF\mathbin{\triangle}F|<\varepsilon|F|$ for all $s\in K$. Equivalently, for a finite generating set $S$ there are finite non-empty sets $F_n$ with $|\partial^S_rF_n|/|F_n|\to0$ for every $r$, where $\partial^S_rF$ is the set of points outside $F$ within word distance $r$ of $F$. This boundary form is a right-translation Følner condition; it is equivalent to the left one as an existence statement, via $F\mapsto F^{-1}$.

## Depends on

- [Left-invariant mean on a group](left-invariant-mean.md)
- [Amenable group (Følner condition)](is-amenable.md)
- [Finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Separate the passage from Følner sets to a left-invariant finitely additive probability measure on all subsets of $G$, which is Mathlib's [`IsFoelner.amenable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/FoelnerFilter.lean#L196 "IsFoelner.amenable") for $G$ acting on itself with counting measure; the bridge from such a measure to a left-invariant mean by integrating bounded functions; the converse, from a mean to Følner sets, by weak-* approximation by finitely supported probability densities and the Namioka trick; and the comparison of the boundary formulation with the symmetric-difference formulation.

## Sources

- Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester 2019 (version of July 30, 2019), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), Outlook 2.1.14 (referring to the literature for the equivalence).
