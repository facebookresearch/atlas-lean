# The Post correspondence problem reduces to atom-injective CRPQ containment

Let $a$ and $b$ be two distinct letters. There is a computable function that sends each finite list $P$ of [dominoes](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{a, b\}$ that has [nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md) to a finite alphabet $\mathbb A$ and two Boolean [conjunctive regular path queries](crpqs-under-injective-semantics.md) $Q_1$ and $Q_2$ over $\mathbb A$, with $Q_2 \in \mathrm{CRPQ}^{\mathrm{fin}}$, such that $P$ is a [solvable instance of the Post correspondence problem](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md) if and only if $Q_1 \not\subseteq_{a\text{-}inj} Q_2$.

## Expansion

The source builds $Q_1$ and $Q_2$ of very simple shape, with no infinite language on the right-hand side. A good expansion adds and links pages for the construction of $Q_1$ and $Q_2$ from the dominoes, for the direction from a PCP solution to an atom-injective expansion of $Q_1$ that no expansion of $Q_2$ maps to as in [the characterization of containment](atom-injective-containment-through-expansions.md), and for the converse: such an expansion spells out a solution. The simple-path requirement does work there that standard semantics cannot, under which this containment problem is decidable.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [The Post correspondence problem](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)

## Proof depends on

- [Atom-injective containment through atom-injective expansions](atom-injective-containment-through-expansions.md)

## Sources

- Diego Figueira and Miguel Romero, "Conjunctive Regular Path Queries under Injective Semantics", in *Proceedings of the 42nd ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2023)*, ACM, 2023, pp. 231–240, <https://doi.org/10.1145/3584372.3588664>; arXiv:2304.06232v1, proof of Theorem 5.2, sketched in Section 5 and given in full in Appendix D, for instances whose words are all nonempty, in the numbering of that version (not read; unverified).
