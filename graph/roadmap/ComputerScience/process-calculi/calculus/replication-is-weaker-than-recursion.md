# Busi–Gabbrielli–Zavattaro: replication versus recursion

Replication and recursion are not interchangeable: in the restriction-free fragment, termination is decidable for replication but undecidable once recursion is allowed.

**Theorem (Busi, Gabbrielli and Zavattaro, 2009).** Consider CCS (and the pi-calculus) without the restriction operator, in two variants: one in which infinite behaviour is provided by replication $!P$, and one in which it is provided by guarded recursive definitions. Then the problem of deciding, for a given process, whether all its computations terminate is decidable in the replication-based variant and undecidable in the recursion-based variant. Consequently there is no encoding of the recursion-based calculus into the replication-based one that preserves and reflects termination, so with respect to termination replication is strictly less expressive than recursion.

## Expansion

A formalization needs both variants with their reduction semantics, the termination predicate, and two results. Decidability for replication uses a well-structured transition system argument: configurations are multisets ordered by inclusion, the ordering is a well-quasi-order by Dickson's lemma, and the transition relation is monotone, so termination is decidable by backward reachability.

Undecidability for recursion is a reduction from the halting problem for two-counter machines, encoding counters by parallel components and zero tests by the recursive definitions.

Key unstated prerequisites needed before this node is ready for formalization:

- Both calculi without restriction, with replication and with guarded recursion, and their reduction semantics.
- Well-structured transition systems with Dickson's lemma, giving decidability of termination for replication.
- An encoding of two-counter machines in the recursion-based calculus.

## Depends on

- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)

## Proof depends on

- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)
- [Strong barbed bisimilarity](strong-free-channel-barbed-bisimilarity/barbed-bisimilar.md)
- [Existential abstraction of a labelled transition system](../existential-abstraction-of-labelled-transition-s/exists-abs.md)

## Sources

- N. Busi, M. Gabbrielli and G. Zavattaro, On the expressive power of recursion, replication and iteration in process calculi, Mathematical Structures in Computer Science 19(6) (2009), 1191–1222, [https://doi.org/10.1017/s096012950999017x](https://doi.org/10.1017/s096012950999017x) (main theorems).
