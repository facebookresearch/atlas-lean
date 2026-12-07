# Existence of an Aronszajn tree

There is an [Aronszajn tree](aronszajn-trees/aronszajn-tree.md): a tree of height $\omega_1$ all of whose levels are countable and which has no uncountable branch.

## Remarks

The theorem contrasts with Kőnig's lemma, by which every tree of height $\omega$ with finite levels has an infinite branch, so that there is no $\omega$-Aronszajn tree. Monk's construction takes the tree of one-to-one sequences $s : \beta \to \omega$ with $\beta < \omega_1$, ordered by extension, and chooses by recursion on $\alpha < \omega_1$ countable levels $S_\alpha$ of sequences of length $\alpha$ whose ranges omit infinitely many natural numbers, closed under restriction and under finite changes, such that every member of an earlier level has an extension in $S_\alpha$. The union of the levels is an Aronszajn tree: every chain is a chain of one-to-one sequences into $\omega$, so it is countable.

## Expansion

Statement prerequisites:

- [Aronszajn tree](aronszajn-trees/aronszajn-tree.md)

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 22, Theorem 22.1 (Kőnig) and Theorem 22.3 with its proof.
