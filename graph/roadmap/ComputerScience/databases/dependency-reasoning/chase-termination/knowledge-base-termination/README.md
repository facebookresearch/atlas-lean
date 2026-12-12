# Knowledge-base termination

For a given database and a finite set of existential rules, must every fair restricted chase sequence terminate? Fairness requires a trigger loaded at any stage eventually to become obsolete. It does not impose a deadline: even a single universally terminating knowledge base can have fair chases of arbitrarily large finite lengths.

Carral, Gerlach, Larroque and Thomazo state in Theorem 9 that this decision problem is $\Pi^1_1$-complete and hence not arithmetical. For the upper bound, their machine guesses chase steps and visits a designated state whenever all triggers pending at its current checkpoint have become obsolete. An infinite fair chase corresponds to a run with infinitely many such visits.

For hardness the authors reduce in the other direction: they describe a database encoding the empty input and rules simulating a machine with *emergency brakes*. Ordinary moves keep the current brake; a move out of the designated state introduces a new one. Their claimed correspondence is between the existence of a run visiting that state infinitely often and the existence of an infinite **fair** restricted chase. Nonhalting alone is not the recurrence condition. The authors contrast the universal problem with the RE-complete problem of whether **some** fair chase terminates (Table 1, citing Deutsch, Nash and Remmel).

## Why fairness matters

- [A terminating knowledge base with arbitrarily long fair chases](arbitrarily-long-finite-chases.md)

## Two tree problems

The [many-one reductions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41 "ManyOneReducible") here are total computable maps preserving both yes and no instances; they need not be injective.

- [Computable ω-trees](computable-omega-trees.md)
- [Well-foundedness of computable ω-trees is Π¹₁-complete](well-founded-tree-completeness.md)
- [Computable marked bounded trees](computable-marked-b-trees.md)
- [Non-recurrence of computable marked bounded trees is Π¹₁-complete](marked-tree-non-recurrence-completeness.md)

## Non-recurrence on the empty word

- [Non-recurrence through a designated machine state](state-non-recurrence.md)
- [From machine runs to marked bounded trees](machine-runs-to-marked-trees.md)
- [From an ω-tree to a machine that tracks descent](tree-traversal-to-non-recurrence.md)
- [Empty-word non-recurrence is Π¹₁-complete](empty-word-non-recurrence.md)

## From chase sequences to machine runs

- [A checkpoint machine for restricted chase derivations](checkpoint-machine.md)
- [Fair infinite chase sequences and recurrent checkpoint runs](fair-sequences-and-recurrent-runs.md)
- [Universal chase termination reduces to empty-word non-recurrence](termination-to-non-recurrence.md)
- [Universal restricted chase termination of a knowledge base lies in Π¹₁](universal-termination-upper-bound.md)

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), §1, Example 2; §2 and Table 1; §4, Theorem 9, Lemmas 11–13 and the construction for Proposition 16; Appendix A.1, Lemmas 36 and 38 and Proposition 39.
