# From machine runs to marked bounded trees

There is a computable transformation taking a nondeterministic Turing machine $M$ with a designated state $q_r$ to a computable marked bounded tree. Some run of $M$ on the empty word visits $q_r$ infinitely often if and only if some branch of this tree has infinitely many marked prefixes.

The construction numbers the states of $M$. Its nonempty nodes are the state-index lists of finite partial runs on the empty word; a nonempty node is marked exactly when its last index names $q_r$.

## Depends on

- [Non-recurrence through a designated machine state](state-non-recurrence.md)
- [Computable marked bounded trees](computable-marked-b-trees.md)
- [Computable maps witnessing many-one reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Kőnig's lemma for inverse systems](../../../../process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md)

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), Appendix A.1, proof of Proposition 39, membership direction.
