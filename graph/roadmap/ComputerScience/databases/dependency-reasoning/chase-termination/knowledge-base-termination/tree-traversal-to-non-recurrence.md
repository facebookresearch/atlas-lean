# From an ω-tree to a machine that tracks descent

There is a computable transformation taking a machine presenting a computable $\omega$-tree $T$ to a nondeterministic machine $M$ with a designated state $q_r$. The tree $T$ has an infinite branch if and only if $M$ has a run on the empty word visiting $q_r$ infinitely often.

In the traversal, the machine tests finite lists for membership in $T$. It can increase the last entry to try another sibling; at a node it can instead append $0$ to try a child. It visits $q_r$ on the latter choice, not on each sibling it tries.

## Depends on

- [Computable ω-trees](computable-omega-trees.md)
- [Non-recurrence through a designated machine state](state-non-recurrence.md)
- [Computable many-one reductions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41 "ManyOneReducible")

## Proof depends on

None.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), Appendix A.1, proof of Proposition 39, hardness direction.
