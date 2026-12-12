# Non-recurrence of computable marked bounded trees is Π¹₁-complete

Given a machine presenting a computable marked bounded tree, decide whether every infinite branch contains only finitely many marked prefixes. This problem is $\Pi^1_1$-complete under computable many-one reductions. The bound on the entries is uniform over the tree; the finiteness condition is tested separately for each branch.

## Depends on

- [Computable marked bounded trees](computable-marked-b-trees.md)
- [The analytical hierarchy (for the class $\Pi^1_1$)](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Computable many-one reductions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41 "ManyOneReducible")

## Proof depends on

None.

## Further expansion

Expand the proof cited from Harel’s Corollary 5.3: isolate the effective tree transformation for the hard direction and the branch condition that it preserves. The target presentation must distinguish absent, marked and unmarked nodes and have a bounded alphabet.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), Appendix A.1, Lemma 38 following Definition 37 (the authors cite David Harel, “Effective transformations on infinite trees,” Corollary 5.3).
