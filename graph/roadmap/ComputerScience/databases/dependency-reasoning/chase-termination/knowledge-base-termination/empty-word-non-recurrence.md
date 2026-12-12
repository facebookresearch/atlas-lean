# Empty-word non-recurrence is Π¹₁-complete

Given a nondeterministic Turing machine $M$ and a designated state $q_r$, decide whether **every** run on the empty word visits $q_r$ only finitely often. This problem is $\Pi^1_1$-complete under computable many-one reductions. Only the initial configuration for the empty word is used; there is no quantifier over other inputs or arbitrary configurations.

## Depends on

- [Non-recurrence through a designated machine state](state-non-recurrence.md)
- [The analytical hierarchy (for the class $\Pi^1_1$)](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Computable many-one reductions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41 "ManyOneReducible")

## Proof depends on

- [From machine runs to marked bounded trees](machine-runs-to-marked-trees.md)
- [Non-recurrence of computable marked bounded trees is Π¹₁-complete](marked-tree-non-recurrence-completeness.md)
- [From an ω-tree to a machine that tracks descent](tree-traversal-to-non-recurrence.md)
- [Well-foundedness of computable ω-trees is Π¹₁-complete](well-founded-tree-completeness.md)

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), Appendix A.1, Proposition 39.
