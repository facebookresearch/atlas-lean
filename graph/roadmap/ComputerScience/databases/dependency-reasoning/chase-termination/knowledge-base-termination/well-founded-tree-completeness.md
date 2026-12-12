# Well-foundedness of computable ω-trees is Π¹₁-complete

Given a machine presenting a computable $\omega$-tree $T$ by distinguishing nonmembers, leaves and nonleaves, decide whether $T$ has no infinite branch. This problem is $\Pi^1_1$-complete: it belongs to the first universal level of the analytical hierarchy, and every problem at that level computably many-one reduces to it.

## Depends on

- [Computable ω-trees](computable-omega-trees.md)
- [The analytical hierarchy (for the class $\Pi^1_1$)](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Computable many-one reductions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41 "ManyOneReducible")

## Proof depends on

None.

## Further expansion

For the hardness proof, expand the reduction cited from Rogers: identify the source normal form, the uniform production of the three-valued tree decider from an instance, and the equivalence between a negative instance and an infinite branch. Lemma 36 is used as an input to Proposition 39, not proved there.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), Appendix A.1, Lemma 36 (the authors cite Hartley Rogers, Jr., *Theory of Recursive Functions and Effective Computability*, Theorem 16).
