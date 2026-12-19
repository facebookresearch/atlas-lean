# Universal restricted chase termination of a knowledge base lies in Π¹₁

The following decision problem belongs to $\Pi^1_1$, the first universal level of the analytical hierarchy. The input is a finite set $\Sigma$ of existential rules together with a finite database $D$. The answer is yes exactly when **every fair restricted chase sequence** of $\langle\Sigma,D\rangle$ is finite. The database is part of the input; the question does not ask whether $\Sigma$ terminates on all databases.

## Depends on

- [Restricted chase sequences and universal termination](../restricted-chase-sequences.md)
- [The analytical hierarchy (for the class $\Pi^1_1$)](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Universal chase termination reduces to empty-word non-recurrence](termination-to-non-recurrence.md)
- [Empty-word non-recurrence is Π¹₁-complete](empty-word-non-recurrence.md)

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), §4, Lemma 12.
