# Existential and universal core chase termination agree on a database

Let $\Sigma$ be a finite set of tuple-generating dependencies, with constants allowed, and let $D$ be a finite set of variable-free relational facts whose arguments are constants rather than labeled nulls. Both are over a common finite relational signature, with arity zero allowed. There exists a finite core chase sequence with $\Sigma$ from $D$ if and only if every core chase sequence with $\Sigma$ from $D$ is finite.

## Depends on

- [Chase variants and their termination classes](chase-variants-and-termination-classes.md)

## Proof depends on

None.

## Sources

- Gösta Grahne and Adrian Onet, "Anatomy of the Chase", Fundamenta Informaticae 157(3), 2018, doi:10.3233/FI-2018-1627, arXiv:1303.6682v1, Section 2 (cores up to isomorphism) and Proposition 2 (agreement by determinism).
- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", Proceedings of the ACM on Management of Data 3(2) (PODS), 2025, doi:10.1145/3725246, arXiv:2505.16551v1, Section 2 and Section 3, p. 109:5 (agreement for knowledge bases).
