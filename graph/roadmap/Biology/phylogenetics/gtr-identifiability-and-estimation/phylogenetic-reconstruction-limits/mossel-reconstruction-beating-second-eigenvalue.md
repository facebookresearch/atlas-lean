# Mossel's reconstruction on trees beyond the second eigenvalue

For broadcasting on regular trees, the Kesten–Stigum condition on the second eigenvalue is sufficient but not necessary for reconstruction: there are channels for which the root can be recovered although the second eigenvalue lies below the Kesten–Stigum bound.

Let $T_b$ be the infinite rooted $b$-ary tree and $M$ an ergodic Markov channel on a finite alphabet with stationary law $\pi$ and second largest eigenvalue modulus $\lambda_2(M)$. The root state is drawn from $\pi$ and propagated through $M$ independently along edges; reconstruction is solvable if the variation distance between leaf laws at depth $n$ given different root states stays bounded away from $0$.

**Theorem (Mossel, 2001).** Under the hypotheses above, reconstruction is solvable whenever $b\lambda_2(M)^2>1$; moreover, for all sufficiently large $b$ there exist channels $M$ with $b\lambda_2(M)^2<1$ for which reconstruction on $T_b$ is solvable:

$$
b\,\lambda_2(M)^2>1\ \implies\ \text{reconstruction},\qquad \exists\,M:\ b\,\lambda_2(M)^2<1\ \text{and reconstruction is solvable}.
$$

The examples use asymmetric or many-state channels for which non-linear statistics of the leaves carry root information that the census (linear) estimators miss.

## Depends on

None.

## Proof depends on

- [The Kesten–Stigum theorem](../../../../Probability/branching-processes/galton-watson-process/kesten-stigum-theorem.md)
- [Evans-Kenyon-Peres-Schulman theorem on broadcasting on trees](evans-kenyon-peres-schulman-tree-broadcasting.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reconstruction problem for general channels on regular trees.
2. Recursive estimators exploiting non-linear statistics beyond the census.
3. Explicit channels reconstructible below the Kesten-Stigum bound.

## Sources

- [E. Mossel, *Reconstruction on Trees: Beating the Second Eigenvalue*, The Annals of Applied Probability (2001)](https://doi.org/10.1214/aoap/998926994)
