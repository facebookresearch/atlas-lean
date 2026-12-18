# Sly's reconstruction threshold for the Potts model on trees

For the q-state Potts channel on the d-ary tree, the Kesten–Stigum bound is the exact reconstruction threshold when q = 3 and d is large, but it is not tight when q is at least 5.

Let $T_d$ be the infinite rooted $d$-ary tree and, for $q\ge3$, let the Potts channel be $M=\lambda I+(1-\lambda)\tfrac1qJ$ on $\{1,\dots,q\}$, with $J$ the all-ones matrix and $\lambda$ chosen so that $M$ is stochastic; its second eigenvalue is $\lambda$. Root uniform, independent edges; reconstruction is defined as in broadcasting on trees.

**Theorem (Sly, 2011).** Under the hypotheses above: for $q=3$ and all sufficiently large $d$, reconstruction is solvable if $d\lambda^2>1$ and not solvable if $d\lambda^2<1$; for every $q\ge5$ and all sufficiently large $d$ there are $\lambda$ with $d\lambda^2<1$ for which reconstruction is solvable:

$$
q=3:\ d\lambda^2\gtrless1\ \text{decides reconstruction};\qquad q\ge5:\ \exists\,\lambda,\ d\lambda^2<1,\ \text{reconstruction solvable}.
$$

The $q=3$ statement is proved by a refined analysis of the magnetization recursion near the Kesten–Stigum point; the $q\ge5$ statement shows that the first-moment threshold is not the true one.

## Depends on

None.

## Proof depends on

- [The Kesten–Stigum theorem](../../../../Probability/branching-processes/galton-watson-process/kesten-stigum-theorem.md)
- [Mossel's reconstruction on trees beyond the second eigenvalue](mossel-reconstruction-beating-second-eigenvalue.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Potts broadcast model and reconstruction on regular trees.
2. Refined recursions for the magnetization near the Kesten-Stigum point.
3. Tightness for q = 3 and non-tightness for q >= 5.

## Sources

- [A. Sly, *Reconstruction for the Potts model*, The Annals of Probability (2011)](https://doi.org/10.1214/10-aop584)
