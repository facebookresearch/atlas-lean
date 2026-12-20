# Global norm on a rational vector space

Let $V$ be a finite-dimensional vector space over $\mathbb Q$. At each place $v$ put
$V_v=V\otimes_{\mathbb Q}\mathbb Q_v$, with $\mathbb Q_\infty=\mathbb R$ and $|p|_p=p^{-1}$ at a prime $p$.
A **global norm** is a family of norms $\|\cdot\|_v$ on these spaces subject to two conditions:

1. At each finite place, $\|x+y\|_p\le\max(\|x\|_p,\|y\|_p)$ for all $x,y\in V_p$.
2. For some integer $N>0$, there is a free $\mathbb Z[1/N]$-module $A$ spanning $V$ with
   $A\otimes_{\mathbb Z[1/N]}\mathbb Q=V$ that induces the norms at all $p\nmid N$.
   In a basis of $A$ the norm there is the maximum of the $p$-adic absolute values of the coordinates.

The associated lattice in $V_\infty$ is

$$\Lambda(V)=\{x\in V:\|x\|_p\le1\text{ for every prime }p\}.$$

The real norm does not enter the membership condition.

## Depends on

- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [The field of p-adic numbers](../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [The ring of p-adic integers](../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)

## Proof depends on

None; this is a definition.

## Sources

- Shouwu Zhang, [*Positive Line Bundles on Arithmetic Varieties*](https://web.math.princeton.edu/~shouwu/publications/plav.pdf), *Journal of the American Mathematical Society* **8** (1995), 187–221, (4.1), p. 202, for the normalization and (4.3), pp. 202–203, for the family and its lattice.
