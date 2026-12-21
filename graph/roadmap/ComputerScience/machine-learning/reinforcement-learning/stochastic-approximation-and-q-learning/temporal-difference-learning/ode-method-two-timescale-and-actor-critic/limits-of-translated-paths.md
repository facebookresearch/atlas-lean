# Characterization of asymptotic pseudotrajectories by translates of a path

Let $\Phi$ be a flow with time in $\mathbb R$ on a metric space $M$.
Let $X:[0,\infty)\to M$ be continuous with precompact image. Extend $X$
by $X(s)=X(0)$ for $s<0$ and put $X_t(s)=X(t+s)$ for $s\in\mathbb R$.
Give $C(\mathbb R,M)$ the topology of uniform convergence on compact intervals.

The following are equivalent:

1. $X$ is an asymptotic pseudotrajectory of $\Phi$.
2. $X$ is uniformly continuous and, whenever $t_j\to\infty$ and $X_{t_j}$ converges in $C(\mathbb R,M)$ to a path $Y$, one has $Y(s)=\Phi_s(Y(0))$ for every $s\in\mathbb R$.

Either condition implies that $\{X_t:t\ge 0\}$ has compact closure in $C(\mathbb R,M)$.

## Depends on

- [Asymptotic pseudotrajectory of a semiflow](asymptotic-pseudotrajectory.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Uniform continuity of a function on a subset](../../../../../../Topology/uniform-spaces/uniform-continuity-real.md)
- [Uniform limits of continuous functions are continuous](../../../../../../Topology/uniform-spaces/uniform-limit-theorem.md) (definition of uniform convergence)

## Proof depends on

- [Sequences in a compact set have convergent subsequences](../../../../../../Topology/topological-spaces/tendsto-subseq.md)

## Expansion

Supply the translation criterion of Lemma 3.1 for flows and the Ascoli compactness theorem for equicontinuous families of paths with pointwise relatively compact range used on p. 11.

## Sources

- Michel Benaïm, [*Dynamics of stochastic approximation algorithms*](https://www.numdam.org/item/SPS_1999__33__1_0.pdf), Séminaire de Probabilités (Strasbourg) 33 (1999), §3.1, pp. 10-11, translation convention and Theorem 3.2, real-time flow case.
