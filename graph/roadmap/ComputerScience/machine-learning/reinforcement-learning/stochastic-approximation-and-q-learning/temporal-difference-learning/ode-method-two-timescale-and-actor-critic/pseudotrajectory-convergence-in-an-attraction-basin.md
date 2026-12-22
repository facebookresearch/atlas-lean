# Convergence of an asymptotic pseudotrajectory returning to an attraction basin

Let $X$ be an asymptotic pseudotrajectory of a flow or semiflow $\Phi$ on
a locally compact metric space $(M,d)$. Let $e$ be an asymptotically stable
equilibrium: $\Phi_t(e)=e$ and $d(\Phi_t(x),e)\to0$ as $t\to\infty$ uniformly
for $x$ in some neighbourhood of $e$. Write

$$
W=\{x\in M:\lim_{t\to\infty}d(\Phi_t(x),e)=0\}.
$$

If there are a compact $K\subseteq W$ and times $t_j\to\infty$ with
$X(t_j)\in K$ for every $j$, then $X(t)\to e$ as $t\to\infty$.

## Depends on

- [Asymptotic pseudotrajectory of a semiflow](asymptotic-pseudotrajectory.md)
- [Compact subset](../../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Uniform limits of continuous functions are continuous](../../../../../../Topology/uniform-spaces/uniform-limit-theorem.md) (definition of uniform convergence)

## Proof depends on

- [Sequences in a compact set have convergent subsequences](../../../../../../Topology/topological-spaces/tendsto-subseq.md)

## Expansion

Supply the trapping estimate of Lemma 6.8 and the limit-set and chain-recurrence results it uses (Theorem 5.7(i) and Proposition 5.3). Then supply the step that the one-line proof of Theorem 6.9 leaves implicit: Lemma 6.8 is stated for a path starting in $K$, and Theorem 5.7(i) assumes a precompact path, while $X$ is only known to return to $K$ at the times $t_j$.

## Sources

- Michel Benaïm, [*Dynamics of stochastic approximation algorithms*](https://www.numdam.org/item/SPS_1999__33__1_0.pdf), Séminaire de Probabilités (Strasbourg) 33 (1999), §5.1, pp. 20 and 22-23 (equilibrium, attractor, basin and Proposition 5.3), §5.2, Theorem 5.7(i), pp. 24-25, §6, p. 25 (standing hypotheses), and §6.3, Lemma 6.8 and Theorem 6.9, p. 28.
