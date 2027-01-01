# Reduction of compact stationarity to coherent ideal sheaves

Fix a complex dimension $n\geq 0$. Call an increasing sequence of subsheaves
$\mathcal E_1\subseteq\mathcal E_2\subseteq\cdots$ stationary on a set $K$ if some
$N\geq 1$ satisfies $(\mathcal E_k)_x=(\mathcal E_N)_x$ for all $k\geq N$ and all $x\in K$.

Suppose that on every complex manifold $M$ of dimension $n$, every increasing sequence of
coherent ideal sheaves in $\mathcal O_M$ is stationary on each compact subset of $M$.
Then the same holds for increasing sequences of coherent subsheaves of **any** coherent
analytic sheaf on any such $M$.

## Depends on

- [Coherent analytic sheaves](coherent-analytic-sheaves.md), with ideal sheaves understood as $\mathcal O_M$-submodules of $\mathcal O_M$.
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

Let $\mathcal F$ denote the ambient sheaf. Demailly takes inverse images of the chain
under a local surjection $\mathcal O_M^{\oplus q}|_V\to\mathcal F|_V$ on a neighborhood
$V$. He refers to (3.14) for the pattern of the reductions and does not spell out
the passage from finite rank to rank one (II, proof of (3.22)).

- [Oka's coherence theorem](oka-coherence-theorem.md), for $\mathcal O_M$.
- [Coherence in short exact sequences](coherence-in-analytic-exact-sequences.md), for finite free sheaves and the passage to inverse images.
- [Coherence of kernels and images](coherent-analytic-kernels-and-images.md), for the kernel
  and image of a coordinate projection restricted to each term of the pulled-back sequence.
- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md), for passing from local bounds to one index on the compact set.

## Sources

- J.-P. Demailly, [*Complex Analytic and Differential Geometry*](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf#page=90),
  21 June 2012, II, first reduction in the proof of (3.22), p. 90; local presentation
  (3.12), p. 87; (3.13)–(3.14), §3.2.2 and (3.19), pp. 87–89.
