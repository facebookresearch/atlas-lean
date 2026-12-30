# Dimension step for chains of coherent ideal sheaves

Fix $n\geq 1$. For an increasing sequence of subsheaves $(\mathcal E_k)_{k\geq 1}$,
stationarity on a compact set $K$ means that for some $N\geq 1$ the stalks
$(\mathcal E_k)_x$ and $(\mathcal E_N)_x$ agree for all $k\geq N$ and all $x\in K$.

Suppose that in dimension $n-1$, on every complex manifold, every increasing sequence
of coherent subsheaves of a coherent analytic sheaf is stationary on each compact set.
Then on every complex manifold $M$ of dimension $n$, every increasing sequence of
coherent ideal sheaves $\mathcal I_k\subseteq\mathcal O_M$ is stationary on each
compact subset of $M$.

## Depends on

- [Coherent analytic sheaves](coherent-analytic-sheaves.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Weierstrass generators for a chain of coherent ideals](weierstrass-generators-for-ideal-chains.md),
  on a connected component where some $\mathcal I_j$ is nonzero. Write $V=\Delta'\times D$
  for the resulting polydisc, $w$ for the last coordinate and $\mu$ for the degree of $P$.
- [Oka's coherence theorem](oka-coherence-theorem.md) and
  [coherence in short exact sequences](coherence-in-analytic-exact-sequences.md), for finite free modules on $\Delta'$.
- [Continuous images of compact sets](../../../Topology/compactness/compact-subsets/image-of-compact-subset.md),
  for projection to $\Delta'$, and [finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md),
  for the local-to-compact step.

## Expansion

Separate the last step of Demailly's proof of II (3.22). Use the polydisc of II, §2.A,
where all the roots of $P(z',\cdot)$ stay in a smaller disc inside $D$. On the base
$\Delta'$ Demailly uses polynomials of degree **at most** $\mu$, including $P$ as well
as the remainders of degree **less than** $\mu$. In the notation of direct image under
projection (II (1.12)), the polynomial module and its intersections on open
$U\subseteq\Delta'$ are

$$
\mathcal B(U)=\left\{\sum_{i=0}^\mu c_i(z')w^i:c_i\in\mathcal O(U)\right\},
\qquad \mathcal B_k(U)=\mathcal B(U)\cap\mathcal I_k(U\times D)\quad(k\geq j).
$$

An expansion should isolate the coherence of the $\mathcal B_k$ on the base and the
passage from stationarity of this sequence to stationarity of the ideal stalks upstairs.
In particular, distinguish membership over $U\times D$ from membership at a single
point of a fiber. The induction hypothesis applies to the coefficient modules in
$n-1$ variables, not to a new chain in dimension $n$.

## Sources

- J.-P. Demailly, [*Complex Analytic and Differential Geometry*](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf#page=90),
  21 June 2012, II, proof of (3.22), p. 90, especially the final display and the
  subsheaves immediately below it; (1.12)–(1.13), p. 69, for sections over inverse
  images under projection; §2.A, pp. 79–80, for the location of the roots;
  §3.2.2 and (3.19), pp. 88–89.
