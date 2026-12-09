# Borel law of the cycle length at a random edge

This page concerns the breakpoint graph of two genomes in the fragile breakage model when fewer random DCJs than half the number of fragile regions separate them. It asks which probability distribution describes the length of the alternating cycle that contains a randomly chosen black edge.

**Setting (fragile breakage model).** Genomes $P_n$ and $Q_n$ consist of $n$ solid regions separated by $n$ fragile regions (adjacencies; linear chromosomes are circularised by one artificial adjacency). $Q_n$ is obtained from $P_n$ by $k=\lfloor\gamma n/2\rfloor$ random double-cut-and-join operations (DCJs), each choosing two adjacencies uniformly at random and rejoining them in one of the two other ways, where $\gamma>0$ is fixed and $\lfloor x\rfloor$ is the largest integer not exceeding $x$. In the breakpoint graph $G(P_n,Q_n)$ (black adjacencies of $P$, red adjacencies of $Q$), an $\ell$-cycle is an alternating cycle with $\ell$ black edges.

**Notation.** For each integer $\ell\ge1$,
$$p_\ell=\frac{e^{-\gamma\ell}(\gamma\ell)^{\ell-1}}{\ell!},$$
where $e$ is the base of the natural logarithm and $\ell!=1\cdot2\cdots\ell$, and $(p_\ell)_{\ell\ge1}$ is the sequence $p_1,p_2,p_3,\dots$. The Borel distribution with parameter $\gamma$ is the probability distribution on the positive integers that gives each $\ell$ the probability $p_\ell$. A random black edge is one of the $n$ black edges chosen uniformly, and the length of its cycle is $\ell$ when it lies in an $\ell$-cycle. Asymptotically means in the limit $n\to\infty$.

**Proposition.** For $\gamma<1$, $(p_\ell)_{\ell\ge1}$ is the Borel distribution with parameter $\gamma$: the length of the cycle containing a random black edge is asymptotically Borel.

## Expansion

The structure is that of the Erdős–Rényi random graph with $n$ vertices and $k$ edges: merging DCJs act like edges joining components, and cycles of length $\ell$ correspond to tree components of size $\ell$.

## Depends on

None.

## Proof depends on

- [Edge fraction in fixed-length cycles under DCJs](edge-fraction-in-fixed-length-cycles-under-dcjs.md)

## Sources

- Alexeev N, Alekseyev MA, "Estimation of the true evolutionary distance under the fragile breakage model" (2017), Results, Theoretical analysis, remark on the Borel distribution after the proof of Theorem 1, <https://doi.org/10.1186/s12864-017-3733-3>, PMCID PMC5461553.
