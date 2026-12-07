# Parsimony phase of the DCJ distance

This page concerns how the DCJ distance between two genomes compares with the true number of random DCJs that separate them in the fragile breakage model, when that number is a fixed fraction of the number of fragile regions. It asks when the minimal distance recovers the true one.

**Setting (fragile breakage model).** Genomes $P_n$ and $Q_n$ consist of $n$ solid regions separated by $n$ fragile regions (adjacencies; linear chromosomes are circularised by one artificial adjacency). $Q_n$ is obtained from $P_n$ by $k$ random double-cut-and-join operations (DCJs), each choosing two adjacencies uniformly at random and rejoining them in one of the two other ways. In the breakpoint graph $G(P_n,Q_n)$ (black adjacencies of $P$, red adjacencies of $Q$), an $\ell$-cycle is an alternating cycle with $\ell$ black edges, and $c_\ell$ counts them. The number of broken fragile regions is $b=\sum_{\ell\ge2}\ell c_\ell$ and the DCJ distance is $d=b-\sum_{\ell\ge2}c_\ell$.

**Notation.** $\gamma>0$ is a fixed real number and $\lfloor x\rfloor$ is the largest integer not exceeding $x$. For terms $a_\ell$, $\sum_{\ell\ge2}a_\ell=a_2+a_3+\cdots$ is the sum over all integers $\ell\ge2$, and $\sum_{\ell\ge1}a_\ell=a_1+a_2+a_3+\cdots$ is the sum of the series over all integers $\ell\ge1$. For each $\ell\ge1$,
$$p_\ell=\frac{e^{-\gamma\ell}(\gamma\ell)^{\ell-1}}{\ell!},$$
where $e$ is the base of the natural logarithm and $\ell!=1\cdot2\cdots\ell$. $o(1)$ denotes a term that tends to $0$ as $n\to\infty$.

**Proposition.** Let $k=\lfloor\gamma n/2\rfloor$ for fixed $\gamma>0$. Then $1-\sum_{\ell\ge1}p_\ell/\ell=\gamma/2$ for $\gamma<1$, so $d=k(1+o(1))$: the DCJ distance is asymptotically exact (the parsimony phase).

## Expansion

The structure is that of the Erdős–Rényi random graph with $n$ vertices and $k$ edges, and the giant component appears at $\gamma=1$, which is where breakpoint reuse becomes macroscopic. For $\gamma>1$ the source's simulations (Fig. 3) show the DCJ distance falling below $k$; this is a numerical observation of the source, not part of the statement.

## Depends on

- [Double-cut-and-join distance formula](../double-cut-and-join-distance/dcj-distance.md)

## Proof depends on

- [Edge fraction in fixed-length cycles under DCJs](edge-fraction-in-fixed-length-cycles-under-dcjs.md)

## Sources

- Alexeev N, Alekseyev MA, "Estimation of the true evolutionary distance under the fragile breakage model" (2017), Results, Theoretical analysis, remark on the parsimony phase after the proof of Theorem 1, <https://doi.org/10.1186/s12864-017-3733-3>, PMCID PMC5461553.
