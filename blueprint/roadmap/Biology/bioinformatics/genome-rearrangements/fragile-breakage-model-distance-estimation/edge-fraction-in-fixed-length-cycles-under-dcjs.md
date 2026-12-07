# Edge fraction in fixed-length cycles under DCJs

This page concerns the breakpoint graph of two genomes in the fragile breakage model when one genome is obtained from the other by a number of random DCJs proportional to the number of fragile regions. It asks what fraction of the black edges lies in alternating cycles of a given fixed length as the genomes grow.

**Setting (fragile breakage model).** Genomes $P_n$ and $Q_n$ consist of $n$ solid regions separated by $n$ fragile regions (adjacencies; linear chromosomes are circularised by one artificial adjacency). $Q_n$ is obtained from $P_n$ by $k$ random double-cut-and-join operations (DCJs), each choosing two adjacencies uniformly at random and rejoining them in one of the two other ways. In the breakpoint graph $G(P_n,Q_n)$ (black adjacencies of $P$, red adjacencies of $Q$), an $\ell$-cycle is an alternating cycle with $\ell$ black edges, and $c_\ell$ counts them. So $\ell c_\ell/n$ is the fraction of the $n$ black edges that lie in $\ell$-cycles.

**Notation.** $\gamma>0$ is a fixed real number and $\ell$ is a positive integer. $\lfloor x\rfloor$ is the largest integer not exceeding $x$, $e$ is the base of the natural logarithm and $\ell!=1\cdot2\cdots\ell$. For each $\ell\ge1$ the number $p_\ell$ is defined by
$$p_\ell=\frac{e^{-\gamma\ell}(\gamma\ell)^{\ell-1}}{\ell!}.$$
A random term $R_n$ is $O_p(n^{-1/2})$ if $\sqrt n\,R_n$ is stochastically bounded: for every $\varepsilon>0$ there is a constant $C$ with $\Pr(\sqrt n\,|R_n|>C)<\varepsilon$ for all large $n$, where $\Pr$ denotes probability over the random DCJs.

**Theorem.** If $k=\lfloor\gamma n/2\rfloor$ for fixed $\gamma>0$, then for every fixed $\ell\ge1$, as $n\to\infty$,
$$\frac{\ell\,c_\ell}{n}=p_\ell+O_p\!\big(n^{-1/2}\big),\qquad p_\ell=\frac{e^{-\gamma\ell}(\gamma\ell)^{\ell-1}}{\ell!}.$$

## Expansion

Chebyshev's inequality turns the mean and the variance of the merge-only cycle count into this theorem.

## Depends on

None.

## Proof depends on

- [Mean of the merge-only cycle count](mean-of-the-merge-only-cycle-count.md)
- [Variance of the merge-only cycle count](variance-of-the-merge-only-cycle-count.md)
- [Poisson bounds on splitting and preserving DCJs](poisson-bounds-on-splitting-and-preserving-dcjs.md)

## Sources

- Alexeev N, Alekseyev MA, "Estimation of the true evolutionary distance under the fragile breakage model" (2017), Results, Theoretical analysis, Theorem 1, <https://doi.org/10.1186/s12864-017-3733-3>, PMCID PMC5461553.
