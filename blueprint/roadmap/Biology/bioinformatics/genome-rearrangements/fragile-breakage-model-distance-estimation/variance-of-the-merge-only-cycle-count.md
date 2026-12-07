# Variance of the merge-only cycle count

This page concerns the alternating cycles of the breakpoint graph that a random DCJ transformation in the fragile breakage model builds only by merging cycles. It asks how much the number of such cycles of a given fixed length varies around its mean.

**Setting (fragile breakage model).** Genomes $P_n$ and $Q_n$ consist of $n$ solid regions separated by $n$ fragile regions (adjacencies; linear chromosomes are circularised by one artificial adjacency). $Q_n$ is obtained from $P_n$ by $k$ random double-cut-and-join operations (DCJs), each choosing two adjacencies uniformly at random and rejoining them in one of the two other ways. In the breakpoint graph $G(P_n,Q_n)$ (black adjacencies of $P$, red adjacencies of $Q$), an $\ell$-cycle is an alternating cycle with $\ell$ black edges. Each DCJ of the transformation $\mathcal D$ of $P_n$ into $Q_n$ (the sequence of the $k$ random DCJs) merges two cycles (a merging DCJ), splits one cycle into two, or preserves the cycle structure.

**Notation.** $\gamma>0$ is a fixed real number, $\ell$ is a fixed positive integer and $\lfloor x\rfloor$ is the largest integer not exceeding $x$. $\tilde c_\ell$ is the number of $\ell$-cycles of $G(P_n,Q_n)$ that result entirely from $\ell-1$ merging DCJs of $\mathcal D$. For a random variable $X$, $\operatorname{Var}X=\mathbb E(X^2)-(\mathbb E X)^2$ is its variance, where $\mathbb E$ denotes expectation over the random DCJs. $O(n)$ denotes a term whose absolute value is at most a constant times $n$, with the constant not depending on $n$.

**Lemma.** Let $k=\lfloor\gamma n/2\rfloor$ for fixed $\gamma>0$ and fix $\ell\ge1$. Then $\operatorname{Var}\tilde c_\ell=O(n)$ as $n\to\infty$.

## Expansion

A second-moment computation over pairs of edge sets gives the variance bound.

## Depends on

None.

## Proof depends on

None.

## Sources

- Alexeev N, Alekseyev MA, "Estimation of the true evolutionary distance under the fragile breakage model" (2017), Results, Theoretical analysis, Lemma 2, <https://doi.org/10.1186/s12864-017-3733-3>, PMCID PMC5461553.
