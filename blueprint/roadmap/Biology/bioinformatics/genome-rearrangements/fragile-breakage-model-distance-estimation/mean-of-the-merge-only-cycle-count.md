# Mean of the merge-only cycle count

This page concerns the alternating cycles of the breakpoint graph that a random DCJ transformation in the fragile breakage model builds only by merging cycles. It asks for the expected number of such cycles of a given fixed length.

**Setting (fragile breakage model).** Genomes $P_n$ and $Q_n$ consist of $n$ solid regions separated by $n$ fragile regions (adjacencies; linear chromosomes are circularised by one artificial adjacency). $Q_n$ is obtained from $P_n$ by $k$ random double-cut-and-join operations (DCJs), each choosing two adjacencies uniformly at random and rejoining them in one of the two other ways. In the breakpoint graph $G(P_n,Q_n)$ (black adjacencies of $P$, red adjacencies of $Q$), an $\ell$-cycle is an alternating cycle with $\ell$ black edges, and $c_\ell$ counts them. Each DCJ of the transformation $\mathcal D$ of $P_n$ into $Q_n$ (the sequence of the $k$ random DCJs) merges two cycles (a merging DCJ), splits one cycle into two, or preserves the cycle structure.

**Notation.** $\gamma>0$ is a fixed real number, $\ell$ is a fixed positive integer and $\lfloor x\rfloor$ is the largest integer not exceeding $x$. $\tilde c_\ell$ is the number of those $\ell$-cycles of $G(P_n,Q_n)$ that result entirely from $\ell-1$ merging DCJs of $\mathcal D$, so $\tilde c_\ell\le c_\ell$. $\mathbb E$ denotes expectation over the random DCJs. For each $\ell\ge1$,
$$p_\ell=\frac{e^{-\gamma\ell}(\gamma\ell)^{\ell-1}}{\ell!},$$
where $e$ is the base of the natural logarithm and $\ell!=1\cdot2\cdots\ell$. $O(1)$ denotes a term whose absolute value is bounded by a constant that does not depend on $n$.

**Lemma.** Let $k=\lfloor\gamma n/2\rfloor$ for fixed $\gamma>0$ and fix $\ell\ge1$. The number $\tilde c_\ell$ of $\ell$-cycles produced entirely by $\ell-1$ merging DCJs has mean $\mathbb E\tilde c_\ell=\frac{n}{\ell}\,p_\ell+O(1)$ as $n\to\infty$.

## Expansion

Choose a set $A$ of $\ell$ black edges. There are $2^{\ell-1}(\ell-1)!$ ways to arrange them into an alternating $\ell$-cycle, and $\ell^{\ell-2}$ ways to build a given $\ell$-cycle from $\ell-1$ merging DCJs (a Cayley-type count). Placing those $\ell-1$ operations among the $k$ steps and letting the other $k-\ell+1$ DCJs act on the remaining $n-\ell$ red edges gives the probability that $A$ is "proper"; multiplying by $\binom n\ell$ and using $(1-\ell/n)^{2k}\to e^{-\gamma\ell}$ yields this lemma.

## Depends on

None.

## Proof depends on

None.

## Sources

- Alexeev N, Alekseyev MA, "Estimation of the true evolutionary distance under the fragile breakage model" (2017), Results, Theoretical analysis, Lemma 1, <https://doi.org/10.1186/s12864-017-3733-3>, PMCID PMC5461553.
