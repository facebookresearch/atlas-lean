# Poisson bounds on splitting and preserving DCJs

This page concerns the DCJs of a random transformation in the fragile breakage model that split a cycle off a small cycle or act inside a small cycle of the breakpoint graph. It asks how many such DCJs a long random transformation contains.

**Setting (fragile breakage model).** Genomes $P_n$ and $Q_n$ consist of $n$ solid regions separated by $n$ fragile regions (adjacencies; linear chromosomes are circularised by one artificial adjacency). $Q_n$ is obtained from $P_n$ by $k$ random double-cut-and-join operations (DCJs), each choosing two adjacencies uniformly at random and rejoining them in one of the two other ways. In the breakpoint graph $G(P_n,Q_n)$ (black adjacencies of $P$, red adjacencies of $Q$), an $\ell$-cycle is an alternating cycle with $\ell$ black edges, and $c_\ell$ counts them. Each DCJ of the transformation $\mathcal D$ of $P_n$ into $Q_n$ (the sequence of the $k$ random DCJs) merges two cycles (a merging DCJ), splits one cycle into two (a splitting DCJ), or preserves the cycle structure (a preserving DCJ).

**Definitions.** For a positive integer $M$, call a splitting DCJ $M$-splitting if it splits some $m$-cycle into an $i$-cycle and an $(m-i)$-cycle for some $i\le M$, and a preserving DCJ $M$-preserving if it operates on an $m$-cycle for some $m\le M$. Here $m$ and $i$ are positive integers.

**Notation.** $\gamma>0$ is a fixed real number, $\lfloor x\rfloor$ is the largest integer not exceeding $x$, and $\Pr$ denotes probability, computed for genomes with $n$ fragile regions. A Poisson random variable $Z$ with parameter $\lambda>0$ takes each value $j=0,1,2,\dots$ with probability $\Pr(Z=j)=e^{-\lambda}\lambda^j/j!$. For a sequence of real numbers $(a_n)$, $\limsup_{n\to\infty}a_n=\lim_{N\to\infty}\sup_{n\ge N}a_n$ is its limit superior, the largest value that infinitely many terms come arbitrarily close to. $\tilde c_\ell$ is the number of $\ell$-cycles of $G(P_n,Q_n)$ that result entirely from $\ell-1$ merging DCJs of $\mathcal D$. A random term $R_n$ is $O_p(1)$ if it is stochastically bounded: for every $\varepsilon>0$ there is a constant $C$ with $\Pr(|R_n|>C)<\varepsilon$ for all large $n$.

**Lemma.** Let $k=\lfloor\gamma n/2\rfloor$ for fixed $\gamma>0$ and let $M$ be a positive integer. Then, for every integer $j\ge0$, (i) $\limsup_{n\to\infty}\Pr(\text{at least } j \text{ DCJs of } \mathcal D \text{ are } M\text{-splitting})\le\Pr(Z\ge j)$ for a Poisson random variable $Z$ with parameter $\gamma M/2$, and (ii) the same holds for $M$-preserving DCJs, with a Poisson random variable of parameter $\gamma M^2/4$.

As used in the proof of the theorem on the edge fraction in fixed-length cycles, $c_\ell-\tilde c_\ell$ is at most twice the number of $\ell$-splitting and $\ell$-preserving DCJs, so $c_\ell-\tilde c_\ell=O_p(1)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Alexeev N, Alekseyev MA, "Estimation of the true evolutionary distance under the fragile breakage model" (2017), Results, Theoretical analysis, Lemma 3 and the remark after its proof, <https://doi.org/10.1186/s12864-017-3733-3>, PMCID PMC5461553.
