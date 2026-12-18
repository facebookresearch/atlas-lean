# Borel law for breakpoint-graph cycles under random DCJs

**Setting.** Let $\gamma>0$. For each $n$ let $P_n$ be a circular genome with $n$ adjacencies (the fragile regions separating its $n$ solid regions), let $k_n=\lfloor\gamma n/2\rfloor$, and let $Q_n$ be obtained from $P_n$ by $k_n$ random double-cut-and-join operations (DCJs), the uniform law on DCJ scenarios of length $k_n$. Each DCJ chooses two adjacencies $\{x,y\},\{u,v\}$ and rejoins them as $\{x,u\},\{y,v\}$ or as $\{x,v\},\{y,u\}$. In the breakpoint graph $G(P_n,Q_n)$, an $\ell$-cycle is an alternating cycle with $\ell$ adjacencies of $P_n$ and $\ell$ of $Q_n$. Let $c_\ell$ be the number of $\ell$-cycles, $\tilde c_\ell$ the number of those produced entirely by $\ell-1$ merging DCJs, and

$$p_\ell=\frac{e^{-\gamma\ell}(\gamma\ell)^{\ell-1}}{\ell!}.$$

A step of a scenario is *$M$-splitting* if it splits a cycle and one of the two new cycles is an $i$-cycle with $i\le M$, and *$M$-preserving* if it preserves the cycle structure and operates on an $m$-cycle with $m\le M$.

**Theorem 1.** For every $\ell\ge1$, $\ell c_\ell/n=p_\ell+O_p(n^{-1/2})$: for every $\varepsilon>0$ there is $C$ with $\Pr\big(\sqrt n\,|\ell c_\ell/n-p_\ell|>C\big)<\varepsilon$ for all $n$.

**Lemma 1.** For every $\ell\ge1$, $\mathbb E\tilde c_\ell=\frac{n}{\ell}\,p_\ell+O(1)$ as $n\to\infty$. **Lemma 2.** For every $\ell\ge1$, $\operatorname{Var}\tilde c_\ell=O(n)$. **Lemma 3.** In every DCJ scenario from $P_n$, of any length, each step merges two cycles (and the number of cycles of the breakpoint graph drops by one), splits one cycle into two (and the number rises by one), or preserves the cycle structure (and the cycles keep their extremities). For every $M\ge1$ and every $j$, the limit superior as $n\to\infty$ of the probability that at least $j$ steps are $M$-splitting is at most the probability that a Poisson variable with mean $\gamma M/2$ is at least $j$, and likewise for $M$-preserving steps with mean $\gamma M^2/4$.

**Merged cycles.** In every DCJ scenario from $P_n$, of any length, $c_\ell\le\tilde c_\ell+2(s+t)$, where $s$ and $t$ are the numbers of $\ell$-splitting and $\ell$-preserving steps; and for every $\ell\ge1$, $c_\ell-\tilde c_\ell=O_p(1)$: for every $\varepsilon>0$ there is $C$ with $\Pr(c_\ell-\tilde c_\ell>C)<\varepsilon$ for all $n$.

**Borel distribution and the parsimony phase.** If $\gamma<1$:
- the weights $p_\ell$, $\ell\ge1$, sum to $1$ (the Borel distribution with parameter $\gamma$);
- for every $\ell\ge1$, the probability $\mathbb E[\ell c_\ell/n]$ that a uniformly random adjacency of $P_n$ lies in an $\ell$-cycle tends to $p_\ell$;
- $1-\sum_{\ell\ge1}p_\ell/\ell=\gamma/2$;
- the [DCJ distance](../double-cut-and-join-distance/dcj-distance.md) $d$ of $P_n$ and $Q_n$ is $k_n(1+o_p(1))$: for every $\varepsilon>0$, $\Pr(|d-k_n|>\varepsilon k_n)\to0$.

## Sources

- Alexeev N, Alekseyev MA, "Estimation of the true evolutionary distance under the fragile breakage model" (2017), Results, Theoretical analysis: Theorem 1, Lemmas 1-3 and the remark on the Borel distribution and parsimony phase; Lemma 3 in the limit form its proof gives, from the bounds $M/(n-1)$ and $M^2/(2(n-1))$ on the probability that a DCJ is $M$-splitting or $M$-preserving and the binomial law's Poisson limit, <https://doi.org/10.1186/s12864-017-3733-3>, PMCID PMC5461553.
