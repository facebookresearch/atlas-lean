# Shrinking of large genomes

Let $S_n$ be the genome size after $n$ mutations in the [single-mutation Markov chain](../one-mutation-kernel.md) on $\mathbb N=\{0,1,\ldots\}$. In the [genome size model](../genome-size-model.md), small insertions, small deletions, duplications and large deletions have nonnegative per-base rates $\mu_{\mathrm{ins}}, \mu_{\mathrm{sdel}}, \mu_{\mathrm{dup}}, \mu_{\mathrm{ldel}}$, respectively. Their [total rate](../total-rate.md) is $\mu>0$. At each step the probability of each [mutation type](../one-mutation-law.md) is its rate divided by $\mu$.

From size $s$, the four types act as follows:

- A [small insertion](../small-insertion-law.md) adds a length drawn from a fixed law on $\{1,\ldots,\ell_{\mathrm{ins}}\}$.
- A [small deletion](../small-deletion-law.md) subtracts a length drawn from a fixed law on $\{1,\ldots,\ell_{\mathrm{sdel}}\}$, truncating the resulting size at zero.
- A [duplication](../duplication-law.md) makes the size uniform on $\{s+1,\ldots,2s\}$ if $s>0$ and leaves it at zero otherwise.
- A [large deletion](../large-deletion-law.md) makes the size uniform on $\{0,\ldots,s-1\}$ if $s>0$ and leaves it at zero otherwise.

The bounds $\ell_{\mathrm{ins}},\ell_{\mathrm{sdel}}\in\mathbb N$ and the length laws do not depend on $s$. A bound of zero admits no such law. Use the natural logarithm with $\log 0 := 0$, and read division by zero as zero.

Suppose that

$$
(2\log 2 - 1)\,\mu_{\mathrm{dup}} < \mu_{\mathrm{ldel}}.
$$

Then there are $\delta>0$, $\varepsilon'>0$ and a threshold $\tilde s\in\mathbb N$ such that the one-step expectation from every size $s\ge\tilde s$ satisfies

$$
\mathbb E[\log S_{n+1}\mid S_n=s] \le \log s-\delta,
$$

and for every initial size $s_0\in\mathbb N$ and every $n\in\mathbb N$,

$$
\Pr(S_n\le\tilde s\mid S_0=s_0) \ge
\begin{cases}
\varepsilon' & \text{if } s_0\le\tilde s, \\
\varepsilon'\left(1-\dfrac{\log s_0}{\log\tilde s+n\delta}\right) & \text{if } s_0>\tilde s.
\end{cases}
$$

## Sources

- S. Fischer, S. Bernard, G. Beslon, C. Knibbe, "A model for genome size evolution", Bulletin of Mathematical Biology 76(9) (2014) 2249-2291, sections "Definition of the Model" and "Fundamental Properties of the Gain and Loss Distributions", Property 1 and Lemma 2, with proofs in Appendix 1, <https://doi.org/10.1007/s11538-014-9997-8>, PMCID PMC4153982. (not read; unverified)
