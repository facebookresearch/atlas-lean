# Logarithmic drift of genome size under duplications and deletions

**[Single-mutation chain](../one-mutation-kernel.md).** Genome size $s \in \mathbb N$ changes by one mutation of one of four types, a mutation being of each type with probability $\mu_{\mathrm{kind}}/\mu$, where $\mu_{\mathrm{ins}}, \mu_{\mathrm{sdel}}, \mu_{\mathrm{dup}}, \mu_{\mathrm{ldel}} \ge 0$ are the per-base rates of the types and their total $\mu$ is positive:
- small insertion: $+1, \dots, +l_{\mathrm{ins}}$ bases, with a law not depending on $s$;
- small deletion: $-1, \dots, -l_{\mathrm{sdel}}$ bases (truncated at $0$), with a law not depending on $s$;
- duplication: new size uniform on $\{s+1, \dots, 2s\}$ (from size $0$ the size stays $0$);
- large deletion: new size uniform on $\{0, \dots, s-1\}$ (from size $0$ the size stays $0$),

with $l_{\mathrm{ins}}, l_{\mathrm{sdel}} < \infty$. Let $S_0, S_1, \dots$ be the sizes after successive mutations, the Markov chain with this one-step law, and read $\log 0$ as $0$.

**Lemma 2 (shrinking of large genomes).** If

$$(2\log 2 - 1)\,\mu_{\mathrm{dup}} < \mu_{\mathrm{ldel}},$$

there are $\delta > 0$, $\varepsilon' > 0$ and a threshold $\tilde s$ with $\mathbb E[\log S_{n+1} \mid S_n = s] \le \log s - \delta$ for all $s \ge \tilde s$, and for every initial size $s_0$ and every $n \ge 0$

$$\Pr_{s_0}\bigl(S_n \le \tilde s\bigr) \ge \begin{cases} \varepsilon' & \text{if } s_0 \le \tilde s, \\ \varepsilon'\Bigl(1 - \dfrac{\log s_0}{\log \tilde s + n\delta}\Bigr) & \text{if } s_0 > \tilde s. \end{cases}$$

## Sources

- S. Fischer, S. Bernard, G. Beslon, C. Knibbe, "A model for genome size evolution", Bulletin of Mathematical Biology 76(9) (2014) 2249-2291, sections "Definition of the Model" and "Sketch of the Proof", Lemma 2, with its proof in Appendix 1, <https://doi.org/10.1007/s11538-014-9997-8>, PMCID PMC4153982.
