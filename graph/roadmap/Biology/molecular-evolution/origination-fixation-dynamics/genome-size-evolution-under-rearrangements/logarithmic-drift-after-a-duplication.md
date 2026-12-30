# Logarithmic drift of genome size after a duplication

Let $X_s$ be the [size after a duplication](../duplication-law.md) from a genome of size $s \in \{0,1,\ldots\}$. For $s>0$, $X_s$ is uniform on $\{s+1,\ldots,2s\}$; for $s=0$, it stays at $0$.

With the natural logarithm and $\log 0 := 0$, the [expected change in log size](../expected-log-change.md) satisfies

$$
\lim_{s\to\infty} \bigl(\mathbb E[\log X_s] - \log s\bigr) = 2\log 2 - 1.
$$

## Sources

- S. Fischer, S. Bernard, G. Beslon, C. Knibbe, "A model for genome size evolution", Bulletin of Mathematical Biology 76(9) (2014) 2249-2291, sections "Definition of the Model" and "Fundamental Properties of the Gain and Loss Distributions", Property 1 and Lemma 2, with proofs in Appendix 1, <https://doi.org/10.1007/s11538-014-9997-8>, PMCID PMC4153982. (not read; unverified)
