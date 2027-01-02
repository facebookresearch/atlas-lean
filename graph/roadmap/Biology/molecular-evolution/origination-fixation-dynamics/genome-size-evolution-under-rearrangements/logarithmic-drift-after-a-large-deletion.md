# Logarithmic drift of genome size after a large deletion

Let $X_s$ be the [size after a large deletion](../large-deletion-law.md) from a genome of size $s \in \{0,1,\ldots\}$. For $s>0$, $X_s$ is uniform on $\{0,\ldots,s-1\}$; for $s=0$, it stays at $0$.

With the natural logarithm and $\log 0 := 0$, the [expected change in log size](../expected-log-change.md) satisfies

$$
\lim_{s\to\infty} \bigl(\mathbb E[\log X_s] - \log s\bigr) = -1.
$$

## Sources

- S. Fischer, S. Bernard, G. Beslon, C. Knibbe, "A model for genome size evolution", Bulletin of Mathematical Biology 76(9) (2014) 2249-2291, sections "Definition of the Model" and "Fundamental Properties of the Gain and Loss Distributions", Property 1 and Lemma 2, with proofs in Appendix 1, <https://doi.org/10.1007/s11538-014-9997-8>, PMCID PMC4153982. (not read; unverified)
