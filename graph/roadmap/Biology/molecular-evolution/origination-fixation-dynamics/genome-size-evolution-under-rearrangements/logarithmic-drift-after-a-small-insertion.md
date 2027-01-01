# Logarithmic drift of genome size after a small insertion

Let $\ell \in \mathbb N$ and let the number $J$ of inserted bases have a fixed probability law on $\{1,\ldots,\ell\}$, the same for every genome size $s \in \{0,1,\ldots\}$. There is no such law for $\ell=0$. The [size after a small insertion](../small-insertion-law.md) is $X_s=s+J$.

With the natural logarithm and $\log 0 := 0$, the [expected change in log size](../expected-log-change.md) satisfies

$$
\lim_{s\to\infty} \bigl(\mathbb E[\log X_s] - \log s\bigr) = 0.
$$

## Sources

- S. Fischer, S. Bernard, G. Beslon, C. Knibbe, "A model for genome size evolution", Bulletin of Mathematical Biology 76(9) (2014) 2249-2291, sections "Definition of the Model" and "Fundamental Properties of the Gain and Loss Distributions", Property 1 and Lemma 2, with proofs in Appendix 1, <https://doi.org/10.1007/s11538-014-9997-8>, PMCID PMC4153982. (not read; unverified)
