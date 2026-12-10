# k-mer consensus quality value

This page defines a reference-free estimate of the base-level consensus accuracy of a genome assembly. The estimate compares the $k$-mers of the assembly with the $k$-mers of high-accuracy reads from the same individual, and it is reported on the phred quality scale.

**Setting.** Fix an integer $k \ge 1$. Let $\mathcal{A}$ be the multiset of $k$-mers of a genome assembly (one for each window of $k$ consecutive bases in a sequence of the assembly), with $K_{\mathrm{total}} = |\mathcal{A}| \ge 1$, that is, the assembly has at least one such window, and let $\mathcal{R}$ be the set of $k$-mers present in high-accuracy reads of the same individual. Let $K_{\mathrm{shared}}$ be the number of assembly $k$-mers that occur in $\mathcal{R}$, and $K_{\mathrm{asm}} = K_{\mathrm{total}} - K_{\mathrm{shared}}$ the number found only in the assembly.

**Definition.** Assume the reads cover the whole genome, so that every correct assembly $k$-mer appears in $\mathcal{R}$, and that consensus errors occur independently at each base with probability $E$. A $k$-mer is error-free with probability $(1-E)^k$, so the per-base accuracy is estimated by
$$P = \left(\frac{K_{\mathrm{shared}}}{K_{\mathrm{total}}}\right)^{1/k}, \qquad E = 1 - P = 1 - \left(1 - \frac{K_{\mathrm{asm}}}{K_{\mathrm{total}}}\right)^{1/k},$$
reported on the phred scale as
$$\mathrm{QV} = -10\log_{10} E ,$$
with $\mathrm{QV} = +\infty$ when $E = 0$, that is, when every assembly $k$-mer occurs in $\mathcal{R}$ ($K_{\mathrm{asm}} = 0$). QV $30$ corresponds to accuracy $99.9\%$ and QV $40$ to $99.99\%$.

## Expansion

Under independent per-base errors a $k$-mer survives without error with probability $P^k$, so the observed survival fraction $K_{\mathrm{shared}}/K_{\mathrm{total}}$ (a containment score) estimates $P^k$ and its $k$-th root estimates $P$. For small $E$, $E \approx K_{\mathrm{asm}}/(k K_{\mathrm{total}})$: each base error destroys up to $k$ overlapping $k$-mers. The estimate is biased downward when genuine genome sequence is missing from the reads (low or uneven coverage), because correct assembly $k$-mers are then counted as errors, and upward when an erroneous assembly $k$-mer happens to occur in the reads, for example in high-copy repeats. Because nothing is aligned, the measure also covers repeats and low-coverage regions that mapping-based variant calls exclude.

## Sources

- A. Rhie, B. P. Walenz, S. Koren and A. M. Phillippy, "Merqury: reference-free quality, completeness, and phasing assessment for genome assemblies", Genome Biology 21 (2020), 245, Methods ("Consensus quality (QV) estimation"), <https://doi.org/10.1186/s13059-020-02134-9>, PMCID PMC7488777.
