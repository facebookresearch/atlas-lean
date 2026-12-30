# k-mer consensus quality value

The assembly and the reads are finite multisets of sequences over an alphabet with decidable equality. Compare windows as words, without identifying reverse complements.

**Setting.** Fix an integer $k \ge 1$. Let $\mathcal{A}$ be the multiset of $k$-mers of a genome assembly (one for each window of $k$ consecutive bases in a sequence of the assembly), with $K_{\mathrm{total}} = |\mathcal{A}| \ge 1$, that is, the assembly has at least one such window, and let $\mathcal{R}$ be the set of $k$-mers present in high-accuracy reads of the same individual. Let $K_{\mathrm{shared}}$ be the number of assembly $k$-mers that occur in $\mathcal{R}$, and $K_{\mathrm{asm}} = K_{\mathrm{total}} - K_{\mathrm{shared}}$ the number found only in the assembly.

**Consensus quality.** Assume the reads contain every correct assembly $k$-mer, and that errors occur independently with probability $e$ at each base. A window is then error-free with probability $(1-e)^k$. This motivates the estimates below; the calculation itself needs only the window counts. Estimate the per-base accuracy by $P$ and the error probability by $E$:

$$P = \left(\frac{K_{\mathrm{shared}}}{K_{\mathrm{total}}}\right)^{1/k}, \qquad E = 1 - P = 1 - \left(1 - \frac{K_{\mathrm{asm}}}{K_{\mathrm{total}}}\right)^{1/k}.$$

The consensus quality value is an extended real number. For $E>0$, report the estimate on the phred scale as

$$\mathrm{QV} = -10\log_{10} E .$$

For $E=0$ set $\mathrm{QV}=+\infty$. This occurs [exactly when every assembly $k$-mer occurs in the reads](quality-value-eq-top-iff.md), or equivalently when $K_{\mathrm{asm}}=0$. [QV $30$](quality-value-eq-thirty-iff.md) corresponds to accuracy $99.9\%$ and [QV $40$](quality-value-eq-forty-iff.md) to $99.99\%$.

**Boundary conventions.** Outside the intended range, use the formula for $P$ with division by zero giving zero and any zeroth power giving one. Thus $k=0$ gives $P=1$ and infinite quality, while $k\ge 1$ with no assembly windows gives $P=0$ and quality zero.

**Related measure.** [k-mer completeness](k-mer-completeness.md) reverses the comparison: it asks which distinct reliable read $k$-mers occur in the assembly.

## Remarks

The source's claims beyond the statement above.

Under independent per-base errors a $k$-mer survives without error with probability $(1-e)^k$, so the observed survival fraction $K_{\mathrm{shared}}/K_{\mathrm{total}}$ (a containment score) estimates $(1-e)^k$ and its $k$-th root estimates $1-e$. For small $E$, $E \approx K_{\mathrm{asm}}/(k K_{\mathrm{total}})$: each base error destroys up to $k$ overlapping $k$-mers. The accuracy estimate is biased downward when genuine genome sequence is missing from the reads (low or uneven coverage), because correct assembly $k$-mers are then counted as errors, and upward when an erroneous assembly $k$-mer happens to occur in the reads, for example in high-copy repeats. Because nothing is aligned, the measure also covers repeats and low-coverage regions that mapping-based variant calls exclude. With parental reads, the same set operations on inherited haplotype-specific $k$-mers ("hap-mers") give haplotype completeness. Phase-block statistics are not set statistics: reordering the same hap-mers along the assembly leaves their sets and counts unchanged but can change the runs. They use the positions and order of the hap-mers along each assembled sequence together with a switch criterion; Merqury defines a phase block as a continuous stretch with at least two hap-mers from the same haplotype and by default tolerates up to $100$ hap-mer switches per $20$ kbp within a block as short-range switches, counting each as a switch error.

## Sources

- A. Rhie, B. P. Walenz, S. Koren and A. M. Phillippy, "Merqury: reference-free quality, completeness, and phasing assessment for genome assemblies", Genome Biology 21 (2020), 245, Methods ("K-mer completeness", "Consensus quality (QV) estimation" and "Phase block statistics and switch error") (not read; unverified), <https://doi.org/10.1186/s13059-020-02134-9>, PMCID PMC7488777.
