# FoxoG: read-orientation bias at a candidate variant

Let $a$ and $a_{\mathrm{ox}}$ be nonnegative integers counting, respectively, the reads supporting the alternate allele and those among them in the artifact orientation. If $a > 0$ and $a_{\mathrm{ox}} \le a$, **FoxoG** is the real fraction

$$\mathrm{FoxoG} = \frac{a_{\mathrm{ox}}}{a} \in [0,1].$$

There is no value when $a = 0$ or $a_{\mathrm{ox}} > a$. This differs from a [valid fraction](../../foxo-g-mem-icc.md) of zero, which occurs when there is alternate support but none of it has the artifact orientation.

## Expansion

For oxidative DNA damage, the artifact orientation corresponds to $G \to T$ on instrument read 1 or $C \to A$ on instrument read 2. When the substitution is reported on the forward reference strand, count read 1 aligned forward or read 2 aligned reverse for $G \to T$, and read 1 aligned reverse or read 2 aligned forward for $C \to A$.

For the behaviour of FoxoG under the [null model](../../has-law-null-count.md), see its [mean](../../foxo-g-mean.md) and [standard deviation](../../foxo-g-stddev.md). The [orientation filter](../../not-passes-oxo-gfilter-iff.md) combines FoxoG with the tumour log-odds score.

The [sample-level ArtQ score and its threshold](../../sample-art-q-gt-thirty-iff.md) use a different denominator: all eligible base calls, not just the reads supporting one variant.

## Sources

- M. Costello, T. J. Pugh, T. J. Fennell, et al., "Discovery and characterization of artifactual mutations in deep coverage targeted capture sequencing data due to oxidative DNA damage during sample preparation", Nucleic Acids Research 41 (2013), e67, <https://doi.org/10.1093/nar/gks1443> (PMC3616734), Results "Discovery and initial characterization of a low allelic fraction artifact" and "Development of a filter-based method for removing oxidation artifacts".
