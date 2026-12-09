# FoxoG statistic for oxidation artifacts

This page defines a per-variant statistic for paired-end sequencing. It measures how strongly the reads supporting a candidate $C \to A$ / $G \to T$ variant favour one read orientation, and it explains how the statistic separates oxidative DNA damage from true mutations.

In paired-end sequencing, oxidation of guanine to 8-oxoguanine during library preparation produces artifactual $G \to T$ changes observed only in the first read of a pair (read 1) and the complementary $C \to A$ changes observed only in the second read (read 2).

**Definition.** For a candidate $C \to A$ / $G \to T$ variant supported by $a$ alternate-allele reads, let $a_{\mathrm{ox}}$ be the number of those reads in the artifact orientation ($G \to T$ on read 1 or $C \to A$ on read 2). The **FoxoG** statistic is

$$\mathrm{FoxoG} = \frac{a_{\mathrm{ox}}}{a} \in [0,1].$$

For a true mutation the read in which the change is seen is unrelated to the change, so real mutations are not read-orientation specific. Under the model in which each of the $a$ alternate-allele reads of a true mutation independently lands in the artifact orientation with probability $\tfrac12$, $a_{\mathrm{ox}} \sim \mathrm{Binomial}(a, \tfrac12)$ (the number of successes in $a$ independent trials, each with success probability $\tfrac12$), and FoxoG concentrates near $\tfrac12$ as $a$ grows. For an oxidation artifact, whose changes appear only in the artifact orientation, FoxoG is near $1$. A filter calls a variant artifactual when FoxoG is high relative to the evidence for the variant. That evidence is measured by the caller's tumour log-odds score, the estimated log odds that the observed number of alternate-allele reads from the tumour sample could have arisen from a reference allele. The filter therefore removes low-allelic-fraction calls with extreme orientation bias while it keeps real low-fraction mutations.

## Expansion

Orientation is informative because oxidative damage happens on one physical strand before amplification, and the library structure fixes which sequencing read reports that strand. For real variants both strands carry the change, so either read can report it. Under random fragment orientation, modelled as each alternate read independently landing in the artifact orientation with probability one half, FoxoG is a binomial proportion whose spread shrinks as $a^{-1/2}$. That is why it must be combined with the strength of the variant evidence: at low read support a real variant can show high FoxoG by chance. Filters based on FoxoG and the log-odds score were trained on 31 tumour samples in the $\mathrm{CCG} \to \mathrm{CAG}$ context.

## Sources

- M. Costello, T. J. Pugh, T. J. Fennell, et al., "Discovery and characterization of artifactual mutations in deep coverage targeted capture sequencing data due to oxidative DNA damage during sample preparation", Nucleic Acids Research 41 (2013), e67, <https://doi.org/10.1093/nar/gks1443> (PMC3616734), Results "Development of a filter-based method for removing oxidation artifacts from sequencing data during mutation calling".
