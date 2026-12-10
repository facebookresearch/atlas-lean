# ArtQ: Phred-scaled oxidation artifact rate

This page defines a sample-level metric for paired-end sequencing data. The metric measures how many base calls in a sample are affected by artifacts from oxidative DNA damage, using the read orientation in which those artifacts appear.

In paired-end sequencing, oxidation of guanine to 8-oxoguanine during library preparation produces artifactual $G \to T$ changes observed only in the first read of a pair (read 1) and the complementary $C \to A$ changes observed only in the second read (read 2). An alternate base call is consistent with the artifact orientation when it is $G \to T$ on read 1 or $C \to A$ on read 2.

**Definition.** At the sample level, base calls at reference $C/G$ sites in the damage-prone context are split into alternate calls consistent with the artifact orientation and the mirror-image alternate calls (the same substitution seen in the opposite read). Assuming that errors from all other sources are symmetric between the two orientations, the excess of artifact-consistent over mirror-image calls, divided by the number of base calls, estimates the per-base error rate due to the artifact; **ArtQ** is this rate on the Phred scale, $\mathrm{ArtQ} = -10\log_{10}(\text{rate})$, where $\text{rate}$ is that estimated per-base error rate, so that $\mathrm{ArtQ} > 30$ means fewer than one base in a thousand is affected.

## Expansion

Costello et al. traced the artifact to acoustic shearing of DNA containing reactive contaminants, confirmed 8-oxoguanine formation, and computed ArtQ for more than 50,000 libraries.

## Sources

- M. Costello, T. J. Pugh, T. J. Fennell, et al., "Discovery and characterization of artifactual mutations in deep coverage targeted capture sequencing data due to oxidative DNA damage during sample preparation", Nucleic Acids Research 41 (2013), e67, <https://doi.org/10.1093/nar/gks1443> (PMC3616734), Results "Discovery and initial characterization of a low allelic fraction artifact".
