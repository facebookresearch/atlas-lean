# Minimum error correction score

**Minimum error correction score** (Hashemi, Zhu and Vikalo, *BMC Genomics* 19 (Suppl 4)
(2018) 191, Eq. (4)). For reads `R` (`R i j = some a` when read $i$ shows allele $a$ at site $j$,
`none` when it does not cover $j$) and haplotypes `V` (`V j p` the allele of haplotype $p$ at
site $j$), with $k \ge 1$ haplotypes,

$$\mathrm{MEC} = \sum_{i=1}^n \min_{p \in [k]} \sum_{j=1}^m d(\mathcal R_{ij:}, \mathcal V_{jp:}),$$

the number of covered fibres to change so that every read agrees with one haplotype.
