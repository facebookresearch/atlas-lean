# Read data for single-individual haplotyping

An instance with $n$ reads and $m$
heterozygous sites, numbered from $0$: a phasing matrix $M \in \{0, 1, -\}^{n \times m}$, where
$M_{ij}$ is the allele that read $i$ shows at site $j$, or $-$ if read $i$ does not cover $j$,
and an error matrix $Q \in [0, 1)^{n \times m}$ of per-base error probabilities. Every read
covers at least one site, so that its first and last covered sites exist.
