# Factors of the haplotyping model

For $n$ reads and $m$ sites: an observation factor
$P(o_{ij} \mid r_i, h_j)$ for each read $i$ and site $j$ (a factor of the joint law exactly when
read $i$ covers site $j$, `ReadData.IsFactor`), the prior $P(r_i)$ of each read origin and the
prior $P(h_j)$ of each haplotype allele.
