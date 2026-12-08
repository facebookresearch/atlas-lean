# Expected plasma homolog-I fraction

Expected homolog-I fraction at a heterozygous, phased maternal locus. The mother has one copy of
each homolog; `true` and `false` label homologs I and II. The vector `v` lists the `n` maternally
inherited fetal copies, and the fetus also has one paternally inherited copy. The paternal match has
law $\mathrm{transmit}(\mathtt{true}, \mathtt{false})$, encoding equal probabilities of matching
either maternal allele. Each maternal copy has weight $1 - f$ and each fetal copy weight $f$. This
weighted-copy ratio represents the plasma allelic fraction for $0 \le f < 1$.
