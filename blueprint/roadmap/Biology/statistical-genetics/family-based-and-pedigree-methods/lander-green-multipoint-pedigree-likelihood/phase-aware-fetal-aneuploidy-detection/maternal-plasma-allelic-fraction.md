# Maternal Plasma Allelic Fraction

Expected homolog-I fraction at a heterozygous, phased maternal locus. The mother has one
copy of each homolog; `true` and `false` label homologs I and II. The vector `v` lists the
`n` maternally inherited fetal copies, and the fetus also has one paternally inherited copy.
The paternal match has law `transmit (true, false)`, encoding equal probabilities of matching
either maternal allele. Each maternal copy has weight `1 - f` and each fetal copy weight `f`.
This weighted-copy ratio represents the plasma allelic fraction for `0 ≤ f < 1`.
