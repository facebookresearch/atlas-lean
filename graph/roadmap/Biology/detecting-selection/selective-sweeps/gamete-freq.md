# Sample gamete frequencies of two sites

For a sample `h` of `n` haplotypes, where `h k i` is
the allele (`true` or `false`) of haplotype `k` at site `i`, `gameteFreq h i j g` is the fraction of
haplotypes `k` whose allele pair `(h k i, h k j)` equals `g`: `g.1` is the allele at site `i` and
`g.2` the allele at site `j`. For `n = 0` the division by `n` returns `0`.

## Sources

- Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics 167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple summary statistics*, where LD is measured between two polymorphic sites of a sample.
