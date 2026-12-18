# Allele indicator matrix of a sample

Entry `(i, k)` of `alleleMatrix h` is `1` if haplotype
`k` carries allele `true` at site `i` and `0` otherwise. Its rows, one per site, are the variables
whose `empiricalPearson` correlation squares to `r²`.

## Sources

- Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics 167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple summary statistics*, which measures LD between two polymorphic sites by `r²` (Hill and Robertson 1968).
