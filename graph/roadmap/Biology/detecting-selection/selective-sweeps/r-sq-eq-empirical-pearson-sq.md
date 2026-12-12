# `r²` is the squared sample correlation of the allele indicators

For every sample size `n`,
`rSq h i j` equals the square of `empiricalPearson (alleleMatrix h) i j`, the sample Pearson
coefficient of rows `i` and `j` of the `0/1` allele matrix. For `n ≤ 1`, or when a site carries a
single allele, both sides are `0`.

## Sources

- Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics 167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple summary statistics*, which measures LD between two polymorphic sites by `r²` (Hill and Robertson 1968).
