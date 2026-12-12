# Squared correlation `r²` of two sites

With `x = gameteFreq h i j`,
`rSq h i j = D² / (p_A p_a p_B p_b)`, where `D = x_AB x_ab − x_Ab x_aB` is `linkageDiseq x` and
`p_A`, `p_a` (resp. `p_B`, `p_b`) are the frequencies of the alleles `true`, `false` at site `i`
(resp. site `j`). It is the squared sample correlation of the two allele indicators
(`rSq_eq_empiricalPearson_sq`). If one of the two sites carries a single allele, then
`rSq h i j = 0` (`rSq_eq_zero_of_forall_eq` with `rSq_comm`).

## Sources

- Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics 167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple summary statistics*, which measures LD between two polymorphic sites by `r²` (Hill and Robertson 1968).
