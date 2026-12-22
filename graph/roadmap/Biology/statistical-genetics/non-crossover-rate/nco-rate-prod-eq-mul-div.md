# The non-crossover rate is `N l / G`

For a genome `Fin G` with `G > 0` and a probability
law `P` on meioses, suppose every meiosis `ω` has `N` pairwise disjoint tracts `T ω i`, of total
length $N l$ (so $l$ is the mean tract length if $N > 0$; when $N = 0$ this condition does not
constrain $l$), whose union is the set `C ω` of converted base pairs, with
`{ω | s ∈ C ω}` measurable for every `s`. Under the uniform law on base pairs, independent of the
meiosis,

`ncoRate (uniform × P) {(s, ω) | s ∈ C ω} = N l / G`.

## Sources

- A. L. Williams, G. Genovese, T. Dyer et al., eLife 4 (2015) e04637 (Materials and methods, "Examination of regions containing clustered NCOs": `R = N × l / G`, with `N` the number of NCO events in a meiosis, `l` their average tract length and `G` the genome length); derived here from `ncoRate_prod_eq_integral_card`.
