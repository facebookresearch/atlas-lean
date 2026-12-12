# The likelihood from the class weights

For a recombination probability `π_r` in a field
with `π_c = stayProb |H| π_r ≠ 0` and a node index `b`, with `ρ = π_r / π_c`,
`P(h_b | G, H) = π_c ^ |h_b| * ∑_{a ∈ A_b} |S^a_b| * classWeight H h len ρ b a`, where `|h_b|` is
the number of base pairs of a mosaic of `h_b`.

## Sources

- Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eq. (5).
