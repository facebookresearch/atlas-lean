# Recombination likelihood of a haplotype prefix

For a recombination probability `π_r`
and a node index `b`, the likelihood of `h_b` is the sum of the probabilities of its mosaics,
with `π_c = stayProb |H| π_r` for the number `|H|` of haplotype indices:
`P(h_b | G, H) = ∑_{x ∈ χ(h_b)} π_r ^ R(x) * π_c ^ (|x| - R(x))`.

## Sources

- Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2, Eq. (2).
