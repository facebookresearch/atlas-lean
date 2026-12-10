# Expected fraction of the genome two haploid parasites share IBD

For a probability law
`μ` on finitely many genome-wide outcomes `g : G` and loci `Fin L`, where `lab g l i` is the
founder whose allele copy the parasite `i` carries at locus `l`, the expectation under `μ` of the
fraction `#{l | lab g l i = lab g l j} / L` of loci at which `i` and `j` carry the same founder's
copy, `∑ g, (μ g).toReal * (#{l | lab g l i = lab g l j} / L)` (`0` when `L = 0`).

## Sources

- W. Wong et al., *MalKinID*, Genetics 229 (2025), iyae197, Introduction and Fig. 1a: genetic relatedness is the proportion of the genome that two parasites share IBD.
