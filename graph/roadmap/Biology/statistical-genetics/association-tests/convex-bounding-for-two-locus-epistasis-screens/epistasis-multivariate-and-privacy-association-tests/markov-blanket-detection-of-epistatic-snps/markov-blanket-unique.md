# Markov Blanket unique

In a faithful Bayesian network of finitely many discrete genotype and disease variables,
the minimal Markov blanket of disease status `T` is unique and consists precisely of its
parents, children and other parents of its children, excluding `T` itself.
The joint law is the existing factorized Bayesian-network law `b.joint`.

For every genotype assignment of nonzero marginal probability, the conditional disease law
given all genotypes equals the conditional law given the blanket genotypes. No strict
positivity of the joint law is assumed. Finite nonempty state spaces encode the possible
genotypes and disease states in a common alphabet.

A faithful binary collider `0 → 2 ← 1` witnesses that a SNP can be marginally independent
of disease status and still belong to its unique blanket as a co-parent of an interaction.

## Sources

- B. Han, M. Park and X.-W. Chen, "A Markov blanket-based method for detecting causal SNPs in GWAS", BMC Bioinformatics 11 (Suppl. 3) (2010), S5, Methods, "Markov Blanket": Theorem 1 (uniqueness under faithfulness), the description of the blanket as parents, children and spouses, and the remark that the blanket determines the distribution of `T`, https://doi.org/10.1186/1471-2105-11-S3-S5. Faithfulness here is the two-sided notion (conditional independence exactly when d-separated); Definition 1 there, as printed, states only that every independence entailed by the graph holds in the joint law. The binary collider witness is not from that source.
