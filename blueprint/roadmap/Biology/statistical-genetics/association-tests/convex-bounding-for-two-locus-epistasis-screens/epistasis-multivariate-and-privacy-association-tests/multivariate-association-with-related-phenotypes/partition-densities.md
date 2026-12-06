# Partition Densities

Four real-valued functions attached to a partition, read as fully specified
(prior-integrated) conditional densities: $p(Y_U)$ of the unassociated traits (C1, hence no
genotype argument), $p(Y_D \mid Y_U, g)$ and $p(Y_D \mid Y_U)$ of the directly associated
traits given the unassociated ones, with (`pD`) and without (`pD₀`) the genotype, and
$p(Y_I \mid Y_U, Y_D)$ of the indirectly associated traits (C2, hence shared by both
models). The structure imposes no nonnegativity or normalization; the module's theorem
assumes the positivity it uses at the observed data.
