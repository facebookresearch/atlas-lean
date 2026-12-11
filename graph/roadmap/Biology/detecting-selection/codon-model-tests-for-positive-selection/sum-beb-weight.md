# The posterior weights of the grid sum to 1

For a site model $M$, codon model data $D$, a
finite grid of parameter vectors $\theta_g$ with prior weights $\pi_g$ and an alignment $X$ with
$\sum_g \pi_g L_g \ne 0$, where $L_g$ is the likelihood of the alignment at $\theta_g$, the
weights $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$ sum to $1$.

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", for the Bayes empirical Bayes method; derived here.
