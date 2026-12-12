# The posterior class probabilities of a site sum to 1

For a site model $M$ with class
proportions $p_k$ and ratios $\omega_k$ at the parameters $\theta$, codon model data $D$ and leaf
codons $x$ with nonzero site likelihood $f(x) = \sum_j p_j f(x \mid \omega_j) \ne 0$, the values
$\Pr(k \mid x) = p_k f(x \mid \omega_k) / f(x)$ sum to $1$ over the classes $k$.

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", for the posterior probabilities; derived here.
