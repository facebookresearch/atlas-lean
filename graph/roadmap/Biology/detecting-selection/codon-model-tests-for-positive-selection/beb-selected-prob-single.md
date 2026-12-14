# With all prior weight on one point, BEB is NEB: positive selection

For a site model $M$,
codon model data $D$, a finite grid of parameter vectors $\theta_g$ and an alignment $X$, if the
prior weights are $c \ne 0$ at the grid point $g_0$ and $0$ elsewhere, and the likelihood of the
alignment at $\theta_{g_0}$ is nonzero, then at every site $h$ the average
$\sum_g w_g \Pr_{\theta_g}(\omega > 1 \mid x_h)$, with $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$
for the likelihoods $L_g$ of the alignment, is $\Pr_{\theta_{g_0}}(\omega > 1 \mid x_h)$, the sum
of the naive empirical Bayes values $p_k f(x_h \mid \omega_k) / \sum_j p_j f(x_h \mid \omega_j)$
at $\theta_{g_0}$ over the classes $k$ with $\omega_k > 1$, with $a/0$ read as $0$.

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", which describes the Bayes empirical Bayes method as an improvement over the naive empirical Bayes method; derived here.
