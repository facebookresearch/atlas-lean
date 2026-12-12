# With all prior weight on one point, BEB is NEB: mean of ω

For a site model $M$, codon
model data $D$, a finite grid of parameter vectors $\theta_g$ and an alignment $X$, if the prior
weights are $c \ne 0$ at the grid point $g_0$ and $0$ elsewhere, and the likelihood of the
alignment at $\theta_{g_0}$ is nonzero, then at every site $h$ the average
$\sum_g w_g \sum_k \Pr_{\theta_g}(k \mid x_h)\,\omega_k(\theta_g)$, with
$w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$ for the likelihoods $L_g$ of the alignment, is
$\sum_k \Pr_{\theta_{g_0}}(k \mid x_h)\,\omega_k(\theta_{g_0})$, with
$\Pr_\theta(k \mid x_h) = p_k f(x_h \mid \omega_k) / \sum_j p_j f(x_h \mid \omega_j)$ at the
proportions $p_k$ and ratios $\omega_k = \omega_k(\theta)$ of $\theta$ and $a/0$ read as $0$.

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models With Heterogeneous ω Across Sites", for the posterior mean of $\omega$; derived here.
