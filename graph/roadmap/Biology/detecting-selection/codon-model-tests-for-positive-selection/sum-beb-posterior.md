# The Bayes empirical Bayes posterior class probabilities of a site sum to 1

For a site
model $M$, codon model data $D$, a finite grid of parameter vectors $\theta_g$ with prior weights
$\pi_g$ and an alignment $X$ with $\sum_g \pi_g L_g \ne 0$, where $L_g$ is the likelihood of the
alignment at $\theta_g$, the averages $\sum_g w_g \Pr_{\theta_g}(k \mid x_h)$ sum to $1$ over the
classes $k$ at every site $h$, with $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$,
$\Pr_{\theta_g}(k \mid x_h) = p_k f(x_h \mid \omega_k) / \sum_j p_j f(x_h \mid \omega_j)$ at the
proportions $p_k$ and ratios $\omega_k$ of $\theta_g$, and $a/0$ read as $0$.

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models With Heterogeneous ω Across Sites", for the Bayes empirical Bayes posterior probabilities; derived here.
