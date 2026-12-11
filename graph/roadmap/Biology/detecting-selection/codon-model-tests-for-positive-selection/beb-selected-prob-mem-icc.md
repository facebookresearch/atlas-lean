# The Bayes empirical Bayes posterior probability of positive selection is a probability

For an admissible site model $M$, admissible codon model data $D$, a finite grid of parameter
vectors $\theta_g$ in the parameter set of $M$ with nonnegative prior weights $\pi_g$ and an
alignment $X$ with $\sum_g \pi_g L_g \ne 0$, where $L_g$ is the likelihood of the alignment at
$\theta_g$, the average $\sum_g w_g \Pr_{\theta_g}(\omega > 1 \mid x_h)$ lies in $[0, 1]$ at every
site $h$, with $w_g = \pi_g L_g / \sum_{g'} \pi_{g'} L_{g'}$ and
$\Pr_{\theta_g}(\omega > 1 \mid x_h)$ the sum of
$p_k f(x_h \mid \omega_k) / \sum_j p_j f(x_h \mid \omega_j)$ over the classes $k$ with
$\omega_k > 1$ at the proportions $p_k$ and ratios $\omega_k$ of $\theta_g$, and $a/0$ read as
$0$.

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, "Beginner's Guide on the Use of PAML to Detect Positive Selection", Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models With Heterogeneous ω Across Sites", for the posterior probability Pr(w > 1); derived here.
