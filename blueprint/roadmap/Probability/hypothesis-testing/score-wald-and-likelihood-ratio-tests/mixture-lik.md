# Finite mixture likelihood

For $K$ classes with proportions $w_k$, a family of component
likelihoods $f(\theta, x)$ and class parameters $\theta_k$, the likelihood of an observation $x$
is $\sum_{k} w_k f(\theta_k, x)$. No sign or normalization condition is imposed on the $w_k$.

## Sources

- S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (site models treat $\omega$ at a site as a random variable from a statistical distribution), and Table 1 (site classes).
