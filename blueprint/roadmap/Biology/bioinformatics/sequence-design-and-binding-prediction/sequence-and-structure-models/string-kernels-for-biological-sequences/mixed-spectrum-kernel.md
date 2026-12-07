# Mixed spectrum kernel

This page defines a string kernel that combines spectrum kernels for several substring lengths, so that it compares two biological sequences by their shared substrings of every length up to a chosen maximum.

Let $\Sigma$ be a finite alphabet (nucleotides or amino acids), $\Sigma^*$ the set of finite strings over $\Sigma$, and $x, x' \in \Sigma^*$ sequences. For $d \ge 1$, $\Sigma^d$ is the set of strings of length $d$ (the $d$-mers), and $\Phi_d(x)_s$ is the number of occurrences of the $d$-mer $s$ in $x$. The $d$-spectrum kernel is $k^{\mathrm{spec}}_d(x, x') = \sum_{s \in \Sigma^d} \Phi_d(x)_s\, \Phi_d(x')_s$. Let $\ell \ge 1$ be the largest substring length considered, and let $\beta_1, \dots, \beta_\ell$ be weights for the substring lengths $d = 1, \dots, \ell$.

**Definition.** For $\ell \ge 1$, the mixed spectrum kernel with nonnegative weights $\beta_1, \dots, \beta_\ell$ is $k^{\mathrm{mix}}_\ell = \sum_{d=1}^{\ell} \beta_d\, k^{\mathrm{spec}}_d$, that is, $k^{\mathrm{mix}}_\ell(x, x') = \sum_{d=1}^{\ell} \beta_d\, k^{\mathrm{spec}}_d(x, x')$.

## Expansion

Exact $k$-mer matching becomes rare for large $\ell$, which degrades the plain spectrum kernel, while the mixed spectrum kernel keeps contributions from shorter matches.

## Sources

- A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf, G. Rätsch, "Support vector machines and kernels for computational biology", PLoS Computational Biology (2008), section "Kernels describing ℓ-mer content", Eq. (12), <https://doi.org/10.1371/journal.pcbi.1000173> (PMC2547983).
