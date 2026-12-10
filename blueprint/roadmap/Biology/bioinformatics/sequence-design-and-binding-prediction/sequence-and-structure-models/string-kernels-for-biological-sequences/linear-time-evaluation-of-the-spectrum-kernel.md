# Linear-time evaluation of the spectrum kernel

This page asks how fast the spectrum kernel of two biological sequences can be computed, given that its feature space grows exponentially with the substring length.

Let $\Sigma$ be a finite alphabet (nucleotides or amino acids), with $|\Sigma|$ letters, and let $x, x' \in \Sigma^*$ be finite sequences of lengths $|x|$ and $|x'|$. For $\ell \ge 1$, $\Sigma^\ell$ is the set of strings of length $\ell$ (the $\ell$-mers). $\Phi_\ell(x)_s$ is the number of occurrences of the $\ell$-mer $s$ in $x$. The $\ell$-spectrum kernel is $k^{\mathrm{spec}}_\ell(x, x') = \sum_{s \in \Sigma^\ell} \Phi_\ell(x)_s\, \Phi_\ell(x')_s$, the inner product of the count vectors $\Phi_\ell(x)$ and $\Phi_\ell(x')$.

**Theorem.** Although the feature space of $k^{\mathrm{spec}}_\ell$ has dimension $|\Sigma|^\ell$, the kernel can be evaluated in time linear in $|x| + |x'|$ because only $\ell$-mers occurring in the sequences contribute (for example by sorting or hashing their $\ell$-mers, or with suffix structures).

## Sources

- A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf, G. Rätsch, "Support vector machines and kernels for computational biology", PLoS Computational Biology (2008), section "Kernels describing ℓ-mer content", text after Eq. (11), <https://doi.org/10.1371/journal.pcbi.1000173> (PMC2547983).
