# Spectrum kernel

This page defines a string kernel that compares two biological sequences by their counts of substrings of one fixed length, wherever those substrings occur in the sequences.

Let $\Sigma$ be a finite alphabet (nucleotides or amino acids), $\Sigma^*$ the set of finite strings over $\Sigma$, and $x, x' \in \Sigma^*$ sequences. For $\ell \ge 1$, $\Sigma^\ell$ is the set of the $|\Sigma|^\ell$ strings of length $\ell$ (the $\ell$-mers), where $|\Sigma|$ is the number of letters in the alphabet. $\mathbb N^{\Sigma^\ell}$ is the set of vectors of nonnegative integers indexed by $\Sigma^\ell$, and $\langle u, v \rangle = \sum_{s \in \Sigma^\ell} u_s v_s$ is the inner product of two such vectors.

**Definition.** Spectrum kernel. For $\ell \ge 1$ let $\Phi_\ell(x) \in \mathbb N^{\Sigma^\ell}$ have coordinate $\Phi_\ell(x)_s$ equal to the number of occurrences of the $\ell$-mer $s$ in $x$. The $\ell$-spectrum kernel is
$$k^{\mathrm{spec}}_\ell(x, x') = \langle \Phi_\ell(x), \Phi_\ell(x') \rangle = \sum_{s \in \Sigma^\ell} \Phi_\ell(x)_s\, \Phi_\ell(x')_s.$$

## Expansion

Positive semidefiniteness of an explicit inner product is $\sum_{a,b} c_a c_b \langle \Phi(x_a), \Phi(x_b)\rangle = \|\sum_a c_a \Phi(x_a)\|^2 \ge 0$. Exact $k$-mer matching becomes rare for large $\ell$, which degrades the plain spectrum kernel. Since polynomial and Gaussian kernels are functions of a base inner product, sequence kernels can be plugged into them to obtain more complex decision boundaries.

## Sources

- A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf, G. Rätsch, "Support vector machines and kernels for computational biology", PLoS Computational Biology (2008), section "Kernels describing ℓ-mer content", Eq. (11), <https://doi.org/10.1371/journal.pcbi.1000173> (PMC2547983).
