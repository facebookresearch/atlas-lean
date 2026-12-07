# Weighted degree kernel

This page defines a string kernel for biological sequences of one fixed length. The kernel compares substrings of several lengths only at the same position in both sequences, so it uses positional information in the way a position weight matrix does.

Let $\Sigma$ be a finite alphabet (nucleotides or amino acids) and $x, x' \in \Sigma^L$ sequences of a common length $L$. Let $\ell$ with $1 \le \ell \le L$ be the largest substring length considered. $\mathbf 1\{A\}$ equals $1$ when the condition $A$ holds and $0$ otherwise.

**Definition.** Weighted degree kernel. For sequences of a common length $L$, with $x[l : l + d]$ the substring of length $d$ starting at position $l$,
$$k^{\mathrm{WD}}_\ell(x, x') = \sum_{d=1}^{\ell} \beta_d \sum_{l=1}^{L - d + 1} \mathbf 1\big\{x[l : l + d] = x'[l : l + d]\big\}, \qquad \beta_d = \frac{2(\ell - d + 1)}{\ell(\ell + 1)},$$
the suggested weights decreasing linearly in $d$ and summing to $1$.

## Expansion

The weights $\beta_d$ sum to $\frac{2}{\ell(\ell+1)}\sum_{d=1}^{\ell}(\ell - d + 1) = 1$. The decreasing weights compensate for the fact that a matching substring of length $d$ also produces matches of all its shorter substrings. Positive semidefiniteness of an explicit inner product is $\sum_{a,b} c_a c_b \langle \Phi(x_a), \Phi(x_b)\rangle = \|\sum_a c_a \Phi(x_a)\|^2 \ge 0$. The weighted degree kernel keeps contributions from shorter matches when exact matches of length $\ell$ are rare. In the source's splice-site recognition example, adding positional information (weighted degree kernel) markedly improved accuracy over the spectrum kernel.

## Sources

- A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf, G. Rätsch, "Support vector machines and kernels for computational biology", PLoS Computational Biology (2008), section "Kernels using positional information", Eq. (13), <https://doi.org/10.1371/journal.pcbi.1000173> (PMC2547983).
