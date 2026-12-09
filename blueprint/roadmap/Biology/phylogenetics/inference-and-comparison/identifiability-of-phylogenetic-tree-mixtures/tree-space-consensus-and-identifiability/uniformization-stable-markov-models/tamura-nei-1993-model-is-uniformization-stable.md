# Tamura-Nei 1993 model is uniformization stable

This page concerns the Tamura–Nei 1993 model of DNA evolution, a time-reversible model on four nucleotides. It asks whether subtracting the identity from each Markov matrix $e^{Qt}$ of the model gives back a rate matrix of the same model.

**Setting.** Let $\mathcal L_4$ be the $4\times 4$ zero row sum matrices and $\mathcal L_4^+$ the rate matrices, which are the zero row sum matrices with non-negative off-diagonal entries. A set $\mathcal M\subseteq\mathcal L_4^+$ is *uniformization stable* if $e^{Qt}-I_4\in\mathcal M$ for all $Q\in\mathcal M$ and $t\ge0$, where $e^{Qt}$ is the matrix exponential and $I_4$ the identity matrix. Rows and columns are labelled by the nucleotides in the order $A,G,C,T$. For a strictly positive distribution $\pi=(\pi_1,\pi_2,\pi_3,\pi_4)$, with each $\pi_i>0$ and $\sum_i\pi_i=1$, let $\mathrm{TN}_\pi^+$ be the set of rate matrices

$$Q=\begin{pmatrix}\ast&\pi_2\kappa_1&\lambda\pi_3&\lambda\pi_4\\ \pi_1\kappa_1&\ast&\lambda\pi_3&\lambda\pi_4\\ \lambda\pi_1&\lambda\pi_2&\ast&\pi_4\kappa_2\\ \lambda\pi_1&\lambda\pi_2&\pi_3\kappa_2&\ast\end{pmatrix},\qquad \kappa_1,\kappa_2,\lambda\ge0,$$

where each diagonal entry $\ast$ makes its row sum zero. Here $\kappa_1$ is the rate parameter for transitions between the purines $A,G$, $\kappa_2$ is the rate parameter for transitions between the pyrimidines $C,T$, and $\lambda$ is the rate parameter for all transversions. The Tamura–Nei 1993 model is $\mathrm{TN}^+=\bigcup_\pi\mathrm{TN}_\pi^+$.

**Theorem.** The Tamura–Nei 1993 model is uniformization stable.

## Depends on

- [Uniformization stability is equivalent to a Jordan algebra](uniformization-stability-is-equivalent-to-a-jordan-algebra.md)

## Proof depends on

- [Uniformization stability is equivalent to a Jordan algebra](uniformization-stability-is-equivalent-to-a-jordan-algebra.md)

## Expansion

Each fixed-$\pi$ slice $\mathrm{TN}_\pi^+$ of the Tamura–Nei model is a minimal linear model whose span is a Jordan algebra, which gives the theorem.

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Theorem 3.5.
