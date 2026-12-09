# GTR is uniformization stable, nonlinear for n>2

This page concerns the general time-reversible model on $n$ states, which is the union of the fixed-distribution reversible models over all stationary distributions. It asks whether this model is uniformization stable and whether it is a linear model.

**Setting.** Let $\mathcal L_n$ be the $n\times n$ zero row sum matrices and $\mathcal L_n^+$ the rate matrices, which are the zero row sum matrices with non-negative off-diagonal entries. A set $\mathcal M\subseteq\mathcal L_n^+$ of rate matrices is *uniformization stable* if $e^{Qt}-I_n\in\mathcal M$ for all $Q\in\mathcal M$ and $t\ge0$, where $e^{Qt}$ is the matrix exponential and $I_n$ the identity matrix. Such a set is a *linear model* if $\mathcal M=\mathcal L\cap\mathcal L_n^+$ for some linear subspace $\mathcal L\subseteq\mathcal L_n$. For a strictly positive distribution $\pi=(\pi_1,\dots,\pi_n)$ let $D(\pi)=\mathrm{diag}(\pi)$. A rate matrix $Q=(q_{ij})$ is time-reversible with respect to $\pi$ if it satisfies detailed balance $\pi_iq_{ij}=\pi_jq_{ji}$, i.e. $D(\pi)Q=Q^TD(\pi)$. Define

$$\mathrm{GTR}_\pi=\{Q\in\mathcal L_n: D(\pi)Q=Q^TD(\pi)\},\qquad \mathrm{GTR}_\pi^+=\mathrm{GTR}_\pi\cap\mathcal L_n^+,$$

and the general time-reversible model $\mathrm{GTR}^+=\bigcup_\pi\mathrm{GTR}_\pi^+$.

**Theorem.** The general time-reversible model $\mathrm{GTR}^+$ is uniformization stable, and for $n>2$ it is not a linear model.

## Depends on

- [Fixed-pi GTR model is uniformization stable](fixed-pi-gtr-model-is-uniformization-stable.md)

## Proof depends on

- [Fixed-pi GTR model is uniformization stable](fixed-pi-gtr-model-is-uniformization-stable.md)

## Expansion

The model is uniformization stable because $\mathrm{GTR}^+$ is the union of the uniformization stable models $\mathrm{GTR}_\pi^+$. For $n=2$ every chain is reversible. For $n>2$, an explicit sum of reversible rate matrices that is a rate matrix but not reversible shows non-linearity.

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Corollary 3.4.
