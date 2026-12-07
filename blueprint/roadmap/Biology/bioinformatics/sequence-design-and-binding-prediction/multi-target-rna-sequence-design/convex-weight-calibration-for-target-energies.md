# Convex weight calibration for target energies

This page concerns the calibration problem in multi-target RNA design. The task is to choose the weights of a Boltzmann distribution over valid designs so that the expected energies of the target structures and the expected GC content equal prescribed target values.

Let $R_1, \dots, R_k$ be secondary structures on positions $1,\dots,n$. A sequence $S \in \{A,C,G,U\}^n$ is a **valid design** if every pair $(i,j) \in \bigcup_\ell R_\ell$ is canonical ($\{S_i, S_j\} \in \{AU, GC, GU\}$). Each feature $F_\ell(S)$ is the energy of $S$ folded into $R_\ell$ for $\ell = 1,\dots,k$, and $F_0(S)$ is the GC content of $S$. For weights $\pi = (\pi_0,\dots,\pi_k) > 0$ the target distribution is

$$\mathbb{P}(S \mid \pi) = \frac{1}{Z_\pi}\prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)} ,$$

on valid designs $S$, where $Z_\pi = \sum_S \prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)}$ sums over all valid designs $S$. The expected value of feature $F_\ell$ is $\mathbb{E}(F_\ell \mid \pi) = \sum_S F_\ell(S)\,\mathbb{P}(S \mid \pi)$, the sum over all valid designs $S$.

For each $\ell$ let $E_\ell^\star$ be a target value. For $\ell = 1,\dots,k$ it is the targeted free energy of $R_\ell$, and for $\ell = 0$ it is the targeted GC content. The **achievable range** is the set of values that the vector $(\mathbb{E}(F_0 \mid \pi),\dots,\mathbb{E}(F_k \mid \pi))$ takes as $\pi$ ranges over positive weight vectors.

**Proposition.** Weights with $\mathbb{E}(F_\ell \mid \pi) = E_\ell^\star$, when they exist (targets inside the achievable range), are found by a convex optimization over $\pi$, for all $\ell = 0,\dots,k$ at once.

## Depends on

None.

## Proof depends on

- [Expected feature decreases in its weight](expected-feature-decreases-in-its-weight.md)

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), Section "Extension to multidimensional Boltzmann sampling", <https://doi.org/10.1186/s12859-019-2784-7>, PMCID: PMC6482512.
