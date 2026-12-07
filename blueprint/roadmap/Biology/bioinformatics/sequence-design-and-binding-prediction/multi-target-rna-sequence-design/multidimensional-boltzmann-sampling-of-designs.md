# Multidimensional Boltzmann sampling of designs

This page names the sampling procedure for RNA designs with several target structures. The procedure draws designs from a calibrated weighted Boltzmann distribution and keeps only those designs whose energies lie close to prescribed targets.

Let $R_1, \dots, R_k$ be secondary structures on positions $1,\dots,n$. A sequence $S \in \{A,C,G,U\}^n$ is a **valid design** if every pair $(i,j) \in \bigcup_\ell R_\ell$ is canonical ($\{S_i, S_j\} \in \{AU, GC, GU\}$). Each feature $F_\ell(S)$ is the energy of $S$ folded into $R_\ell$ for $\ell = 1,\dots,k$, and $F_0(S)$ is the GC content of $S$. For weights $\pi = (\pi_0,\dots,\pi_k) > 0$ the target distribution is

$$\mathbb{P}(S \mid \pi) = \frac{1}{Z_\pi}\prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)} ,$$

on valid designs $S$, where $Z_\pi = \sum_S \prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)}$ sums over all valid designs $S$. The expected value of feature $F_\ell$ is $\mathbb{E}(F_\ell \mid \pi) = \sum_S F_\ell(S)\,\mathbb{P}(S \mid \pi)$. For each $\ell$, $E_\ell^\star$ is a target value: the targeted free energy of $R_\ell$ for $\ell = 1,\dots,k$, and the targeted GC content for $\ell = 0$. A tolerance is a fixed number $\varepsilon \ge 0$.

**Definition.** Given weights $\pi$ with $\mathbb{E}(F_\ell \mid \pi) = E_\ell^\star$ for every $\ell$, drawing sequences from $\mathbb{P}(\cdot \mid \pi)$ and keeping only the sequences $S$ with $F_\ell(S) \in [E_\ell^\star(1-\varepsilon), E_\ell^\star(1+\varepsilon)]$ for each structure $R_\ell$ is multidimensional Boltzmann sampling with a final rejection step to energies within tolerance.

## Depends on

- [Convex weight calibration for target energies](convex-weight-calibration-for-target-energies.md)

## Proof depends on

None.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), Section "Extension to multidimensional Boltzmann sampling", <https://doi.org/10.1186/s12859-019-2784-7>, PMCID: PMC6482512.
