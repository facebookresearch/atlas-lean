# Expected feature decreases in its weight

This page concerns one feature of an RNA design, such as its energy in one target structure or its GC content. It asks how the expected value of that feature responds when its weight changes in the weighted Boltzmann distribution over designs for several target structures.

Let $R_1, \dots, R_k$ be secondary structures on positions $1,\dots,n$. A sequence $S \in \{A,C,G,U\}^n$ is a **valid design** if every pair $(i,j) \in \bigcup_\ell R_\ell$ is canonical ($\{S_i, S_j\} \in \{AU, GC, GU\}$). Each feature $F_\ell(S)$ is the energy of $S$ folded into $R_\ell$ for $\ell = 1,\dots,k$, and $F_0(S)$ is the GC content of $S$. For weights $\pi = (\pi_0,\dots,\pi_k) > 0$ the target distribution is

$$\mathbb{P}(S \mid \pi) = \frac{1}{Z_\pi}\prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)} ,$$

on valid designs $S$, where $Z_\pi = \sum_S \prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)}$ sums over all valid designs $S$. The expected value of feature $F_\ell$ is $\mathbb{E}(F_\ell \mid \pi) = \sum_S F_\ell(S)\,\mathbb{P}(S \mid \pi)$, the sum over all valid designs $S$.

**Lemma.** For each $\ell \in \{0,\dots,k\}$, with the other weights held fixed, $\mathbb{E}(F_\ell \mid \pi)$ decreases in $\pi_\ell$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), Section "Extension to multidimensional Boltzmann sampling", <https://doi.org/10.1186/s12859-019-2784-7>, PMCID: PMC6482512.
