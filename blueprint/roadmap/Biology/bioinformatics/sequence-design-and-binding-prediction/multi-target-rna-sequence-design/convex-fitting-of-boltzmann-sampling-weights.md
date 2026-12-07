# Convex fitting of Boltzmann sampling weights

This page is about multidimensional Boltzmann sampling of RNA designs for several target structures. It asks how to choose the feature weights so that sampled sequences have, on average, prescribed free energies for each target structure and a prescribed GC content, and how samples are then kept to energies near the targets.

Let $R_1, \dots, R_k$ be secondary structures (sets of base pairs) on positions $1,\dots,n$. A sequence $S \in \{A,C,G,U\}^n$ is a **valid design** if every pair $(i,j) \in \bigcup_\ell R_\ell$ is canonical ($\{S_i, S_j\} \in \{AU, GC, GU\}$). Each feature $F_\ell(S)$ is the energy of $S$ folded into $R_\ell$ ($1 \le \ell \le k$), and $F_0(S)$ is the GC content of $S$. For weights $\pi = (\pi_0,\dots,\pi_k) > 0$ the target distribution is

$$\mathbb{P}(S \mid \pi) = \frac{1}{Z_\pi}\prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)} ,$$

where the partition function $Z_\pi = \sum_{S} \prod_{\ell=0}^{k} \pi_\ell^{-F_\ell(S)}$ sums over all valid designs $S$. Write $\mathbb{E}(F_\ell \mid \pi)$ for the expected value of $F_\ell(S)$ when $S$ is drawn from $\mathbb{P}(\cdot \mid \pi)$. The targets are $E_\ell^\star$: the prescribed free energy of $R_\ell$ for $1 \le \ell \le k$, and the prescribed GC content for $\ell = 0$. For a tolerance $\varepsilon \ge 0$, the final rejection step keeps only the sampled sequences whose energy for each $R_\ell$ lies in $[E_\ell^\star(1-\varepsilon), E_\ell^\star(1+\varepsilon)]$.

**Proposition.** Weights with $\mathbb{E}(F_\ell \mid \pi) = E_\ell^\star$, when they exist (targets inside the achievable range), are found by a convex optimization ($\mathbb{E}(F_\ell \mid \pi)$ decreases in $\pi_\ell$), giving multidimensional Boltzmann sampling with a final rejection step to energies within tolerance.

## Depends on

- [Treewidth-FPT Boltzmann sampling of RNA designs](treewidth-fpt-boltzmann-sampling-of-rna-designs.md)

## Proof depends on

None.

## Expansion

Realistic loop-based energies can be encoded exactly but raise the treewidth, so a structure-specific affine fit of Turner energies to stacking energies is used to target realistic free energies.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), Section "Extension to multidimensional Boltzmann sampling" (monotonicity in Additional file 1, Section K), <https://doi.org/10.1186/s12859-019-2784-7>, PMCID: PMC6482512.
