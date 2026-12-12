# Balague-Carrillo-Laurent-Raoul theorem on the dimensionality of local minimizers of the interaction energy

Local minimizers of the swarming interaction energy with repulsive–attractive power-law potentials have supports of Hausdorff dimension at least $2 - b$, where $b$ measures the strength of the short-range repulsion.

Let $d \ge 2$ and $E[\mu] = \tfrac12\iint W(x - y)\,d\mu(x)\,d\mu(y)$ on probability measures on $\mathbb{R}^d$, with $W(x) = \lvert x\rvert^a/a - \lvert x\rvert^b/b$, $a > b$ and $2 - d < b < 2$ (the term $\lvert x\rvert^b/b$ is read as $\log\lvert x\rvert$ if $b = 0$). A measure $\mu$ is a $d_\infty$-local minimizer if $E[\mu] \le E[\nu]$ for every $\nu$ within some $\infty$-Wasserstein distance $\varepsilon > 0$ of $\mu$.

**Theorem (Balagué–Carrillo–Laurent–Raoul 2013).** Under the hypotheses above the support of every compactly supported $d_\infty$-local minimizer $\mu$ satisfies

$$
\dim_{\mathcal{H}} \operatorname{supp}\mu \ge 2 - b .
$$

The exponent $2 - b \in (0, d)$ is the order of the repulsive singularity of $\Delta W$ near the origin; strongly repulsive kernels ($b$ near $2 - d$) force nearly full-dimensional supports, while mild repulsion ($b$ near $2$) allows lower-dimensional supports such as shells.

## Depends on

None.

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Interaction energy on probability measures and local minimizers in the infinity-Wasserstein topology
2. Euler–Lagrange conditions: the potential is constant on the support and minimal nearby
3. Potential-theoretic capacity argument giving the Hausdorff dimension bound

## Sources

- [D. Balague, J. A. Carrillo, T. Laurent and G. Raoul, *Dimensionality of Local Minimizers of the Interaction Energy*, Arch. Ration. Mech. Anal. 209 (2013), 1055-1088](https://doi.org/10.1007/s00205-013-0644-6)
