# Seip–Wallstén characterization of Bargmann–Fock sampling sets

A discrete subset $\Gamma \subset \mathbb{C}$ is a set of sampling for the Segal–Bargmann–Fock space $\mathcal{F}^2(\mathbb{C})$ if and only if it is a finite union of uniformly separated sets and contains a uniformly separated subset of strict lower Beurling density strictly exceeding one.

Let $\Gamma \subset \mathbb{C}$ be a discrete set (possibly with finite multiplicities counted as a multiset, or a simple discrete set). Then $\Gamma$ is a set of sampling for $\mathcal{F}^2(\mathbb{C})$ if and only if both of the following conditions hold:

1. $\Gamma$ is a finite union of uniformly separated subsets of $\mathbb{C}$ (equivalently, $\sup_{z \in \mathbb{C}} \#(\Gamma \cap Q_1(z)) < \infty$, which characterizes the upper frame/Bessel bound in $\mathcal{F}^2(\mathbb{C})$).
2. $\Gamma$ contains a uniformly separated subset $\Gamma' \subseteq \Gamma$ whose lower Beurling density satisfies the strict inequality

$$
D^-(\Gamma') > 1.
$$

In particular, a uniformly separated set $\Gamma \subset \mathbb{C}$ is a set of sampling for $\mathcal{F}^2(\mathbb{C})$ if and only if $D^-(\Gamma) > 1$.

## Expansion

Breaking this characterization down into checkable steps requires: (i) local subharmonic mean-value estimates characterizing the upper Bessel inequality by $\sup_z \#(\Gamma \cap Q_1(z)) < \infty$; (ii) Beurling weak-limit compactness of translates $\Gamma - z_n$ in the Chabauty topology and uniqueness sets for $\mathcal{F}^\infty(\mathbb{C})$; (iii) Jensen's formula and Weierstrass sigma-function growth estimates on perturbed lattices showing necessity of $D^-(\Gamma') > 1$ (ruling out the critical boundary $D^- = 1$ via stability of sampling under small perturbations); and (iv) construction of Lagrange-type reproducing formulas from modified Weierstrass sigma products proving sufficiency when $D^-(\Gamma') > 1$.

## Depends on

- [Beurling density in phase space](beurling-density-in-phase-space.md)
- [Bargmann–Fock sampling and interpolation sets](bargmann-fock-sampling-and-interpolation-sets.md)
- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)

## Proof depends on

- [Beurling density in phase space](beurling-density-in-phase-space.md)
- [Bargmann–Fock sampling and interpolation sets](bargmann-fock-sampling-and-interpolation-sets.md)
- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)
- [Pointwise bound for Fock-space functions](../../complex-analysis/analytic-function-spaces/fock-space/norm-fock-eval-le.md)

## Sources

- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space I*, J. Reine Angew. Math. 429 (1992), 91–106, Theorem 1.1, [doi:10.1515/crll.1992.429.91](https://doi.org/10.1515/crll.1992.429.91).
- K. Seip and R. Wallstén, *Density theorems for sampling and interpolation in the Bargmann–Fock space II*, J. Reine Angew. Math. 429 (1992), 107–113, Theorem 1.1, [doi:10.1515/crll.1992.429.107](https://doi.org/10.1515/crll.1992.429.107).
