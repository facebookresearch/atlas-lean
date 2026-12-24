# Seip–Wallstén characterization of Bargmann–Fock sampling sets

A discrete subset $\Gamma \subset \mathbb{C}$ is a set of sampling for the Segal–Bargmann–Fock space $\mathcal{F}^2(\mathbb{C})$ if and only if it is a finite union of uniformly separated sets and contains a uniformly separated subset of strict lower Beurling density strictly exceeding one.

Let $\Gamma \subset \mathbb{C}$ be a discrete set. Then $\Gamma$ is a set of sampling for $\mathcal{F}^2(\mathbb{C})$ if and only if both of the following conditions hold:

1. $\Gamma$ is a finite union of uniformly separated subsets of $\mathbb{C}$.
2. $\Gamma$ contains a uniformly separated subset $\Gamma' \subseteq \Gamma$ whose lower Beurling density satisfies the strict inequality

$$
D^-(\Gamma') > 1.
$$

In particular, a uniformly separated set $\Gamma \subset \mathbb{C}$ is a set of sampling for $\mathcal{F}^2(\mathbb{C})$ if and only if $D^-(\Gamma) > 1$.

## Expansion

Necessity (§2): [local uniform compactness](fock-balls-locally-uniform-compactness.md) supplies the normal-family step when the problem is recentered by weighted translations. The [uniqueness argument](fock-hilbert-sampling-implies-uniqueness.md) shows that a function in the [Gaussian supremum space](fock-gaussian-supremum-space.md) vanishing on the sampling set is zero, provided sampling survives deletion of two distinct points: divide by the corresponding two linear factors and apply the lower sampling bound on the remaining points. Establishing that deletion hypothesis still requires the incompatibility of Hilbert-space sampling and interpolation (Lemma 2.1) and two applications of the single-point deletion result (Lemma 2.2). The weak-limit steps still require specifying convergence for translates, showing that every weak limit of a uniformly separated Hilbert-space sampling set is again sampling, and proving that uniqueness on all these limits forces supremum-norm sampling. The strict lower density bound then uses the necessity direction of Theorem 1.3. For a general discrete sampling set, the finite-union condition and the reduction to a uniformly separated sampling subset also remain to be justified.

Sufficiency (§3): the [perturbed square-lattice product](seip-perturbed-lattice-product.md) supplies the numerator and the derivatives at the sample points in the residue reconstruction formula. The bounded-displacement reduction at density strictly above one, the growth and derivative estimates of Lemma 3.1, and the locally uniformly convergent reconstruction of Lemma 3.2 remain separate prerequisites. The sampling proof still needs the uniform local estimates after recentering, their summation to obtain the global lower bound, and the upper bound for a finite union of uniformly separated sets.

## Depends on

- [Beurling density in phase space](beurling-density-in-phase-space.md)
- [Bargmann–Fock sampling and interpolation sets](bargmann-fock-sampling-and-interpolation-sets.md)
- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)

## Proof depends on


- [Beurling density in phase space](beurling-density-in-phase-space.md)
- [Bargmann–Fock sampling and interpolation sets](bargmann-fock-sampling-and-interpolation-sets.md)
- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)
- [Pointwise bound for Fock-space functions](../../complex-analysis/analytic-function-spaces/fock-space/norm-fock-eval-le.md)
- [Gaussian supremum Bargmann–Fock space](fock-gaussian-supremum-space.md)
- [Local uniform sequential compactness of Fock norm balls](fock-balls-locally-uniform-compactness.md)
- [Gaussian supremum uniqueness from Hilbert Fock sampling off two points](fock-hilbert-sampling-implies-uniqueness.md)
- [Seip’s product for a perturbed square lattice](seip-perturbed-lattice-product.md)

## Sources

- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space I*, J. Reine Angew. Math. 429 (1992), 91–106, Theorem 1.1, [doi:10.1515/crll.1992.429.91](https://doi.org/10.1515/crll.1992.429.91).
- K. Seip and R. Wallstén, *Density theorems for sampling and interpolation in the Bargmann–Fock space II*, J. Reine Angew. Math. 429 (1992), 107–113, Theorem 1.1, [doi:10.1515/crll.1992.429.107](https://doi.org/10.1515/crll.1992.429.107).
- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space* (research announcement), 1992, §1, Theorem 1.1 (with $\alpha = \pi$), §2 and §3, [arXiv:math/9204238v1](https://arxiv.org/abs/math/9204238v1).
