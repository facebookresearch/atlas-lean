# Dobrushin-Shlosman Complete Analyticity Equivalences

For finite-range lattice spin systems, uniform strong mixing of finite-volume Gibbs measures over all volumes and boundary conditions, uniform exponential decay of truncated correlations, and nonvanishing of complex-perturbed partition functions are equivalent. Each implies a unique Gibbs state and an analytic free energy.

Let $S$ be a finite single-spin space, $d \ge 1$, $R \in \mathbb{N}$, and use the $\ell^\infty$ distance $|x - y|$ on $\mathbb{Z}^d$. A range-$R$ potential is a family $\Phi = (\Phi_A)$ indexed by finite $A \subset \mathbb{Z}^d$, with $\Phi_A : S^A \to \mathbb{R}$ and $\Phi_A = 0$ whenever $\operatorname{diam} A > R$; let $\mathcal{B}_R$ be the finite-dimensional real vector space of translation-invariant range-$R$ potentials. For finite $\Lambda \subset \mathbb{Z}^d$ and $\omega \in S^{\mathbb{Z}^d}$, the finite-volume Gibbs measure on $S^{\Lambda}$ is

$$
\mu_{\Lambda}^{\omega}(\sigma) = \frac{1}{Z_{\Lambda}^{\omega}(\Phi)} \exp\Big( - \sum_{A \cap \Lambda \neq \emptyset} \Phi_A(\sigma_{\Lambda} \omega_{\Lambda^c}) \Big),
$$

where $Z_{\Lambda}^{\omega}(\Phi)$ is the normalising sum; the same formula defines $Z_{\Lambda}^{\omega}(\Phi + \Psi)$ for complex-valued, not necessarily translation-invariant, range-$R$ families $\Psi$. Let $\partial_R \Lambda = \{ y \notin \Lambda : \operatorname{dist}(y, \Lambda) \le R \}$. Consider, for a fixed $\Phi \in \mathcal{B}_R$, the conditions:

- (A) There is $\delta > 0$ such that $Z_{\Lambda}^{\omega}(\Phi + \Psi) \neq 0$ for every finite $\Lambda$, every $\omega$, and every complex range-$R$ family $\Psi$ with $\sup_{A, \sigma} |\Psi_A(\sigma)| \le \delta$.
- (B) There are $C, m > 0$ such that for every finite $\Lambda$, every $\omega$, all $\Delta_1, \Delta_2 \subset \Lambda$, and all functions $f, g$ on $S^{\Lambda}$ depending only on the spins in $\Delta_1$ and $\Delta_2$ respectively,

$$
\big| \mu_{\Lambda}^{\omega}(f g) - \mu_{\Lambda}^{\omega}(f) \mu_{\Lambda}^{\omega}(g) \big| \le C \|f\|_\infty \|g\|_\infty \sum_{x \in \Delta_1} \sum_{y \in \Delta_2} e^{-m |x - y|} .
$$

- (C) There are $C, m > 0$ such that for every finite $\Lambda$, every $\Delta \subset \Lambda$, and all $\omega, \omega'$, the total-variation distance between the marginals on $S^{\Delta}$ satisfies

$$
\big\| \mu_{\Lambda}^{\omega}|_{\Delta} - \mu_{\Lambda}^{\omega'}|_{\Delta} \big\|_{\mathrm{TV}} \le C \sum_{x \in \Delta} \sum_{y \in \partial_R \Lambda,\ \omega_y \neq \omega'_y} e^{-m |x - y|} .
$$

Theorem: conditions (A), (B) and (C) are equivalent. If they hold for $\Phi$, then $\Phi$ has exactly one infinite-volume Gibbs measure, and the pressure $P(\Phi') = \lim_{L \to \infty} |\Lambda_L|^{-1} \log Z_{\Lambda_L}^{\omega}(\Phi')$ over cubes $\Lambda_L$, which is independent of $\omega$, is real-analytic on a neighbourhood of $\Phi$ in $\mathcal{B}_R$.

## Context

Complete analyticity is the strongest single-phase regime of a lattice system: thermodynamic analyticity, decay of correlations and insensitivity to boundary conditions all hold uniformly over arbitrary volume shapes. The equivalence underlies rapid mixing of Glauber dynamics and logarithmic Sobolev inequalities, and its requirement of all shapes, not only cubes, is essential near first-order transitions.

## Depends on

None.

## Proof depends on

None.

## Expansion

The implication (C) to (B) is a coupling argument: conditioning on the spins in $\Delta_2$ changes only the boundary condition seen by $\Delta_1$, and (C) controls the resulting change in the law of the spins in $\Delta_1$. From (B) one obtains (A) by writing $\log Z_{\Lambda}^{\omega}(\Phi + t\Psi)$ through cumulant expansions whose coefficients are truncated correlations, proving nonvanishing in a uniform polydisc of complex local perturbations via the uniform decay over all subvolumes. Dobrushin and Shlosman close the cycle by deriving mixing from (A) using Cauchy estimates in many complex variables together with a constructive finite-volume criterion propagated to all volumes by a recursive block argument. Uniqueness follows from (C) by letting $\Lambda \uparrow \mathbb{Z}^d$, and analyticity of $P$ follows from (A) via a polydisc version of the Yang-Lee-Vitali argument. Prerequisites are finite-volume Gibbs specifications for finite-range potentials, the coupling characterisation of total variation, Cauchy estimates and Vitali's theorem in several complex variables, and the Dobrushin-Shlosman constructive criterion.

## Sources

- [R. L. Dobrushin and S. B. Shlosman, Completely analytical interactions: constructive description, J. Stat. Phys. 46 (1987) 983-1014](https://doi.org/10.1007/BF01011153)
