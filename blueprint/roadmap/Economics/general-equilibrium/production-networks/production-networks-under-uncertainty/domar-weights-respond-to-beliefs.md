# Domar weights respond to beliefs

In the setting of [unique efficient equilibrium network](unique-efficient-equilibrium-network.md), let $\omega^*(\mu, \Sigma)$ be the efficient Domar weights, and let $\gamma$ be either a mean $\mu_i$ or an entry $\Sigma_{ij}$.

**Theorem.**

1. $\omega^*_i$ is weakly increasing in $\mu_i$ and weakly decreasing in $\Sigma_{ii}$.
2. Suppose $\omega^* \in \operatorname{int}\mathcal O$ and $\bar a$ is twice differentiable there. Let $H = \nabla^2\bar a(\omega^*) - (\rho - 1)\Sigma$ and

    $$\mathcal E(\omega, \gamma) = \mu + \nabla\bar a(\omega) - (\rho - 1)\Sigma\omega.$$

    Then

    $$\frac{d\omega^*}{d\gamma} = -H^{-1}\,\frac{\partial\mathcal E}{\partial\gamma}.$$

    Moreover,

    $$\frac{dE[y]}{d\mu_i} = \omega_i - (\rho - 1)\omega^{\top}\Sigma H^{-1}\frac{\partial\mathcal E}{\partial\mu_i},$$

    and the source's Proposition 7 gives the remaining moment responses.

3. Let $\omega^\circ$ be the maximizer of $\omega^{\top}\mu + \bar a(\omega)$ over $\mathcal O$ (the case $\Sigma = 0$), and suppose $\omega^\circ$ and $\omega^*$ are interior and $\bar a$ is $C^2$ near $\omega^\circ$. Then

    $$\omega^* = \omega^\circ - [H^\circ]^{-1}\mathcal E^\circ + O(\|\omega^* - \omega^\circ\|^2),$$

    where $H^\circ$ and $\mathcal E^\circ$ are evaluated at $\omega^\circ$.

## Depends on

- [Unique efficient equilibrium network](unique-efficient-equilibrium-network.md)

## Proof depends on

- [Unique efficient equilibrium network](unique-efficient-equilibrium-network.md)

## Proof sketch

A proof must:

- for part 1, argue by contradiction with continuity of $\omega^*$ in the parameters (maximum theorem), using a revealed-preference comparison of the planner's objectives at two parameter values;
- for part 2, apply the implicit function theorem to the first-order condition $\mathcal E(\omega^*, \gamma) = 0$, with $H$ negative definite because $\bar a$ is strictly concave and $\Sigma$ is positive semidefinite. Then differentiate $E[y] = \omega^{\top}\mu + \bar a(\omega)$ along $\omega^*(\gamma)$;
- for part 3, Taylor-expand $\nabla\bar a$ around $\omega^\circ$ in the first-order condition.

The twice-differentiability of $\bar a$ is a hypothesis of part 2; the source's proof of Lemma 4 gives its strict concavity.

## Sources

- A. Kopytov, B. Mishra, K. Nimark and M. Taschereau-Dumouchel, "Endogenous production networks under supply chain uncertainty", *Econometrica* 92(5):1621–1659, 2024, <https://doi.org/10.3982/ECTA20629>: Propositions 2, 3 and 7 and Lemma 8, with proofs in Appendix A of the Supplementary Material, pages 8–14.
