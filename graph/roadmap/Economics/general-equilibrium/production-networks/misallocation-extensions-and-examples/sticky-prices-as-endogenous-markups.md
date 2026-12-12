# Sticky prices as endogenous markups

In a [production network with markups](../productivity-and-misallocation/production-network-with-markups.md), let $s \subseteq G$ be a set of producers whose nominal prices are fixed, with $e_s = [e_i]_{i \in s}$ the $N \times |s|$ matrix of their standard basis vectors. Their markups adjust so that their prices stay constant, while the other markups stay fixed: $d\log\mu = e_s\, d\log\mu_s$. Assume the hypotheses of the [first-order price system with markups](first-order-price-system-with-markups.md), and that $e_s^{\top}\tilde\Psi_{GG}\, e_s$ is invertible.

**Theorem.** To first order, the markup changes that keep the prices of $s$ constant are

$$d \log \mu_s = (e_s^{\top}\tilde\Psi_{GG} e_s)^{-1} e_s^{\top}\tilde\Psi_{GG}\,\bigl(d \log A - \tilde\Omega_{GF}\, d \log w\bigr).$$

**Proof.** By the first-order price system, with $\tilde\Psi_{GF} = \tilde\Psi_{GG}\tilde\Omega_{GF}$,

$$e_s^{\top} d \log p_G = e_s^{\top}\tilde\Psi_{GG}\bigl(e_s\, d\log\mu_s - d \log A + \tilde\Omega_{GF}\, d\log w\bigr).$$

Setting this to zero and solving for $d\log\mu_s$ gives the formula. ∎

Here $\tilde\Omega_{GF}$ is the matrix the source writes as $\tilde\alpha$, the factor shares in each producer's costs.

## Depends on

- [Production network with markups](../productivity-and-misallocation/production-network-with-markups.md)

## Proof depends on

- [First-order price system with markups](first-order-price-system-with-markups.md)

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix E (nominal rigidities), equations (62) and (69). Locators are to NBER Working Paper 24007, revised October 2020. Pages 70 and 77.
