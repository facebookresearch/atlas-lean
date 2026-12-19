# Dykman–Schwartz–Landsman disease extinction along the optimal path

For stochastic epidemics with demography in large populations, the extinction rate is exponentially small in $N$ with exponent given by the action of an optimal fluctuational path, and random vaccination increases the extinction rate exponentially, its effect entering through the change of that action.

Let a stochastic SIS or SIR epidemic with demography in a population of size $N$ be described by its master equation, with reproduction number $R_0>1$, and let the WKB ansatz $P(x)\approx e^{-N\mathcal{S}(x)}$ for the quasi-stationary distribution of the population fractions $x$ lead to a Hamilton–Jacobi equation $H(x,\partial_x\mathcal{S})=0$. Let random vaccination remove susceptibles at a rate $\nu\ge 0$, possibly fluctuating.

**Theorem (Dykman, Schwartz and Landsman, 2008).** Under the hypotheses above, the mean time to extinction satisfies

$$
\ln\mathbb{E}\tau=N\,\mathcal{S}_{\mathrm{opt}}+o(N),\qquad\mathcal{S}_{\mathrm{opt}}=\int p\,dq\ \text{ along the heteroclinic path from the endemic point to extinction},
$$

with $\mathcal{S}_{\mathrm{opt}}=\ln R_0-1+1/R_0$ for SIS; vaccination at rate $\nu$ lowers $\mathcal{S}_{\mathrm{opt}}$ by an amount that, for small $\nu$, is linear in $\nu$ and computed along the unvaccinated optimal path, so the extinction rate increases exponentially in $N\nu$.

## Depends on

None.

## Proof depends on

- [Freidlin–Wentzell quasipotential and Hamilton–Jacobi equation](../../../../Probability/large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/quasipotential-and-freidlin-wentzell-hamilton-jacobi.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Master equation, WKB ansatz and the Hamilton-Jacobi equation for the action.
2. Hamiltonian dynamics and the heteroclinic optimal path to extinction.
3. Action of the optimal path, explicit SIS value and perturbative effect of vaccination.

## Sources

- [M. I. Dykman, I. B. Schwartz and A. S. Landsman, *Disease Extinction in the Presence of Random Vaccination*, Physical Review Letters 101 (2008), 078101](https://doi.org/10.1103/PhysRevLett.101.078101)
