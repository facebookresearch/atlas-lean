# Bounds on the two-patch commuter SIR threshold

This page compares the epidemic threshold of the two-patch SIR model with commuters and permanent residents with the reproduction numbers that the two patches have when they are isolated from each other.

**Model.** Two patches $i\in\{1,2\}$ (with $j$ the other patch) have home populations $N_i$, split into permanent residents $N_{ir}$ and commuters $N_{ic}=N_{ii}+N_{ij}$, of whom $N_{ii}$ are currently at home and $N_{ij}$ in patch $j$. Commuters of patch $i$ leave at rate $\lambda_i$ and return at rate $\mu_i$, and these subpopulations are at their balance $N_{ii}=\frac{\mu_i}{\lambda_i+\mu_i}N_{ic}$, $N_{ij}=\frac{\lambda_i}{\lambda_i+\mu_i}N_{ic}$. The population present in patch $i$ is $N_{ip}=N_{ir}+N_{ii}+N_{ji}$. Each group $g\in\{ir,ii,ij\}$ has SIR compartments; transmission in patch $i$ is frequency dependent with rate $\beta_i$ and the recovery rate $\gamma$ is common, and residents do not move. Let $\mathcal R_i=\beta_i/\gamma$ be the reproduction number of isolated patch $i$.

Define

$$q_{11}=\mathcal R_1\Big(\frac{N_{1r}}{N_{1p}}+\frac{N_{11}}{N_{1p}}\frac{\gamma+\mu_1}{\gamma+\lambda_1+\mu_1}+\frac{N_{21}}{N_{1p}}\frac{\gamma+\lambda_2}{\gamma+\lambda_2+\mu_2}\Big),\qquad q_{21}=\mathcal R_1\Big(\frac{N_{11}}{N_{1p}}\frac{\lambda_1}{\gamma+\lambda_1+\mu_1}+\frac{N_{21}}{N_{1p}}\frac{\mu_2}{\gamma+\lambda_2+\mu_2}\Big),$$

and $q_{22},q_{12}$ by exchanging the indices $1$ and $2$, and

$$\mathcal R_{1,2}=\frac{q_{11}+q_{22}+\sqrt{(q_{22}-q_{11})^2+4q_{12}q_{21}}}{2},$$

the threshold of [Threshold of the two-patch commuter SIR model](threshold-of-the-two-patch-commuter-sir-model.md).

**Theorem (bounds).** $\min(\mathcal R_1,\mathcal R_2)\le\mathcal R_{1,2}\le\max(\mathcal R_1,\mathcal R_2)$.

## Depends on

- [Threshold of the two-patch commuter SIR model](threshold-of-the-two-patch-commuter-sir-model.md)

## Proof depends on

- [Threshold of the two-patch commuter SIR model](threshold-of-the-two-patch-commuter-sir-model.md)

## Expansion

The bounds follow from monotonicity of the spectral radius of nonnegative matrices, $M(\mathcal R_-,\mathcal R_-)\le M(\mathcal R_1,\mathcal R_2)\le M(\mathcal R_+,\mathcal R_+)$, where $M$ is the next-generation matrix written as a function of the two isolated reproduction numbers, $\mathcal R_-=\min(\mathcal R_1,\mathcal R_2)$ and $\mathcal R_+=\max(\mathcal R_1,\mathcal R_2)$.

## Sources

- Alain Rapaport, Ismail Mimouni, "The Role of Permanently Resident Populations in the Two-Patches SIR Model with Commuters", Bulletin of Mathematical Biology 85 (2023), 3, <https://doi.org/10.1007/s11538-022-01111-6>. Published version of arXiv:2211.16137, cited next; locators there refer to the arXiv version.
- A. Rapaport and I. Mimouni, "The role of permanently resident populations in the two-patches SIR model with commuters", arXiv:2211.16137 (2022), Section 3, Corollary 2, <https://doi.org/10.48550/arXiv.2211.16137>.
