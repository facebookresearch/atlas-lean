# Threshold of the two-patch commuter SIR model

This page concerns the two-patch SIR model in which commuters link the patches and permanent residents stay at home. It asks for an explicit threshold quantity that decides whether the disease-free equilibrium of the coupled system is stable.

**Model.** Two patches $i\in\{1,2\}$ (with $j$ the other patch) have home populations $N_i$, split into permanent residents $N_{ir}$ and commuters $N_{ic}=N_{ii}+N_{ij}$, of whom $N_{ii}$ are currently at home and $N_{ij}$ in patch $j$. Commuters of patch $i$ leave at rate $\lambda_i$ and return at rate $\mu_i$, and these subpopulations are at their balance $N_{ii}=\frac{\mu_i}{\lambda_i+\mu_i}N_{ic}$, $N_{ij}=\frac{\lambda_i}{\lambda_i+\mu_i}N_{ic}$. The population present in patch $i$ is $N_{ip}=N_{ir}+N_{ii}+N_{ji}$. Each group $g\in\{ir,ii,ij\}$ has SIR compartments; transmission in patch $i$ is frequency dependent with rate $\beta_i$ and the recovery rate $\gamma$ is common, e.g.

$$\dot S_{ii}=-\beta_iS_{ii}\frac{I_{ir}+I_{ii}+I_{ji}}{N_{ip}}-\lambda_iS_{ii}+\mu_iS_{ij},\qquad \dot I_{ij}=\beta_jS_{ij}\frac{I_{jr}+I_{jj}+I_{ij}}{N_{jp}}-\gamma I_{ij}+\lambda_iI_{ii}-\mu_iI_{ij},$$

and residents do not move. Let $\mathcal R_i=\beta_i/\gamma$ be the reproduction number of isolated patch $i$.

The disease-free equilibrium is the state in which every infected compartment $I_g$ is zero and every susceptible compartment $S_g$ equals the size $N_g$ of its group. The infected variables are $I=(I_{1r},I_{11},I_{12},I_{2r},I_{22},I_{21})$. Define

$$q_{11}=\mathcal R_1\Big(\frac{N_{1r}}{N_{1p}}+\frac{N_{11}}{N_{1p}}\frac{\gamma+\mu_1}{\gamma+\lambda_1+\mu_1}+\frac{N_{21}}{N_{1p}}\frac{\gamma+\lambda_2}{\gamma+\lambda_2+\mu_2}\Big),\qquad q_{21}=\mathcal R_1\Big(\frac{N_{11}}{N_{1p}}\frac{\lambda_1}{\gamma+\lambda_1+\mu_1}+\frac{N_{21}}{N_{1p}}\frac{\mu_2}{\gamma+\lambda_2+\mu_2}\Big),$$

and $q_{22},q_{12}$ by exchanging the indices $1$ and $2$, and

$$\mathcal R_{1,2}=\frac{q_{11}+q_{22}+\sqrt{(q_{22}-q_{11})^2+4q_{12}q_{21}}}{2}.$$

**Proposition (explicit threshold).** Let $\mathcal R_{1,2}$ be defined from $q_{11},q_{22},q_{12},q_{21}$ as above. Then: if $\mathcal R_{1,2}>1$ the disease-free equilibrium is unstable; if $\mathcal R_{1,2}<1$ it is exponentially stable with respect to the infected variables; and if $\mathcal R_1=\mathcal R_2=\mathcal R$ then $\mathcal R_{1,2}=\mathcal R$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

The next-generation matrix $FV^{-1}$ of the six infected groups has rank two (one dimension per patch), so its spectral radius is the Perron root of a $2\times2$ matrix $(q_{kl})$; $q_{kl}$ is the expected number of infections caused in the population present in patch $k$ by infections generated in patch $l$, obtained from the mean residence times $\frac{\gamma+\mu}{\gamma+\lambda+\mu}$ and $\frac{\lambda}{\gamma+\lambda+\mu}$ of an infected commuter at home and away. The formula for $\mathcal R_{1,2}$ is the larger root of its characteristic polynomial. When $\mathcal R_1=\mathcal R_2$, the all-ones vector is a positive eigenvector of the transpose with eigenvalue $\mathcal R$, and Perron–Frobenius gives $\mathcal R_{1,2}=\mathcal R$. The formula also covers the case without permanent residents.

## Sources

- Alain Rapaport, Ismail Mimouni, "The Role of Permanently Resident Populations in the Two-Patches SIR Model with Commuters", Bulletin of Mathematical Biology 85 (2023), 3, <https://doi.org/10.1007/s11538-022-01111-6>. Published version of arXiv:2211.16137, cited next; locators there refer to the arXiv version.
- A. Rapaport and I. Mimouni, "The role of permanently resident populations in the two-patches SIR model with commuters", arXiv:2211.16137 (2022), Section 3, Proposition 1, <https://doi.org/10.48550/arXiv.2211.16137>.
