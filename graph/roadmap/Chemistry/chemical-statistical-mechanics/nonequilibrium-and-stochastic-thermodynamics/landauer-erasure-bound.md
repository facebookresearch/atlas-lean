# Landauer Erasure Bound

Any process in which a system interacts unitarily with a thermal reservoir and lowers its own entropy by $\Delta S$ dissipates heat at least $k_{B}T\,\Delta S$ into the reservoir; erasing one uniformly random bit costs at least $k_{B}T\ln2$.

Let $\mathcal{H}_{S}$ and $\mathcal{H}_{R}$ be finite-dimensional Hilbert spaces, $H_{R}$ a Hermitian operator on $\mathcal{H}_{R}$, $T>0$, $\beta=1/(k_{B}T)$, and $\rho_{R}=e^{-\beta H_{R}}/\operatorname{tr}e^{-\beta H_{R}}$ the Gibbs state. Let $\rho_{S}$ be any density operator on $\mathcal{H}_{S}$ and $U$ any unitary on $\mathcal{H}_{S}\otimes\mathcal{H}_{R}$. Put $\rho'_{SR}=U(\rho_{S}\otimes\rho_{R})U^{\dagger}$ with marginals $\rho'_{S},\rho'_{R}$. With von Neumann entropy $S(\rho)=-\operatorname{tr}\rho\ln\rho$, define the entropy decrease $\Delta S=S(\rho_{S})-S(\rho'_{S})$ and the heat $\Delta Q=\operatorname{tr}(H_{R}\rho'_{R})-\operatorname{tr}(H_{R}\rho_{R})$. Then the equality

$$
\beta\,\Delta Q=\Delta S+I(S':R')+D(\rho'_{R}\,\|\,\rho_{R})
$$

holds, where $I(S':R')=S(\rho'_{S})+S(\rho'_{R})-S(\rho'_{SR})\ge0$ is the mutual information and $D(\sigma\|\rho)=\operatorname{tr}\sigma(\ln\sigma-\ln\rho)\ge0$ the relative entropy. Hence

$$
\Delta Q\ge k_{B}T\,\Delta S .
$$

In particular, if $\dim\mathcal{H}_{S}=2$, $\rho_{S}$ is maximally mixed and $\rho'_{S}$ is pure, then $\Delta Q\ge k_{B}T\ln2$. The classical case is the restriction to commuting (diagonal) states.

## Context

Landauer's principle ties logical irreversibility to heat generation and is the basic thermodynamic cost underlying information processing, molecular computation and the exorcism of Maxwell's demon.

## Depends on

None.

## Proof depends on

None.

## Expansion

Unitary invariance gives $S(\rho'_{SR})=S(\rho_{S})+S(\rho_{R})$, and the definition of mutual information rewrites this as $S(\rho_{S})-S(\rho'_{S})=S(\rho'_{R})-S(\rho_{R})-I(S':R')$. Expanding $D(\rho'_{R}\|\rho_{R})$ with $\ln\rho_{R}=-\beta H_{R}-\ln Z_{R}$ and using $S(\rho_{R})=\beta\operatorname{tr}(H_{R}\rho_{R})+\ln Z_{R}$ gives $\beta\Delta Q=S(\rho'_{R})-S(\rho_{R})+D(\rho'_{R}\|\rho_{R})$, and the equality follows. Key sub-lemmas: unitary invariance and additivity of von Neumann entropy on product states, subadditivity (nonnegativity of mutual information), and Klein's inequality (nonnegativity of relative entropy). The erasure corollary is the evaluation $S(\mathbb{1}/2)=\ln2$.

## Sources

- [R. Landauer, Irreversibility and heat generation in the computing process, IBM J. Res. Dev. 5 (1961) 183-191](https://doi.org/10.1147/rd.53.0183)
- [D. Reeb and M. M. Wolf, An improved Landauer principle with finite-size corrections, New J. Phys. 16 (2014) 103011](https://doi.org/10.1088/1367-2630/16/10/103011)
