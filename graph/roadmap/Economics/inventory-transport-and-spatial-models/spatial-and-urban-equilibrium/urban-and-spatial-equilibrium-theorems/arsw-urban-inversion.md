# Ahlfeldt–Redding–Sturm–Wolf model inversion

Given parameters and observed data on residents, workers, floor prices and travel times, the quantitative urban model with Fréchet commuting choices admits exactly one vector of wages up to scale. Once the scales of wages and amenities are fixed, unique productivities and amenities rationalise the data.

**Setting.** A city has blocks $i=1,\dots,S$ with $S\ge 2$. Observed data are residents $H_{Ri}>0$, workers $H_{Mj}>0$ with $\sum_iH_{Ri}=\sum_jH_{Mj}$, floor prices $Q_i>0$ and travel times $\tau_{ij}\ge 0$. Commuting costs are $d_{ij}=e^{\kappa\tau_{ij}}$ with $\kappa>0$, and idiosyncratic preferences are Fréchet with shape $\varepsilon>1$. Commuting-market clearing requires transformed wages $\omega_j=w_j^{\varepsilon}>0$ to satisfy

$$
H_{Mj}=\sum_{i=1}^{S}\frac{\omega_j/d_{ij}^{\varepsilon}}{\sum_{s=1}^{S}\omega_s/d_{is}^{\varepsilon}}\,H_{Ri},\qquad j=1,\dots,S .
$$

**Theorem (Ahlfeldt, Redding, Sturm and Wolf 2015).**

1. The system has a unique strictly positive solution $\omega$ up to multiplication by a positive constant.
2. Fix the scale of wages, the goods numeraire and the parameters. Then the zero-profit conditions determine unique productivities $A_j$, and the residential-choice conditions determine the amenities $B_i$ up to a common factor, such that the data form an equilibrium of the model. A normalisation of amenities, or a given welfare level outside the city, fixes this factor; the scale of wages does not.

## Expansion

- Set $z_j=\log\omega_j$, fix $\sum_j z_j=0$, and minimize $\sum_i H_{Ri}\log(\sum_j e^{z_j}/d_{ij}^{\varepsilon})-\sum_j H_{Mj}z_j$. The gradient is the commuting-market imbalance.
- The Hessian is a positive weighted sum of covariance matrices of full-support discrete choices, hence is positive definite on the zero-sum subspace. Coercivity there follows from the lower bound $\sum_jH_{Mj}(\max_k z_k-z_j)-C$ for a finite constant $C$; all $H_{Mj}$ are positive. The minimizer exists and is unique, yielding wages unique up to scale.
- With wages known, Cobb–Douglas zero profit and the residential choice probabilities invert in closed form for $A_j$ and $B_i$. If $\beta$ is the expenditure share of the consumption good, $H_{Ri}$ is proportional to $\big(B_iQ_i^{\beta-1}\big)^{\varepsilon}\sum_j\omega_j/d_{ij}^{\varepsilon}$, so multiplying every $B_i$ by the same factor changes no share.

## Depends on

- [Quantitative spatial equilibrium](quantitative-spatial-equilibrium.md)

## Proof depends on

None.

## Sources

- Ahlfeldt, G. M., Redding, S. J., Sturm, D. M. and Wolf, N. (2015). The economics of density: evidence from the Berlin Wall. Econometrica 83(6), 2127–2189. [doi:10.3982/ecta10876](https://doi.org/10.3982/ecta10876)
