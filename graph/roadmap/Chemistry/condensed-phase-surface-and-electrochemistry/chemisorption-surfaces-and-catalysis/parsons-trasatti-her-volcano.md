# Parsons–Trasatti Hydrogen-Evolution Volcano Theorem

For hydrogen evolution through one adsorbed intermediate with Langmuir coverage, the exchange current density $i_0=ek_0/(1+e^{|\Delta G_H|/k_BT})$ is even in the hydrogen adsorption free energy, strictly decreasing in $|\Delta G_H|$, and maximal at $\Delta G_H=0$: a symmetric volcano.

Let $\Delta G_H\in\mathbb{R}$ be the free energy of $\mathrm{H^+}+e^-+{*}\rightleftharpoons\mathrm{H}^*$ at the equilibrium potential, $k_BT>0$, and let the equilibrium Langmuir coverage be

$$
\theta(\Delta G_H)=\frac{1}{1+\exp(\Delta G_H/k_BT)}.
$$

Let $k_0>0$ be a rate constant independent of $\Delta G_H$ and $e>0$ the elementary charge. In the rate-limiting-branch model the exchange current density is $i_0=ek_0(1-\theta)$ for $\Delta G_H\le0$ (desorption-limited, few free sites) and $i_0=ek_0\theta$ for $\Delta G_H>0$ (adsorption-limited, few occupied sites).

**(i)** For all $\Delta G_H$,

$$
i_0=ek_0\min(\theta,1-\theta)=\frac{ek_0}{1+\exp(|\Delta G_H|/k_BT)}.
$$

**(ii)** $i_0$ is even in $\Delta G_H$, strictly decreasing in $|\Delta G_H|$, and has the unique maximum $ek_0/2$ at $\Delta G_H=0$.

**(iii)** $\big|\ln i_0-\ln(ek_0)+|\Delta G_H|/k_BT\big|\le\ln2$, so $\ln i_0$ has asymptotic slopes $\pm1/k_BT$ on the two legs of the volcano.

**(iv)** For the symmetric variant $i_0^{s}=ek_0\,\theta^{1/2}(1-\theta)^{1/2}$ (equal transfer coefficients $1/2$ for adsorption and desorption), $i_0^{s}=ek_0/\big(2\cosh(\Delta G_H/2k_BT)\big)$, which is also even with unique maximum at $\Delta G_H=0$ and asymptotic slopes $\pm1/(2k_BT)$ in $\ln i_0^{s}$.

## Context

The hydrogen-evolution volcano, predicted by Parsons and observed by Trasatti against metal–hydrogen bond strength, is the simplest instance of the Sabatier principle in electrocatalysis. It underlies the use of $\Delta G_H\approx0$ as a screening descriptor for hydrogen-evolution catalysts.

## Depends on

None.

## Proof depends on

None.

## Expansion

From the coverage formula, $\theta\ge1/2$ exactly when $\Delta G_H\le0$, so the branch definition equals $ek_0\min(\theta,1-\theta)$, and $1-\theta=1/(1+e^{-\Delta G_H/k_BT})$ gives the closed form. Evenness and strict monotonicity in $|\Delta G_H|$ follow from monotonicity of the exponential, and (iii) from $1\le1+e^{-|\Delta G_H|/k_BT}\le2$ after factoring $e^{|\Delta G_H|/k_BT}$. For (iv), $\theta(1-\theta)=1/(4\cosh^2(\Delta G_H/2k_BT))$. The prerequisites are the Langmuir equilibrium coverage at the reversible potential and elementary properties of $\exp$, $\ln$ and $\cosh$.

## Sources

- [R. Parsons, The rate of electrolytic hydrogen evolution and the heat of adsorption of hydrogen, Trans. Faraday Soc. 54 (1958) 1053–1063](https://doi.org/10.1039/TF9585401053)
- [J. K. Nørskov, T. Bligaard, A. Logadottir, J. R. Kitchin, J. G. Chen, S. Pandelov, U. Stimming, Trends in the exchange current for hydrogen evolution, J. Electrochem. Soc. 152 (2005) J23–J26](https://doi.org/10.1149/1.1856988)
