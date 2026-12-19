# Finite-Time Thermodynamic Uncertainty Relation

For a steady-state Markov jump process, every time-integrated current observed over any finite time has squared relative fluctuation at least two divided by the mean entropy production accumulated over that time.

Let $X$ be finite and $w(y\to x)\ge0$, $x\ne y$, time-independent rates with $w(y\to x)>0$ iff $w(x\to y)>0$, defining an irreducible chain with stationary distribution $\pi>0$; start the chain from $\pi$. Let $d(y\to x)\in\mathbb{R}$ be increments with $d(x\to y)=-d(y\to x)$, and for $t>0$ let the current $\mathcal{J}_{t}=\sum_{j}d(x_{j}^{-}\to x_{j}^{+})$, summed over the jumps $x_{j}^{-}\to x_{j}^{+}$ in $[0,t]$. With $k_{B}=1$ let

$$
\sigma=\frac12\sum_{x\ne y}\big(w(y\to x)\pi_{y}-w(x\to y)\pi_{x}\big)\ln\frac{w(y\to x)\pi_{y}}{w(x\to y)\pi_{x}}
$$

be the steady entropy production rate and $\langle\Sigma_{t}\rangle=t\sigma$. Then for every $t>0$

$$
\operatorname{Var}(\mathcal{J}_{t})\,\langle\Sigma_{t}\rangle\ge2\,\langle\mathcal{J}_{t}\rangle^{2},
$$

so whenever $\langle\mathcal{J}_{t}\rangle\ne0$ (which forces $\sigma>0$),

$$
\frac{\operatorname{Var}(\mathcal{J}_{t})}{\langle\mathcal{J}_{t}\rangle^{2}}\ge\frac{2}{\langle\Sigma_{t}\rangle} .
$$

## Context

The thermodynamic uncertainty relation sets a universal trade-off between precision and dissipation for molecular motors, biochemical clocks and chemical reaction networks; the finite-time form makes it applicable to any experimental observation window.

## Depends on

None.

## Proof depends on

None.

## Expansion

Introduce the virtual perturbation $w_{\theta}(y\to x)=w(y\to x)\big(1+\theta J_{xy}/(a_{xy}+a_{yx})\big)$, with $a_{xy}=w(y\to x)\pi_{y}$ and $J_{xy}=a_{xy}-a_{yx}$, for which $\pi$ stays stationary and every steady current is multiplied by $1+\theta$, so $\partial_{\theta}\langle\mathcal{J}_{t}\rangle_{\theta}=\langle\mathcal{J}_{t}\rangle$ at $\theta=0$. The Cramer-Rao inequality for the path measure gives $\langle\mathcal{J}_{t}\rangle^{2}\le\operatorname{Var}(\mathcal{J}_{t})\,\mathcal{I}(0)$, where the path Fisher information is $\mathcal{I}(0)=t\sum_{x<y}J_{xy}^{2}/(a_{xy}+a_{yx})$. The logarithmic-mean inequality bounds this by $t\sigma/2$. Key sub-lemmas: the Radon-Nikodym derivative and Fisher information of jump-process path measures, the Cramer-Rao inequality under differentiability in $\theta$, stationarity of $\pi$ under the perturbation, and the logarithmic-mean inequality. The original proof of Horowitz and Gingrich instead uses a finite-time large-deviation bound; the diffusion analogue is due to Dechant and Sasa.

## Sources

- [J. M. Horowitz and T. R. Gingrich, Proof of the finite-time thermodynamic uncertainty relation for steady-state currents, Phys. Rev. E 96 (2017) 020103](https://doi.org/10.1103/PhysRevE.96.020103)
- [A. Dechant and S. Sasa, Current fluctuations and transport efficiency for general Langevin systems, J. Stat. Mech. (2018) 063209](https://doi.org/10.1088/1742-5468/aac91a)
