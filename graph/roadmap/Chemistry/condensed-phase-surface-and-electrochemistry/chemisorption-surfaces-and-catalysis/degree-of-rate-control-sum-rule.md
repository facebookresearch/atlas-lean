# Campbell Degree-of-Rate-Control Sum Rule

For any steady-state mean-field microkinetic mechanism with nonzero rate, the degrees of rate control of the elementary steps, taken at fixed step equilibrium constants, sum exactly to one, by Euler's theorem for the degree-one homogeneity of the rate in the rate constants.

Consider a catalytic mechanism with elementary steps $i=1,\dots,M$ acting on a coverage vector $\theta\in\mathbb{R}^n$ at fixed gas pressures and temperature. Step $i$ has net rate $\rho_i(\theta;\kappa)=\kappa_i\big(g_i^+(\theta)-g_i^-(\theta)/K_i\big)$, where $\kappa_i>0$ is its forward rate constant, $K_i>0$ its equilibrium constant (held fixed), and $g_i^\pm$ are $C^1$ mass-action monomials including pressures. Steady states solve

$$
\sum_{i=1}^M\nu_i\,\rho_i(\theta;\kappa)=0,\qquad L\theta=\ell,
$$

with stoichiometric vectors $\nu_i\in\mathbb{R}^n$ and site-conservation constraints $L\theta=\ell$ (independent of $\kappa$). The turnover rate is $r(\kappa)=\sum_i c_i\rho_i(\theta^*(\kappa);\kappa)$ for fixed weights $c_i$.

Assume $\theta^*(\kappa)$ is a steady state at which the Jacobian of the full system (steady-state equations, with redundant rows replaced by the conservation constraints) with respect to $\theta$ is invertible, so that $\theta^*$ extends to a unique $C^1$ steady-state branch near $\kappa$, and assume $r(\kappa)\neq0$. Define the degree of rate control of step $i$ by

$$
X_{RC,i}=\frac{\kappa_i}{r}\frac{\partial r}{\partial\kappa_i}\Big|_{\kappa_j\,(j\neq i),\;K_1,\dots,K_M\ \text{fixed}}.
$$

**Theorem.** $\sum_{i=1}^MX_{RC,i}=1$.

## Context

The degree of rate control generalizes the notion of a rate-determining step: a step with $X_{RC,i}=1$ is rate determining, while in general control is shared. Because lowering a transition-state free energy at fixed thermodynamics multiplies both forward and reverse rate constants of that step, $X_{RC,i}$ measures how sensitive the rate is to each transition state.

## Depends on

None.

## Proof depends on

None.

## Expansion

Scaling all forward constants by $\lambda>0$ at fixed $K_i$ multiplies every $\rho_i$ by $\lambda$, so $\theta^*(\kappa)$ remains a steady state for $\lambda\kappa$; by uniqueness of the branch from the implicit function theorem, $\theta^*(\lambda\kappa)=\theta^*(\kappa)$ for $\lambda$ near $1$. Hence $r(\lambda\kappa)=\lambda r(\kappa)$ near $\lambda=1$, and differentiating at $\lambda=1$ gives Euler's identity $\sum_i\kappa_i\,\partial r/\partial\kappa_i=r$; dividing by $r\neq0$ yields the sum rule. The prerequisites are the implicit function theorem for the constrained steady-state system, the chain rule, and Euler's relation for functions homogeneous of degree one along rays.

## Sources

- [C. T. Campbell, Finding the rate-determining step in a mechanism: comparing DeDonder relations with the "degree of rate control", J. Catal. 204 (2001) 520–524](https://doi.org/10.1006/jcat.2001.3396)
- [C. Stegelmann, A. Andreasen, C. T. Campbell, Degree of rate control: how much the energies of intermediates and transition states control rates, J. Am. Chem. Soc. 131 (2009) 8077–8082](https://doi.org/10.1021/ja9000097)
