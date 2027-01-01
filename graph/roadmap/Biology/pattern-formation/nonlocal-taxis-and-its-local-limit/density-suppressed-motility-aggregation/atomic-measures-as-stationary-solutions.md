# Atomic measures as stationary solutions

This page is about the nonlocal nonlinear diffusion equation that is the mean-field limit of density-suppressed random walks, when the random motion stops completely above a threshold density. It asks which finite sums of point masses do not move in time under this equation.

**Mean-field equation.** For probability measures $\varrho(t)$ on $\mathbb R^d$, with $d$ the space dimension, the mean-field equation is

$$\partial_t\varrho=\Delta\big(F(W*\varrho)\,\varrho\big),\qquad F=\tfrac12G^2.$$

Here $(W*\varrho)(x)=\int_{\mathbb R^d}W(x-y)\,d\varrho(y)$ is the average density that individuals sense through the weight $W(x)=w(|x|)$, which is bounded, nonnegative, nonincreasing and integrable. The function $G:\mathbb R_+\to\mathbb R_+$ is the bounded, nonnegative and nonincreasing amplitude of the individual random walk (degeneracy $G=0$ allowed), so $F$ is the density-dependent motility. $s_0$ is a threshold value of the sensed density.

**Notation.** $\delta_{x}$ is the Dirac mass at the point $x\in\mathbb R^d$. An atomic measure $\sum_{i=1}^Nc_i\delta_{x_i}$ puts the mass $c_i$ at each of $N$ points $x_i\in\mathbb R^d$. $W(0)$ is the value of the weight at zero distance. $H^2(\mathbb R^d)$ is the space of $L^2$ functions whose weak derivatives up to order two are in $L^2$. $W^{1,\infty}(\mathbb R^d)$ is the space of bounded functions with bounded weak gradient.

**Stationary distributional solution.** This is a measure $\varrho$ that, taken constant in time with initial datum $\varrho_0=\varrho$, satisfies the very weak formulation: for every smooth, compactly supported test function $\varphi(t,x)$ on $[0,T)\times\mathbb R^d$,

$$\int_0^T\!\!\int_{\mathbb R^d}\big(\partial_t\varphi+F(W*\varrho)\,\Delta\varphi\big)\,d\varrho\,dt+\int_{\mathbb R^d}\varphi(0,x)\,d\varrho(x)=0,$$

where $d\varrho$ is integration with respect to $\varrho$. For a time-constant $\varrho$ this is the same as $\int_{\mathbb R^d}F(W*\varrho)\,\Delta\psi\,d\varrho=0$ for every smooth, compactly supported $\psi$ on $\mathbb R^d$.

**Theorem.** Let $F$ be bounded, nonnegative, nonincreasing and $C^1$ with globally Lipschitz derivative, with $G=\sqrt{2F}$ globally Lipschitz, and let $W\in W^{1,\infty}(\mathbb R^d)\cap H^2(\mathbb R^d)$. If $G(s)=0$ for all $s\ge s_0$ and $W$ is continuous, every atomic measure $\varrho=\sum_{i=1}^Nc_i\delta_{x_i}$ with $c_iW(0)>s_0$ for all $i$ is a stationary distributional solution.

## Remarks

The source's claims beyond the statement above. In simulations with $G>0$, the stationary solutions of the mean-field equation consist of one or more localized, but not compactly supported, aggregates (clumps); the source does not characterize them analytically (Section 4.3 and Sections 5.3–5.4).

## Sources

- M. Burger, J. Haškovec, M.-T. Wolfram, "Individual based and mean-field modeling of direct aggregation", *Physica D* (2013), Section 4: the mean-field equation (4.1), the assumptions following (4.2), Definition 2 (very weak formulation (4.7)); Section 4.3 (Stationary solutions), <https://doi.org/10.1016/j.physd.2012.11.003>, PMCID: PMC4047626.
