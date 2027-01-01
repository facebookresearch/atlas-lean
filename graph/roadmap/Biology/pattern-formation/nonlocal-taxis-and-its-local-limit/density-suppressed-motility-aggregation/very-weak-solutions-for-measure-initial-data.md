# Very weak solutions for measure initial data

This page is about the nonlocal nonlinear diffusion equation that is the mean-field limit of density-suppressed random walks. It asks whether this equation still has a solution, in a distributional sense, when the initial datum is only a probability measure, for example a sum of Dirac masses.

**Mean-field equation.** For a family of probability measures $\varrho(t)$ on $\mathbb R^d$, with time $t\in[0,T]$, $T>0$ a time horizon, and $d$ the space dimension, the mean-field equation with initial datum $\varrho_0$ is

$$\partial_t\varrho=\Delta\big(F(W*\varrho)\,\varrho\big),\qquad F=\tfrac12G^2,\qquad \varrho(0)=\varrho_0.$$

Here $(W*\varrho)(x)=\int_{\mathbb R^d}W(x-y)\,d\varrho(y)$ is the average density that individuals sense through the weight $W(x)=w(|x|)$, which is bounded, nonnegative, nonincreasing and integrable. The function $G:\mathbb R_+\to\mathbb R_+$ is the bounded, nonnegative and nonincreasing amplitude of the individual random walk, so $F$ is the density-dependent motility.

**Notation.** $\mathcal P(\mathbb R^d)$ is the set of probability measures on $\mathbb R^d$. $L^\infty(0,T;\mathcal P)$ is the set of families $t\mapsto\varrho(t)$ of probability measures for almost every $t\in(0,T)$. $H^2(\mathbb R^d)$ is the space of $L^2$ functions whose weak derivatives up to order two are in $L^2$. $W^{1,\infty}(\mathbb R^d)$ is the space of bounded functions with bounded weak gradient.

**Very weak (distributional) solution.** This is a $\varrho\in L^\infty(0,T;\mathcal P)$ such that for every smooth, compactly supported test function $\varphi(t,x)$ on $[0,T)\times\mathbb R^d$

$$\int_0^T\!\!\int_{\mathbb R^d}\big(\partial_t\varphi+F(W*\varrho)\,\Delta\varphi\big)\,d\varrho(t)\,dt+\int_{\mathbb R^d}\varphi(0,x)\,d\varrho_0(x)=0,$$

where $d\varrho(t)$ is integration with respect to the probability measure $\varrho(t)$.

**Theorem.** Let $F$ be bounded, nonnegative, nonincreasing and $C^1$ with globally Lipschitz derivative, with $G=\sqrt{2F}$ globally Lipschitz, let $W\in W^{1,\infty}(\mathbb R^d)\cap H^2(\mathbb R^d)$, and let $T>0$. For any probability measure $\varrho_0\in\mathcal P(\mathbb R^d)$ there is a very weak (distributional) solution $\varrho\in L^\infty(0,T;\mathcal P)$.

## Sources

- M. Burger, J. Haškovec, M.-T. Wolfram, "Individual based and mean-field modeling of direct aggregation", *Physica D* (2013), Section 4: the mean-field equation (4.1) with initial condition (4.2), the assumptions following (4.2), Definition 2 (very weak formulation (4.7)) and Theorem 2, <https://doi.org/10.1016/j.physd.2012.11.003>, PMCID: PMC4047626.
