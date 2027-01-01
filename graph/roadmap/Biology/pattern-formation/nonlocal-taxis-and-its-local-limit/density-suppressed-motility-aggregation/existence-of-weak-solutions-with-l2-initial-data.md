# Existence of weak solutions with L2 initial data

This page is about the nonlocal nonlinear diffusion equation that is the mean-field limit of density-suppressed random walks. It asks whether this equation has a weak solution on a finite time interval when the initial density is square integrable and is a probability measure.

**Mean-field equation.** For a density $\varrho(t,x)$ with time $t\in[0,T]$, $T>0$ a time horizon, and position $x\in\mathbb R^d$, $d$ the space dimension, the mean-field equation with initial datum $\varrho_0$ is

$$\partial_t\varrho=\Delta\big(F(W*\varrho)\,\varrho\big),\qquad F=\tfrac12G^2,\qquad \varrho(0,\cdot)=\varrho_0.$$

Here $(W*\varrho)(x)=\int_{\mathbb R^d}W(x-y)\,\varrho(y)\,dy$ is the average density that individuals sense through the weight $W(x)=w(|x|)$, which is bounded, nonnegative, nonincreasing and integrable. The function $G:\mathbb R_+\to\mathbb R_+$ is the bounded, nonnegative and nonincreasing amplitude of the individual random walk, so $F$ is the density-dependent motility.

**Notation.** $\mathcal P(\mathbb R^d)$ is the set of probability measures on $\mathbb R^d$. $L^2=L^2(\mathbb R^d)$ is the space of square-integrable functions. $H^1$ is the space of $L^2$ functions whose weak gradient is in $L^2$, and $H^{-1}$ is its dual space. $H^2(\mathbb R^d)$ is the space of $L^2$ functions whose weak derivatives up to order two are in $L^2$. $W^{1,\infty}(\mathbb R^d)$ is the space of bounded functions with bounded weak gradient. $L^\infty(0,T;X)$ and $L^2(0,T;X)$ are the spaces of functions of time with values in $X$ that are essentially bounded, or square integrable, in $X$-norm. $H^1(0,T;H^{-1})$ is the space of functions in $L^2(0,T;H^{-1})$ whose time derivative is also in $L^2(0,T;H^{-1})$.

**Weak solution.** A weak solution is a $\varrho$ in the spaces named in the theorem, with $\varrho(t)\in\mathcal P(\mathbb R^d)$ for almost every $t$ and $\varrho(0)=\varrho_0$, such that for every smooth, compactly supported test function $\varphi(t,x)$

$$\int_0^T\langle\partial_t\varrho,\varphi\rangle\,dt+\int_0^T\!\!\int_{\mathbb R^d}\nabla\big(F(W*\varrho)\,\varrho\big)\cdot\nabla\varphi\,dx\,dt=0,$$

where $\langle\cdot,\cdot\rangle$ is the duality between $H^{-1}$ and $H^1$.

**Theorem.** Let $F$ be bounded, nonnegative, nonincreasing and $C^1$ with globally Lipschitz derivative, with $G=\sqrt{2F}$ globally Lipschitz, and let $W\in W^{1,\infty}(\mathbb R^d)\cap H^2(\mathbb R^d)$. For $\varrho_0\in L^2(\mathbb R^d)\cap\mathcal P(\mathbb R^d)$ and $T>0$ there is a weak solution $\varrho\in L^\infty(0,T;L^2)\cap L^\infty(0,T;\mathcal P)\cap H^1(0,T;H^{-1})$ with $F(W*\varrho)\varrho\in L^2(0,T;H^1)$.

## Remarks

The source's claims beyond the statement above. The mean-field equation is obtained, by a formal calculation, as the limit $N\to\infty$ of an individual-based model in which individuals at positions $x_i$, $i=1,\dots,N$, sense the density $\vartheta_i=\frac1N\sum_{j\ne i}W(x_i-x_j)$ and move by the random walk $dx_i=G(\vartheta_i)\,dB^i_t$ with independent Brownian motions $B^i$ (Section 3.1, (2.2), (3.1)–(3.4)). In a second-order variant, velocities obey $dv_i=-H(\vartheta_i)v_i\,dt+G(\vartheta_i)\,dB^i_t$ with nondecreasing damping $H$ (Section 3.2, (3.5)); the diffusive limit of its kinetic equation is $\partial_t\varrho=\frac d2\nabla\cdot\bigl(H(W*\varrho)^{-1}\nabla(T\varrho)\bigr)$ with local temperature $T=G(W*\varrho)^2/(2H(W*\varrho))$, which for constant $H$ reduces to the mean-field equation, possibly up to a linear rescaling of time (Section 3.3, (3.13)). The model has no explicit aggregative force: aggregation comes only from individuals reducing their random motion in response to a higher perceived density (Abstract and Introduction).

## Sources

- M. Burger, J. Haškovec, M.-T. Wolfram, "Individual based and mean-field modeling of direct aggregation", *Physica D* (2013), Section 4: the mean-field equation (4.1) with initial condition (4.2), the assumptions following (4.2), Definition 1 (weak formulation (4.3)) and Theorem 1, <https://doi.org/10.1016/j.physd.2012.11.003>, PMCID: PMC4047626.
