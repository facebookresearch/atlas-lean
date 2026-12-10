# Uniform asymptotic stability of the disease-free equilibrium of a Caputo HIV/AIDS model

This page concerns a Caputo fractional-order SICA model of HIV/AIDS transmission with a chronic treated stage. It asks whether the disease-free equilibrium is uniformly asymptotically stable in the feasible region when the basic reproduction number is below one, for every fractional order between 0 and 1.

**Model.** For $\alpha\in(0,1)$ let ${}^C_{t_0}D^\alpha_t$ be the Caputo derivative: for a continuously differentiable function $f$, ${}^C_{t_0}D^\alpha_tf(t)=\frac{1}{\Gamma(1-\alpha)}\int_{t_0}^t\frac{f'(\xi)}{(t-\xi)^{\alpha}}\,d\xi$, where $\Gamma$ is the gamma function. It is written ${}^CD^\alpha$ below. Susceptibles $S$, HIV-infected without AIDS symptoms $I$, infected under ART with a viral load low enough to be chronic $C$, and AIDS patients $A$ satisfy

$${}^CD^\alpha S=\Lambda-\beta(I+\eta_CC+\eta_AA)S-\mu S,\qquad {}^CD^\alpha I=\beta(I+\eta_CC+\eta_AA)S-(\rho+\phi+\mu)I+\omega C+\gamma A,$$

$${}^CD^\alpha C=\phi I-(\omega+\mu)C,\qquad {}^CD^\alpha A=\rho I-(\gamma+\mu+d)A,$$

with recruitment $\Lambda$, effective contact rate for HIV transmission $\beta$, natural death $\mu$, AIDS death $d$, relative infectiousness $\eta_C,\eta_A$, progression rates $\rho,\phi$ and return rates $\omega,\gamma$ (treatment). The region $\Omega=\{(S,I,C,A)\in\mathbb R^4_+:S+I+C+A\le\Lambda/\mu\}$ is feasible, where $\mathbb R^4_+$ is the set of vectors in $\mathbb R^4$ with nonnegative entries. With $\xi_1=\gamma+\mu+d$, $\xi_2=\omega+\mu$,

$$\mathcal N=\beta\bigl(\xi_2(\xi_1+\rho\eta_A)+\eta_C\phi\xi_1\bigr),\qquad \mathcal D=\mu\bigl(\xi_2(\rho+\xi_1)+\phi\xi_1+\rho d\bigr)+\rho\omega d,\qquad R_0=\frac{\Lambda}{\mu}\frac{\mathcal N}{\mathcal D}.$$

**Equilibrium.** The disease-free equilibrium is $\Sigma_0=(\Lambda/\mu,0,0,0)$.

**Theorem.** For every order $\alpha\in(0,1)$: if $R_0<1$, $\Sigma_0$ is uniformly asymptotically stable in $\Omega$.

## Expansion

Uniform asymptotic stability of Caputo systems follows from a fractional Lyapunov theorem: a $C^1$ function $L$ squeezed between positive definite $W_1\le L\le W_2$ with ${}^CD^\alpha L\le-W_3$ certifies it. For $\Sigma_0$ a linear combination $c_1I+c_2C+c_3A$ has fractional derivative bounded by a negative multiple of the infected states when $R_0<1$. Local stability can alternatively be read from Matignon's criterion that all eigenvalues of the Jacobian satisfy $|\arg\lambda|>\alpha\pi/2$. The threshold is the same as for the integer-order model and independent of the memory order $\alpha$.

## Sources

- Cristiana J. Silva, Delfim F.M. Torres, "Stability of a fractional HIV/AIDS model", Mathematics and Computers in Simulation 164 (2019), 180–190, <https://doi.org/10.1016/j.matcom.2019.03.016>. Published version of arXiv:1903.02534, cited next; locators there refer to the arXiv version.
- C. J. Silva, D. F. M. Torres, "Stability of a fractional HIV/AIDS model", arXiv:1903.02534 (2019), Theorem 3.1 (Section 3.2). <https://doi.org/10.48550/arXiv.1903.02534>
