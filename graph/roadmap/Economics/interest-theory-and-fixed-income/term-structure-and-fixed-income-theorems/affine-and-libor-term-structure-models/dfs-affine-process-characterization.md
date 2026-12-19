# Duffie-Filipovic-Schachermayer characterization of affine processes

A regular affine Markov process on the canonical state space is characterized by an admissible parameter set, and its conditional characteristic function is exponential-affine in the state with exponents solving generalized Riccati equations.

**Setting.** Let $\mathcal{D}=\mathbb{R}_{\ge0}^m\times\mathbb{R}^n$, $I=\{1,\dots,m\}$, $J=\{m+1,\dots,m+n\}$. A time-homogeneous, stochastically continuous Markov process $X$ on $\mathcal{D}$ with a cemetery state for killing (the test function $e^{\langle u,\cdot\rangle}$ is set to zero at the cemetery) is affine if there are $\phi(t,u)\in\mathbb{C}$ and $\psi(t,u)\in\mathbb{C}^{m+n}$ with

$$
\mathbb{E}_x\big[e^{\langle u,X_t\rangle}\big]=\exp\big(\phi(t,u)+\langle\psi(t,u),x\rangle\big),\qquad t\ge0,\ x\in\mathcal{D},\ u\in i\mathbb{R}^{m+n},
$$

and regular if $\partial_t\phi$ and $\partial_t\psi$ exist at $t=0^+$ and are continuous in $u$.

**Theorem (Duffie, Filipovic and Schachermayer 2003).** A regular affine process corresponds to admissible parameters $(a,\alpha,b,\beta,c,\gamma,m,\mu)$: diffusion matrices $a,\alpha_i$, drift $b+\beta x$, killing rates $c+\langle\gamma,x\rangle\ge0$ and jump measures $m,\mu_i$, subject to the positivity and integrability restrictions that keep $\mathcal{D}$ invariant (in particular $a_{II}=0$, $\alpha_j=0$ for $j\in J$, $b\in\mathcal{D}$, $\beta_{IJ}=0$, $\mu_j=0$ for $j\in J$). Conversely every admissible set defines a regular affine process. Moreover

$$
\partial_t\phi(t,u)=F(\psi(t,u)),\quad \partial_t\psi_I(t,u)=R_I(\psi(t,u)),\quad \psi_J(t,u)=e^{\beta_{JJ}^\top t}u_J,
$$

with $\phi(0,u)=0$, $\psi(0,u)=u$, where $F(u)=\tfrac12\langle u,au\rangle+\langle b,u\rangle-c+\int(e^{\langle u,\xi\rangle}-1-\langle u_J,\chi_J(\xi)\rangle)\,m(\mathrm{d}\xi)$ and $R_i$ has the same form with $\alpha_i,\beta_i,\gamma_i,\mu_i$ and truncation over $J\cup\{i\}$.

## Expansion

- From the Markov property, derive the semiflow equations for $\phi$ and $\psi$ and differentiate at $t=0^+$ using regularity.
- Identify $F$ and $R$ as Lévy-Khintchine exponents and read off admissibility from positivity on $\mathcal{D}$.
- Construct the process from admissible parameters through existence of solutions to the generalized Riccati equations and a positive-definiteness argument.

## Depends on

- [Affine short-rate model](affine-short-rate-model.md)

## Proof depends on

- [Duffie-Kan characterization of exponential-affine bond prices](duffie-kan-affine-yield-riccati.md)

## Sources

- [D. Duffie, D. Filipovic and W. Schachermayer, Affine processes and applications in finance, Annals of Applied Probability 13 (2003), 984-1053](https://doi.org/10.1214/aoap/1060202833)
