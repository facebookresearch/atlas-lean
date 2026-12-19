# Speck–Seifert Fluctuation–Dissipation Theorem in Nonequilibrium Steady States

For overdamped Langevin dynamics in a nonequilibrium steady state, the linear response to a potential perturbation equals the equilibrium fluctuation-dissipation expression minus a correlation with the local mean velocity, which vanishes in equilibrium.

Let $x$ take values in the torus $\mathbb{T}^{d}=(\mathbb{R}/\ell\mathbb{Z})^{d}$, let $F$ be a smooth vector field on $\mathbb{T}^{d}$ (not necessarily a gradient), $\mu>0$ the mobility and $\beta>0$, and consider

$$
dx_{t}=\mu\big(F(x_{t})+h(t)\nabla B(x_{t})\big)dt+\sqrt{2\mu/\beta}\,dW_{t},
$$

with $B,A\in C^{\infty}(\mathbb{T}^{d})$ and $h$ bounded measurable. At $h=0$ let $p_{s}>0$ be the unique stationary density, $j_{s}=\mu Fp_{s}-(\mu/\beta)\nabla p_{s}$ the stationary current and $\nu_{s}=j_{s}/p_{s}$ the local mean velocity; let $\langle\cdot\rangle$ denote the stationary process at $h=0$, and define $R_{AB}$ by $\langle A(x_{t})\rangle_{h}-\langle A\rangle=\int_{-\infty}^{t}R_{AB}(t-s)h(s)\,ds+o(\|h\|_{\infty})$ for $h$ supported in a bounded-below interval. Then for $t>s$

$$
R_{AB}(t-s)=\beta\Big[\frac{\partial}{\partial s}\big\langle A(x_{t})B(x_{s})\big\rangle-\big\langle A(x_{t})\,\nu_{s}(x_{s})\cdot\nabla B(x_{s})\big\rangle\Big].
$$

If $F=-\nabla U$, then $j_{s}=0$ and the equilibrium fluctuation-dissipation theorem is recovered.

## Context

The result shows that the violation of the fluctuation-dissipation theorem in a driven steady state is a correlation with the local mean velocity, so the equilibrium form is restored in the frame comoving with the stationary flow; it is used for driven colloids and active matter.

## Depends on

None.

## Proof depends on

None.

## Expansion

With Fokker-Planck operator $\mathcal{L}p=-\nabla\cdot(\mu Fp-(\mu/\beta)\nabla p)$, first-order perturbation theory gives $R_{AB}(u)=\int A\,e^{u\mathcal{L}}\big[-\mu\nabla\cdot(p_{s}\nabla B)\big]dx$ for $u>0$. On the other hand, $\partial_{s}\langle A(x_{t})B(x_{s})\rangle=-\int A\,e^{u\mathcal{L}}\mathcal{L}(Bp_{s})\,dx$, and $\mathcal{L}(Bp_{s})=-j_{s}\cdot\nabla B+(\mu/\beta)\nabla\cdot(p_{s}\nabla B)$ because $\nabla\cdot j_{s}=0$; comparing the two expressions gives the formula. Key sub-lemmas: existence, uniqueness, smoothness and positivity of $p_{s}$ on the torus, Duhamel's formula for the perturbed Fokker-Planck semigroup, and identification of $\int A\,e^{u\mathcal{L}}(gp_{s})\,dx$ with the stationary correlation $\langle A(x_{t})g(x_{s})\rangle$.

## Sources

- [T. Speck and U. Seifert, Restoring a fluctuation-dissipation theorem in a nonequilibrium steady state, Europhys. Lett. 74 (2006), 391-396](https://doi.org/10.1209/epl/i2005-10549-4)
