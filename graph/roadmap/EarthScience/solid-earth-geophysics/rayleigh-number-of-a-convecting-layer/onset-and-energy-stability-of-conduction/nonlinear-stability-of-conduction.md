# Nonlinear stability of conduction between rigid plates

Use the [variational test for a periodic layer](variational-test-for-decay.md). Fix the period $a>0$, the Rayleigh number $R>0$ and the Prandtl number $P>0$. Assume the minimum $\lambda_a(R)$ of the disturbance quotient is strictly positive.

Consider any smooth real solution for $t\ge 0$ of the nonlinear disturbance equations

$$
\begin{aligned}
P^{-1}\bigl(\partial_t u+(u\cdot\nabla)u\bigr)&=-\nabla p+\Delta u+R\theta e_z,\\
\nabla\cdot u&=0,\\
\partial_t\theta+u\cdot\nabla\theta&=\Delta\theta+w.
\end{aligned}
$$

Here $u$ is velocity, $w=u\cdot e_z$ its component along the upward unit vector $e_z$, $p$ the pressure perturbation and $\theta$ the departure from temperature $1-z$. The operators $\nabla$ and $\Delta$ are the spatial gradient and Laplacian. All fields are periodic in both horizontal directions, smooth up to the plates, with $u=0$ and $\theta=0$ at $z=0,1$.

For any initial amplitude, the energy defined using the weighted squared norm $N_R$,

$$
E(t)=\tfrac12 N_R(u(t),\theta(t)),
$$

satisfies $E'(t)=-Q_R(u(t),\theta(t))$, where $Q_R$ is the numerator of the quotient. It decreases strictly whenever $(u,\theta)\ne(0,0)$ and decays exponentially to zero as $t\to\infty$.

## Depends on

- [Boussinesq scaling for convection](../boussinesq-nondimensionalization-and-the-rayleigh-number.md)
- [A variational test for decay between rigid plates](variational-test-for-decay.md)

## Proof depends on

- [Integration by parts on an interval](../../../../Analysis/real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Differentiating a parameter-dependent integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [One-sided decay estimate for a linear differential inequality](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/le-of-decay.md)

## Remarks

The source's claims beyond the statement above. For two rigid plates Kerswell identifies the energy stability limit with the [linear onset threshold](neutral-curve-with-rigid-plates.md) (Lecture 7, §1.1, p. 1). Goluskin likewise reports coincident thresholds for Rayleigh–Bénard convection in a survey manuscript (§2.2.3, p. 35). The sufficient condition above concerns a specified period and does not assert this identification.

## Sources

- R. Kerswell, [*Transition Scenarios: Normality vs Non-Normality*](https://www.damtp.cam.ac.uk/user/rrk26/Papers/lecture7.pdf), WHOI Geophysical Fluid Dynamics Lecture 7, notes by G. Mariotti and L. Ritchie, 28 June 2011, §1.1, p. 1 (arbitrary amplitudes and equality of the energy and linear limits for rigid plates).
- J. Földes, N. E. Glatt-Holtz, G. Richards and J. P. Whitehead, [*Hydrodynamic stability in the presence of a stochastic forcing: A case study in convection*](https://par.nsf.gov/servlets/purl/10618377), *Physica D* 465 (2024), 134196, §§2.1–2.2, p. 3, (4)–(9); §3.1, p. 4, (11)–(18) (periodic cell, energy identity and decay criterion, here with zero forcing and $\tau=1-z$).
- D. Goluskin, [*Internally heated convection and Rayleigh-Bénard convection*](https://arxiv.org/abs/1506.01656v2), arXiv:1506.01656v2, 19 November 2015, §§2.1–2.2, pp. 27–30 and 33–35, (2.1)–(2.5), (2.10)–(2.12), (2.16)–(2.17), (2.30)–(2.35) and §2.2.3 (RB1, coupling parameter $1$; here the energy uses an integral instead of a volume average).
