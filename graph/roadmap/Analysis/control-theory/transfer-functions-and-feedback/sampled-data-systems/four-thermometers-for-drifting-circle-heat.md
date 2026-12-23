# Four thermometers for drifting circle heat

On the labeled circle of circumference $2\pi$, let $u_t=\kappa u_{xx}-c u_x$ with unknown constants $\kappa>0$, $c\in\mathbb R$ and unknown real initial profile $f\in L^2(dx/(2\pi))$. For a known sampling period $\Delta>0$, fixed point thermometers give the exact vectors $y_k=(u(k\Delta,\theta_j))_j$ at all **positive** integers $k$. Here $u$ is the solution given for $t>0$ by the Fourier series $u(t,x)=\sum_{n\in\mathbb Z}a_ne^{-\kappa n^2t-inct}e^{inx}$, with $a_n=\int f(x)e^{-inx}\,dx/(2\pi)$. The thermometers do not rotate and no transition operator or time-zero point evaluation is available.

Four positions $\theta_j=j\alpha$, $j=0,1,2,3$, with $\alpha/\pi$ irrational, determine $\kappa$ and $f$ up to almost-everywhere equality whenever $f$ is nonconstant. They determine $c$ precisely modulo $2\pi/(g\Delta)$, where $g$ is the greatest common divisor of the positive frequencies with nonzero Fourier coefficient of $f$. These are the only compatible models. A constant record identifies the constant profile, but neither parameter. For a nonconstant profile, a second sampling period in irrational ratio to the first removes the drift ambiguity altogether.

More generally for any finite list of fixed, labeled positions put

$$v_n=(e^{in\theta_j})_j,\qquad V_n=\operatorname{span}_{\mathbb R}\{\operatorname{Re}v_n,\operatorname{Im}v_n\},\qquad n\ge1.$$

The stated uniform recovery for one clock, including the constant case, holds **if and only if** every $V_n$ has dimension two and $V_n\cap V_m=\{0\}$ for all distinct positive integers $n,m$. No three-position design works uniformly: even for zero drift there are smooth real single-mode profiles at different diffusivities giving the same nonconstant temperature records.

## Depends on

- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): the Fourier coefficients $a_n$ of $f$ and the series defining $u$.

## Proof depends on

- [Uniqueness of Fourier coefficients in L²](../../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md): the Fourier coefficients of an $L^2$ profile determine it.

## Expansion

This page keeps the identification by the four positions $j\alpha$. A good expansion gives each other result its own planned page, ordered through `## Depends on` (this page and the three-position result depending on the criterion):

- the criterion for an arbitrary finite design: every $V_n$ of dimension two and $V_n\cap V_m=\{0\}$ for $n\ne m$;
- the failure of every three-position design;
- the removal of the drift ambiguity by a second sampling period in irrational ratio.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.1) and (6.1.4)–(6.1.5), printed p. 209, for the heat equation and its separated decay factor; §6.1.3(c) and §6.1.4, (6.1.21), printed p. 212, for periodic boundary conditions and the surviving constant mode. Deriving the separated time equation is posed as an exercise in the unnumbered “explain, how” instruction immediately after (6.1.4), printed p. 209; the periodic drift version of that calculation is derived here. The uniform drift is a model hypothesis; identification from fixed sensors, the spatial criterion, exact aliases and sharp sensor count are deductions here.
