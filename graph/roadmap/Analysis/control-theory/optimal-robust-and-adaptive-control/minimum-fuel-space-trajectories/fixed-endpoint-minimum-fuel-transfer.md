# Fixed-endpoint minimum-fuel transfer

Fix a transfer time $t_f\ge 0$, positions $r_0,r_f\in\mathbb R^3$, velocities
$v_0,v_f\in\mathbb R^3$ and initial spacecraft mass $m_0>0$. The objective is to
maximize the final mass $m(t_f)$ over admissible controls and trajectories.

For position $r$, velocity $v$ and mass $m$, use the
[bounded-thrust dynamics](bounded-thrust-dynamics.md)

$$
\dot r=v,\qquad \dot v=g(r)+\frac{T}{m}u,\qquad \dot m=-\frac{T}{c}.
$$

Here $g$ is a smooth gravity field and $c>0$ is the constant exhaust speed.
Fix a maximum thrust $T_{\max}>0$ and a dry mass $m_{\mathrm{dry}}>0$.

This page takes the thrust magnitude $T$ and unit direction $u$ to form a
Lebesgue-measurable control $(T,u):[0,t_f]\to U$, where $U$ carries its Borel
$\sigma$-algebra and is given by

$$
U=[0,T_{\max}]\times\{u\in\mathbb R^3:\|u\|=1\}.
$$

An admissible pair consists of such a control and an absolutely continuous
state $(r,v,m):[0,t_f]\to\mathbb R^3\times\mathbb R^3\times(0,\infty)$
satisfying the state equations almost everywhere and the endpoint conditions

$$
(r(0),v(0),m(0))=(r_0,v_0,m_0),\qquad (r(t_f),v(t_f))=(r_f,v_f).
$$

The pair must also satisfy the fuel budget

$$
\int_0^{t_f} T(s)\,ds\le c(m_0-m_{\mathrm{dry}}),
$$

which keeps $m(t)\ge m_{\mathrm{dry}}$ throughout the transfer. The problem
does not assume that an admissible pair exists or that the maximum is attained.

## Depends on

- [Bounded-thrust dynamics at constant exhaust speed](bounded-thrust-dynamics.md)
- [The successive derivative criterion](../../../calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/the-successive-derivative-criterion.md): smoothness of $g$.
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): the control.
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): the state trajectory.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the state equations.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the fuel budget.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the change in mass on each subinterval.
- [Bochner integral under almost everywhere equality](../../../harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-unchanged-by-null-modification.md): the almost everywhere mass equation.
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): the constant factor $-1/c$.
- [Nonnegativity of an integral on an ordered interval](../../../ordinary-differential-equations/mechanical-and-engineering-models/rocket-ascent-losses/nonnegativity-of-an-integral-on-an-ordered-interval.md): nonnegative thrust accumulation.

## Sources

- M. Rasotto, R. Armellin and P. Di Lizia, [*Multi-Step Optimization Strategy for Fuel-Optimal Orbital Transfer of Low-Thrust Spacecraft*](https://re.public.polimi.it/bitstream/11311/961992/4/RASOA_OA_01-16.pdf), Engineering Optimization 48 (2016), 519–542, accepted manuscript, §§2.1–2.2, 2.4 and 3.1, pp. 3–8, (1)–(4), (10), (19) and (22)–(23): fixed-time boundary data and rendezvous in the two-body model.
- J. M. Longuski, J. J. Guzman and J. E. Prussing, [*Optimal Control with Aerospace Applications*](https://prussing.ae.illinois.edu/ae508/lgp_chapter10.pdf), Microcosm Press and Springer, 2014, author's chapter 10 PDF, §10.4, pp. 191–192, (10.10)–(10.13), for the final-mass objective; §10.5.1, pp. 193–194, thrust bounds and (10.29).
- L. Mascolo and L. Casalino, [*Optimal Escape from Sun-Earth and Earth-Moon L2 with Electric Propulsion*](https://iris.polito.it/retrieve/handle/11583/2960420/575291), Aerospace 9 (2022), article 186, §2, p. 3, (3), for the mass equation in terms of thrust and constant exhaust speed.
