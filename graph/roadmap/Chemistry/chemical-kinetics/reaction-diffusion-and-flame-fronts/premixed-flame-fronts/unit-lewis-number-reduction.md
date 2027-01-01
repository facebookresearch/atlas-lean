# Scalar reduction of a premixed flame at unit Lewis number

With equal thermal and material diffusivities (Lewis number one), take both diffusivities to be one.
Let $T$ be the normalized temperature and $Y$ the mass fraction of unburned reactant. Suppose
$T,Y:[0,\infty)\times\mathbb R\to[0,1]$ are continuous, with continuous first time and first and second
space derivatives for $t>0$. For a reaction rate $R:[0,1]\to[0,\infty)$, suppose

$$
T_t=T_{xx}+Y R(T),\qquad Y_t=Y_{xx}-Y R(T)\qquad(t>0,\ x\in\mathbb R).
$$

If $T(0,x)+Y(0,x)=1$ for every $x$, then $Y=1-T$ everywhere and

$$
T_t=T_{xx}+f(T),\qquad f(u)=(1-u)R(u).
$$

When $f$ is an [ignition reaction](ignition-reaction.md), a traveling solution $T(t,x)=\theta(x-ct)$
with $c\in\mathbb R$ and $\theta\in C^2(\mathbb R)$ satisfies the profile equation

$$
\theta''+c\,\theta'+f(\theta)=0.
$$

## Depends on

- [Ignition reaction](ignition-reaction.md)
- [Classical time derivative](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Uniqueness for the heat equation under a Gaussian growth bound](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-equation-on-euclidean-space/uniqueness-under-gaussian-growth.md), for the bounded sum $T+Y$.
- [Derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md), for the wave coordinate.

## Sources

- J. Xin, [*Front propagation in heterogeneous media*](https://webapps.math.uci.edu/~jxin/xinsrev00.pdf), SIAM Review 42 (2000), 161–230, §2.4, p. 172, (2.4.1) and the next two paragraphs, in one space dimension with $d=1$; the rate called $f$ there is $R$ here.
- P. Drábek, S. Jung, E. Ko and M. Zahradníková, [*Traveling waves for combustion reaction-diffusion-convection equations: the full range of wave speeds*](https://arxiv.org/pdf/2606.00638v1), §1, p. 1, (1.1)–(1.3), with $p=2$, $d=1$ and $h=0$. Accepted for Applied Mathematics Letters: [Elsevier's Crossref record](https://api.crossref.org/works/10.1016/j.aml.2026.110146), registered September 19, 2026, read December 21, 2026, assigns volume 185 (2027), article 110146.
