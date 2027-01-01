# A saturated grey column limit and an independent equilibrium test

The Simpson–Nakajima question asks whether outgoing longwave flux approaches
a finite limit along a specified family of saturated convective profiles as
the surface warms. A second question is whether stable equilibria disappear
when the absorbed solar flux increases.

**A prescribed column family.** Consider a plane-parallel, hydrostatic,
pure-steam atmosphere in saturation with $P_s(T)=A T^b$ for absolute
temperature $T>0$. Fix $A,b>0$, gravity $g>0$, a constant grey mass
absorption coefficient $K>0$ and the Stefan–Boltzmann constant $\sigma>0$.
Optical depth increases downwards from zero pressure at the top. With unit
vertical attenuation factor, the depth and blackbody source are

$$
\tau=\frac{K P_s(T)}{g},\qquad
B(\tau)=\sigma\left(\frac{g\tau}{KA}\right)^{4/b}.
$$

Use the continuous limit $B(0)=0$. For surface temperature $T_s>0$ put
$s=KAT_s^b/g$. The black surface and adjacent steam have the same temperature.
With no scattering and no incoming longwave radiation from space, use the
upward two-stream equation $U'(\tau)=U(\tau)-B(\tau)$ on $0 < \tau < s$,
with $U$ continuous on $[0,s]$ and $U(s)=B(s)=\sigma T_s^4$. The prescribed
profile need not be in pure radiative equilibrium.

The outgoing flux is

$$
L(s)=U(0)=B(s)e^{-s}+\int_0^s B(t)e^{-t}\,dt.
$$

The first term is transmitted surface emission. For $s>0$ one has
$L'(s)=B'(s)e^{-s}>0$. As $T_s\to\infty$, equivalently $s\to\infty$,

$$
L(s)\longrightarrow L_\infty=\int_0^\infty B(t)e^{-t}\,dt,
\qquad 0 < L_\infty < \infty.
$$

Thus the limit bounds this family but is not attained at a finite surface
temperature. It does not bound other families. In particular, if a fixed
fraction $0 < w\le 1$ of the surface blackbody flux instead passes directly
to space through a transparent spectral window and the remaining outgoing
flux is nonnegative, the total is at least $w\sigma T_s^4$ and diverges.

**Equilibrium and stability.** Independently, let $O(T_s)$ be the outgoing
flux on an open interval of physically accessible surface temperatures.
Assume $O$ is continuously differentiable. For heat capacity $C>0$ and
independently varied absorbed solar flux $S>0$, consider

$$
C\,\frac{dT_s}{dt}=S-O(T_s).
$$

An interior equilibrium $T_c$ satisfies $O(T_c)=S$. It is locally
exponentially attracting if $O'(T_c)>0$ and unstable if $O'(T_c) < 0$.
A zero slope alone does not decide stability.

If $O$ is twice continuously differentiable near $T_c$, a nondegenerate fold
of the equilibrium curve at $S_c=O(T_c)>0$ occurs exactly when
$O'(T_c)=0$ and $O''(T_c)\ne 0$. For nearby $S\ne S_c$ there are locally two
equilibria, one attracting and one unstable, when $(S-S_c)O''(T_c)>0$,
and none when this product is negative.

Neither a limit along a prescribed family nor a maximum of a stratospheric
matching curve by itself identifies a runaway greenhouse threshold on the
accessible equilibrium branch.

## Depends on

- [Optical depth of an absorbing layer](../optical-depth-and-transmission/optical-depth.md)
- [Lambertian blackbody flux](../stefan-boltzmann-flux-of-a-lambertian-surface/integrated-blackbody-flux-eq.md)
- [Two-stream grey Schwarzschild equations](schwarzschild-two-stream-equations.md), for the upward equation and sign convention only. Here the diffusivity factor is one, and the top source is defined by continuity.
- [Real powers of nonnegative numbers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers-of-a-nonnegative-real-number/restricting-the-real-power-to-nonnegative-bases.md)
- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md) and [continuous differentiability](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Phase line of a scalar autonomous equation](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions-of-autonomous-systems/phase-line-of-a-scalar-autonomous-equation.md) and [Lyapunov stability](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-stable.md)

## Proof depends on

- [Explicit solution of the nonscattering transfer equation](../radiative-transfer-without-scattering/explicit-form.md), in the upward path coordinate, and [integration of a derivative on an interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the finite column.
- [Exponential bound on a fixed power](../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/pow-le-nat-ceil-mul-exp.md), [comparison for improper integrals](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/improper-integral-comparison-test.md) and [the integral of a decaying exponential](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integral-of-a-decaying-exponential-on-a-half-line.md)
- [Local attraction in a scalar energy-balance model](../stability-of-nonlinear-climate-feedback/local-attraction-in-a-scalar-energy-balance-model.md), for the restoring sign of the net flux.
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) and [intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), for the two branches near a fold.

## Related topics

- [An interior maximum test for grey tropopause matching](an-interior-maximum-test-for-grey-tropopause-matching.md) varies the tropopause temperature rather than the surface temperature.

## Sources

- C. Goldblatt and A. J. Watson, [*The Runaway Greenhouse: implications for future climate change, geoengineering and planetary atmospheres*](https://arxiv.org/abs/1201.1593v1), arXiv:1201.1593v1 (2012), §2b–c, pp. 4–8, especially (2.2) (not read; unverified), and pp. 9–10, Figs. 5–6 (not read; unverified). This preprint is a guide to the terminology and the distinction between a turning point and an asymptote, not a proof of a ceiling.
- S. Nakajima, Y.-Y. Hayashi and Y. Abe, [*A Study on the “Runaway Greenhouse Effect” with a One-Dimensional Radiative-Convective Model*](https://journals.ametsoc.org/view/journals/atsc/49/23/1520-0469_1992_049_2256_asotge_2_0_co_2.xml), J. Atmos. Sci. 49 (1992), pp. 2256–2266 (not read; unverified).

The column calculation and the separate equilibrium test are derived here.
