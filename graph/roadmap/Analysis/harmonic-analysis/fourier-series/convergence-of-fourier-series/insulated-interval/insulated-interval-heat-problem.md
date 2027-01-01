# Heat problem on an interval with insulated ends

Let $L>0$ be the length of a wire, $\kappa>0$ its constant thermal diffusivity, and $f$ its initial temperature profile. With insulation along the wire and at both ends, the initial-boundary value problem for the temperature $u(x,t)$ is

$$
\begin{aligned}
u_t(x,t)&=\kappa u_{xx}(x,t) &&(0<x<L,\ t>0),\\
u_x(0,t)&=u_x(L,t)=0 &&(t>0),\\
u(x,0)&=f(x) &&(0<x<L).
\end{aligned}
$$

Here $x$ is position and $t$ is time. The insulation conditions prescribe the spatial derivatives from within the wire, not the endpoint temperatures. A solution is moreover required to be differentiable in $(x,t)$ together with $u_x$ on $0<x<L$, $t>0$, and to be continuous at each initial point $(x,0)$ with $0<x<L$ as a function on $[0,L]\times[0,\infty)$, so that it attains the initial profile.

## Expansion

Statement prerequisites:

- [Partial derivative on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md): one time derivative and two successive spatial derivatives in the interior.
- [Sealed-end boundary conditions](../../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/sealed-ends.md): zero spatial slope at each end.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.6.1, pp. 232–233 (wire, diffusivity, domain, insulation and initial data); §4.6.3, p. 238 (insulated-end problem).
