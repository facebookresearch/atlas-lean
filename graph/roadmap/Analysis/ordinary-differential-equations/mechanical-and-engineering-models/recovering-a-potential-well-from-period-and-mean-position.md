# Recovering a potential well from period and mean position

Consider the unit-mass equation $\ddot x=-V'(x)$ in a single well, with energy $\dot x^2/2+V(x)$ measured from its bottom. Fix $0<E_*<\infty$. The class of wells used here is defined by

$$V(X(u))=u^2,\qquad -\sqrt{E_*}<u<\sqrt{E_*},$$

where $X$ is a real $C^2$ diffeomorphism onto an open interval with $X'>0$. Thus $u$ is the **signed** square root of energy in the potential alone, and the bottom is $X(0)$, not necessarily the origin. For each orbit of energy $0<E<E_*$ observe its period $T(E)$, the time of one return to the same phase point, and its time-averaged position $M(E)$ in a fixed spatial coordinate. Write $J(E)=T(E)M(E)$, and define

$$({\cal A}g)(E)=\int_0^E\frac{g(e)}{\sqrt{E-e}}\,de,\qquad W=\frac{{\cal A}T}{\pi\sqrt2},\qquad H=\frac{{\cal A}J}{\pi\sqrt2}.$$

Then the right and left turning positions at energy $E$ are, respectively,

$$x_+(E)=\frac{H(E)}{W(E)}+\frac{W(E)}2,\qquad x_-(E)=\frac{H(E)}{W(E)}-\frac{W(E)}2.$$

They determine the potential on its swept interval. The quotient is the **midpoint of the turning positions**, not in general the observed time average. Period alone determines only the width. Two admissible coordinates $X,\widetilde X$ have identical periods exactly when $\widetilde X-X$ is even: both turning positions undergo the same energy-dependent translation, subject only to the stated diffeomorphism condition.

**Exact data range.** Regard the records as continuous on $[0,E_*)$ using their limits at the bottom. Given continuous $T>0,M$, compute $W,H$ from them, so $W(E)>0$ for $E>0$. Form the candidate $X(u)=H(u^2)/W(u^2)+\operatorname{sgn}(u)W(u^2)/2$ for $u\ne0$. The pair is realizable exactly when this function extends across zero to a $C^2$ function on the full signed interval with strictly positive derivative everywhere. No data outside the given energy range or arbitrary choice of spatial origin is required. For admissible data the bottom position is $M(0)$.

On a closed range $0\le E\le E_0<E_*$, compare two admissible wells for which both signed coordinates have derivative at least $m>0$ and the absolute values of both turning midpoints are at most $B$. Set $\delta_T=\|T-\widetilde T\|_\infty$, $\delta_J=\|TM-\widetilde T\widetilde M\|_\infty$ there. Their two turning branches obey

$$\max_\pm\|x_\pm-\widetilde x_\pm\|_\infty\le \frac{\delta_J+B\delta_T}{\pi\sqrt2\,m}+\frac{\sqrt{E_0}}{\pi\sqrt2}\,\delta_T.$$

This stability does **not** extend to the force: even smooth wells with the very same period and uniformly convergent mean-position records can have forces bounded apart at a fixed interior position.

## Depends on

- [Hamiltonian Vector Field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)
- [Diffeomorphism of class C^n](../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md)
- [Is Periodic Orbit](../stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)

## Proof depends on

- [Work of a conservative force equals the potential decrease](../../../Physics/classical-mechanics/particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md): conservation of energy along orbits.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity of the records down to the bottom.
- [The beta integral in terms of the gamma function](../../special-functions/gamma-function/gamma-beta-relation.md): the kernel constant $\pi$ in the inversion of ${\cal A}$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): the formula for ${\cal A}$ applied twice.

## Expansion

A good expansion links:

- Uniqueness of solutions of an ordinary differential equation with a locally Lipschitz vector field.
- [Inverse function theorem](../../calculus-in-normed-spaces/inverse-function-theorem.md), in dimension one, for the regularity of $X^{-1}$ and of $V'$.
- Inversion of the Abel operator: ${\cal A}({\cal A}g)(E)=\pi\int_0^E g(e)\,de$ for $g$ Lebesgue integrable on $(0,E)$.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), to recover the width and $h$ from their derivatives and the records from their Abel transforms.
- Integration by parts on a compact interval, for the force counterexample.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=328), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.1, (10.5.5)–(10.5.7), printed p. 318, and Example 10.5.1, (10.5.12), printed p. 319, for Hamilton’s equations and the kinetic-plus-potential form of the Hamiltonian. The main result is derived here.
