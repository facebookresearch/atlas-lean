# Recovering a potential well from period and mean position

Consider the unit-mass equation $\ddot x=-V'(x)$ in a single well, with energy measured from its bottom. Fix $0<E_*<\infty$. The class of wells used here is defined by

$$V(X(u))=u^2,\qquad -\sqrt{E_*}<u<\sqrt{E_*},$$

where $X$ is a real $C^2$ diffeomorphism onto an open interval with $X'>0$. Thus $u$ is the **signed** square root of energy in the potential alone, and the bottom is $X(0)$, not necessarily the origin. For each orbit of energy $0<E<E_*$ observe its period $T(E)$ and its time-averaged position $M(E)$ in a fixed spatial coordinate. Write $J(E)=T(E)M(E)$, and define

$$({\cal A}g)(E)=\int_0^E\frac{g(e)}{\sqrt{E-e}}\,de,\qquad W=\frac{{\cal A}T}{\pi\sqrt2},\qquad H=\frac{{\cal A}J}{\pi\sqrt2}.$$

Then the right and left turning positions at energy $E$ are, respectively,

$$x_+(E)=\frac{H(E)}{W(E)}+\frac{W(E)}2,\qquad x_-(E)=\frac{H(E)}{W(E)}-\frac{W(E)}2.$$

They determine the potential on its swept interval. The quotient is the **midpoint of the turning positions**, not in general the observed time average. Period alone determines only the width. Two admissible coordinates $X,\widetilde X$ have identical periods exactly when $\widetilde X-X$ is even: both turning positions undergo the same energy-dependent translation, subject only to the stated diffeomorphism condition.

**Exact data range.** Regard the records as continuous on $[0,E_*)$ using their limits at the bottom. Given continuous $T>0,M$, compute $W,H$ from them, so $W(E)>0$ for $E>0$. Form the candidate $X(u)=H(u^2)/W(u^2)+\operatorname{sgn}(u)W(u^2)/2$ for $u\ne0$. The pair is realizable exactly when this function extends across zero to a $C^2$ function on the full signed interval with strictly positive derivative everywhere. No data outside the given energy range or arbitrary choice of spatial origin is required. For admissible data the bottom position is $M(0)$.

On a closed range $0\le E\le E_0<E_*$, compare two admissible wells for which both signed coordinates have derivative at least $m>0$ and the absolute values of both turning midpoints are at most $B$. Set $\delta_T=\|T-\widetilde T\|_\infty$, $\delta_J=\|TM-\widetilde T\widetilde M\|_\infty$ there. Their two turning branches obey

$$\max_\pm\|x_\pm-\widetilde x_\pm\|_\infty\le \frac{\delta_J+B\delta_T}{\pi\sqrt2\,m}+\frac{\sqrt{E_0}}{\pi\sqrt2}\,\delta_T.$$

This stability does **not** extend to the force: even smooth wells with the very same period and uniformly convergent mean-position records can have forces bounded apart at a fixed interior position.

## Depends on

- [Hamiltonian Vector Field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md): the phase variables are position and unit-mass momentum, with Hamiltonian $\mathcal H(x,p)=p^2/2+V(x)$. Hamilton's equations are $\dot x=p$ and $\dot p=-V'(x)$. Our period is one return to the same phase point, not the time of one traverse of the well.

## Proof depends on

- [Work of a conservative force equals the potential decrease](../../../Physics/classical-mechanics/particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md): energy is constant: differentiating $p^2/2+V(x)$ along the orbit gives zero. At energy $E$, a traverse with positive velocity has $dt=dx/\sqrt{2(E-V(x))}$ between $x_-=X(-\sqrt E)$ and $x_+=X(\sqrt E)$, and the reverse traverse contributes the same integral to time and to time-weighted position. The turning points are simple since $V'(X(u))=2u/X'(u)$. The endpoint square-root singularities in time are integrable, and the nonzero acceleration points back into the allowed interval at each endpoint; hence the two traverses give the periodic orbit. Equivalently set $u=\sqrt E\sin\theta$, $p=\sqrt{2E}\cos\theta$. The positive time element $dt=X'(\sqrt E\sin\theta)d\theta/\sqrt2$ parametrizes the full orbit smoothly, including the turning points.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the phase parametrization shows $T,J$ are continuous through $E=0$ by bounded convergence on each compact energy range. Their limits are $\sqrt2\pi X'(0)$ and $X(0)\sqrt2\pi X'(0)$ respectively. Let $w=x_+-x_-$, $h=(x_+^2-x_-^2)/2$. Splitting the traverse at the bottom and substituting $e=V(x)$ on each branch gives

$$T=\sqrt2\,{\cal A}w',\qquad J=\sqrt2\,{\cal A}h'.$$

The minus sign from the inverse left branch is included in each difference. Both primitives vanish at zero, and their derivatives are locally integrable up to zero: they are bounded in magnitude by a constant times $e^{-1/2}$ on each compact energy range.
- [The beta integral in terms of the gamma function](../../special-functions/gamma-function/gamma-beta-relation.md): the only kernel constant needed for inversion is $\int_v^E ((s-v)(E-s))^{-1/2}ds=\pi$, for $0\le v<E$: put $s=v+(E-v)\sin^2\theta$ with $0\le\theta\le\pi/2$. This is the beta integral at parameters $1/2,1/2$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): swapping the integrations gives ${\cal A}^2g(E)=\pi\int_0^E g(v)dv$. The interchange is justified even for signed $g$ by applying the kernel identity first to $|g|$, which gives $\pi\int_0^E|g|$. Thus $W=w$, $H=h$. Since $h=w(x_++x_-)/2$, both reconstruction formulas follow, and $X(\pm\sqrt E)=x_\pm(E)$ gives $V$ by inversion. The equivalence for equal periods follows in both directions: equal $T$ fixes $w$, whereas equal widths give equal periods by the forward formula. Equality of widths is exactly the even-difference condition on $X$.

For the range assertion necessity follows from the reconstruction for every actual well. Conversely, if the candidate extends as required, invert it to define $V(X(u))=u^2$ and compute the resulting records $T_1,J_1$. Its turning branches have width $W$ and half-difference of squared positions $H$. Therefore ${\cal A}T_1={\cal A}T$ and ${\cal A}J_1={\cal A}J$. The double-integral identity proves injectivity on continuous functions (their primitives agree, hence so do their derivatives). This gives $T_1=T$ and $M_1=J_1/T_1=M$, including their limits at zero.

For stability use $|{\cal A}g(E)|\le2\sqrt E\|g\|_\infty$. The width is at least $2m\sqrt E$ since it is the integral of $X'$ on $[-\sqrt E,\sqrt E]$. With $C=H/W$, $\widetilde C=\widetilde H/\widetilde W$, the identity $W(C-\widetilde C)=H-\widetilde H-\widetilde C(W-\widetilde W)$ gives the first term of the bound. The width difference divided by two gives the second. Continuity extends the estimate to $E=0$. If errors are specified in $M$ instead of $J$, use $\delta_J\le\|T\|_\infty\|M-\widetilde M\|_\infty+\|\widetilde M\|_\infty\delta_T$.

For the force counterexample fix $0<c<E_0<E_*$, and a smooth real cutoff $\psi$ compactly supported inside $(0,E_0)$ equal to one near $c$. Compare $X_0(u)=u$ with

$$X_n(u)=u+\frac{\eta}{n}\psi(u^2)\sin(n(u^2-c)),\qquad n=1,2,\ldots.$$

Choose fixed $\eta>0$ so small that $2\eta\sqrt{E_0}(\|\psi\|_\infty+\|\psi'\|_\infty)<1/2$. All derivatives $X_n'$ are then at least $1/2$, and the even displacement preserves every period. The base period is the constant $\sqrt2\pi$. At $u=\sqrt c$ each position is the same $x=\sqrt c$ while $X_n'(\sqrt c)=1+2\eta\sqrt c$. The forces there equal $-2\sqrt c/(1+2\eta\sqrt c)$, distinct from $-2\sqrt c$ for the base well, independently of $n$.

To check the effect on the recorded mean, the half-difference of squared turning points changes by $(\eta/n)g(e)\sin(n(e-c))$, where $g(e)=2\sqrt e\,\psi(e)$ is smooth and supported away from both endpoints. The differentiated term involving $g'/n$ contributes $O(n^{-1})$ to $J_n-J_0$ uniformly on $[0,E_0]$. The other term is an Abel integral of $g(e)\cos(n(e-c))$. Its last interval of length at most $1/n$ contributes at most $2\|g\|_\infty/\sqrt n$. If $E>1/n$, on $[0,E-1/n]$ integrate by parts against the exponential: the upper boundary term is at most $\|g\|_\infty/\sqrt n$, the lower vanishes, and the terms from differentiating $g$ and $(E-e)^{-1/2}$ are bounded by $2\sqrt{E_0}\|g'\|_\infty/n$ and $\|g\|_\infty/\sqrt n$, respectively. Taking real parts proves a uniform $O(n^{-1/2})$ bound, with constants depending only on $\psi,\eta,E_0$. Division by the common constant period gives uniform convergence of the observed means, despite the fixed force discrepancy.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=328), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.1, (10.5.5)–(10.5.7), printed p. 318, and Example 10.5.1, (10.5.12), printed p. 319, for Hamilton’s equations, conservation of the autonomous Hamiltonian and the kinetic-plus-potential form. The orbit integral reconstructions, exact range and shear classification, branch stability estimate and force counterexample are deductions here.
