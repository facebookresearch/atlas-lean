# Potential wells from period and mean-square position

Let a unit-mass particle satisfy $\ddot x=-V'(x)$. The spatial origin is known and is the bottom of a smooth single well, with $V(0)=0$. Specify the class on its swept interval by

$$V(X(u))=u^2,\qquad |u|<\sqrt{E_*},\qquad X(0)=0,\quad X\in C^\infty,\quad X'>0,$$

where $0<E_*<\infty$. The coordinate $u$ is signed, so $X(-\sqrt E),X(\sqrt E)$ are the two turning positions at energy $E$. This class has a nondegenerate minimum and no stationary point on either open branch. The observations for every $0<E<E_*$ are the full period $T(E)$ and the **time average of $x^2$** over a circuit, $M_2(E)$. This is not the variance about an unknown orbit mean.

Define $({\cal A}g)(E)=\int_0^E g(e)(E-e)^{-1/2}de$ and form

$$W=\frac{{\cal A}T}{\pi\sqrt2},\qquad K=\frac{{\cal A}(TM_2)}{\pi\sqrt2},\qquad Z=K/W-W^2/12.$$

Write $x_\pm(E)=X(\pm\sqrt E)$ for the turning positions. Then for every $0<E<E_*$

$$W(E)=x_+(E)-x_-(E),\qquad Z(E)=\Big(\frac{x_+(E)+x_-(E)}2\Big)^2 .$$

In signed-energy coordinates, with the odd half-width $d(u)=(X(u)-X(-u))/2$ and the even midpoint $c(u)=(X(u)+X(-u))/2$, this reads

$$d(u)=\operatorname{sgn}(u)W(u^2)/2,\qquad c(u)^2=Z(u^2),\qquad X(u)=d(u)+c(u).$$

Consequently two wells of the class, on the same interval $|u|<\sqrt{E_*}$, have the same records $T$ and $M_2$ on $(0,E_*)$ if and only if they have the same half-width $d$ and the same squared midpoint $c^2$. So the wells with the records of $X$ are exactly the $\widetilde X=d+\widetilde c$ with $\widetilde c$ smooth and even, $\widetilde c^{\,2}=c^2$ and $\widetilde X'>0$; they include the reflection $-X(-u)$.

## Depends on

- [Hamiltonian Vector Field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md): the motion is the flow of the Hamiltonian $p^2/2+V(x)$, whose energy is conserved along orbits.

## Proof depends on

- [Work of a conservative force equals the potential decrease](../../../Physics/classical-mechanics/particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md): conservation of energy along orbits.
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): on each open leg, from time to position and with $x=X(u)$.
- [Derivative of the inverse on the target](../../calculus-in-normed-spaces/local-inversion/derivative-of-the-inverse.md): the derivative of time as a function of position on an open leg.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the primitive $X^{j+1}/(j+1)$ of $X^jX'$.
- [For $h$ integrable on every window $[-\sqrt E,\sqrt E]$, the Abel operator sends $G(e)=\int_{-\sqrt e}^{\sqrt e}h(u)(e-u^2)^{-1/2}\,du$ to $\pi\int_{-\sqrt E}^{\sqrt E}h$](../../real-functions/integration/abel-transform-of-a-symmetric-window-integral.md): for the Abel transforms of the period and of $\oint x^2\,dt$.
- [Applying the Abel operator $\mathcal Ag(E)=\int_0^Eg(e)(E-e)^{-1/2}\,de$ twice gives $\pi\int_0^Eg$, so $\mathcal A$ is injective on continuous functions](../../real-functions/integration/abel-operator-applied-twice-integrates.md): injectivity of ${\cal A}$, for the converse direction.
- [Inverse function theorem](../../calculus-in-normed-spaces/inverse-function-theorem.md): in dimension one, for the smooth potential $(\widetilde X^{-1})^2$ of a reconstructed well.
- On a circuit of energy $E$ the velocity vanishes only at the turning positions, where $V'\ne0$, so the motion is monotone on each open leg with $|\dot x|=\sqrt{2(E-V(x))}$ (plain text).

## Expansion

- Formalize the recovery of the half-width and squared midpoint of a well from its period and mean-square position.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=328), University of Toronto APM346, PDF version dated 28 January 2026 (read 11 December 2026), §10.5.1, (10.5.5)–(10.5.7), printed p. 318, and Example 10.5.1, (10.5.12), printed p. 319, for the forward Hamilton equations, conservation law and kinetic-plus-potential energy.

The main result is derived here.
