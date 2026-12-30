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

- [The beta integral in terms of the gamma function](../../special-functions/gamma-function/gamma-beta-relation.md): the beta integral at $(1/2,1/2)$, which gives ${\cal A}^2h(E)=\pi\int_0^Eh$ and the Abel inversion of the period and time integrals.

## Expansion

A good expansion links:

- The Abel identity for time integrals over a circuit: ${\cal A}\big(\oint x^j\,dt\big)=\pi\sqrt2\,(x_+^{j+1}-x_-^{j+1})/(j+1)$ for $j=0,2$.
- Injectivity of ${\cal A}$ on continuous functions on $[0,E_*)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=328), University of Toronto APM346, PDF version dated 28 January 2026 (read 11 December 2026), §10.5.1, (10.5.5)–(10.5.7), printed p. 318, and Example 10.5.1, (10.5.12), printed p. 319, for the forward Hamilton equations, conservation law and kinetic-plus-potential energy.

The main result is derived here.
