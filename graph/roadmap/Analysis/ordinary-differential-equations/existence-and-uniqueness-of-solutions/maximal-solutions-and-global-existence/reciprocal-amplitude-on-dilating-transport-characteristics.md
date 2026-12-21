# Reciprocal amplitude on dilating transport characteristics

Consider the real semilinear transport equation $u_t+x u_x=-u^2$. On a characteristic $x=s e^t$, wherever a classical solution is nonzero its reciprocal satisfies

$$\frac{1}{u(se^t,t)}=t+F(s),$$

with an integration constant for each characteristic segment. Equivalently the local nonzero profiles are $u(x,t)=1/(t+F(xe^{-t}))$, with $F$ continuously differentiable and the denominator nonzero on the region considered. For constant initial data $u(x,0)=-1$ the solution is $u(x,t)=1/(t-1)$ on the time interval through zero, $t<1$. Its value diverges to $-\infty$ as $t\uparrow1$. The reciprocal representation concerns nonzero branches; it does not rule out the zero solution.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the classical solution is real $C^1$ on the open spacetime region under consideration, and $F$ is $C^1$ on its local interval of labels.

## Proof depends on

- [The exponential path solves the linear growth equation](exponential-growth-path/exp-growth-path-has-deriv-at.md): with growth rate one the spatial curve has velocity $x$ and initial label $s=xe^{-t}$.
- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): put $w(t)=u(se^t,t)$. The chain rule gives $w'=u_t+se^t u_x=-w^2$ on the characteristic. Where $w\ne0$, reciprocal differentiation gives $(1/w)'=-w'/w^2=1$.
- [Zero derivative within a closed interval gives a constant function](../../linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): $1/w-t$ is constant on each connected nonzero characteristic segment. Locally, choose a common time slice $t=\tau$; then $F(s)=1/u(se^\tau,\tau)-\tau$ is $C^1$ in $s$. For initial data $u(x,0)=-1$, taking $\tau=0$ gives $F(s)=-1$ for every label.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=41), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.5, Example 2.1.6, p. 31, following the semilinear characteristic reduction on p. 30. The nonzero qualification is needed for the reciprocal substitution in the printed solution.
- The [derivative of a nonvanishing reciprocal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L111-L114) is an input to the calculation, not a formalization of the PDE example.
