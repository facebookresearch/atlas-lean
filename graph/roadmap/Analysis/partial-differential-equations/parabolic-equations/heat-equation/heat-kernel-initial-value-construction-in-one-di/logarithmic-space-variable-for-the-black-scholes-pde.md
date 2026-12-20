# Logarithmic space variable for the Black–Scholes PDE

Fix constants $\sigma>0$, $r\in\mathbb R$ and a terminal time $T$. Put $D=\sigma^2/2$. Suppose $V(t,S)$ is once continuously differentiable in $t$ and twice continuously differentiable in $S$ for $t<T$, $S>0$, and has terminal trace $K(S)$. Under the change of spatial variable $x=\log S$, write $v(t,x)=V(t,e^x)$. Then the terminal equation

$$V_t+DS^2V_{SS}+rS V_S-rV=0$$

is equivalent to the constant-coefficient equation on the whole line

$$v_t+Dv_{xx}+(r-D)v_x-rv=0,\qquad v(T,x)=K(e^x).$$

In particular the coefficient of $v_x$ is not just $r$: the second-order term also contributes a first derivative in logarithmic coordinates. An exponential change of dependent variable then removes the first-order and zeroth-order terms, reducing the terminal problem to a heat equation run in reverse time.

## Depends on

- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): positive spatial coordinates correspond bijectively to the whole real line.
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): spatial differentiations hold the original time fixed, including when converting the second derivative.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): at $S=e^x$, differentiate the composition twice: $v_x=SV_S$ and $v_{xx}=SV_S+S^2V_{SS}$. Time and terminal evaluation commute with this fixed spatial reparametrization.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): for nonzero $D$, complete the square in the spatial derivative. Multiplication by a spatial exponential shifts that derivative by a constant; a time exponential cancels the remaining scalar term.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=129), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 3.D, terminal problem (3.D.1)–(3.D.2) and the logarithm and completed-square calculation, printed p. 119; the exponential substitution and reverse-time heat problem (3.D.3)–(3.D.4), p. 120. No solution formula for a payoff is asserted here; that further calculation is posed in Exercise 3.D.1.
