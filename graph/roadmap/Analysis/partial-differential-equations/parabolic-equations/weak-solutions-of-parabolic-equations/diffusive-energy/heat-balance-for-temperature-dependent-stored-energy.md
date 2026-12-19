# Heat balance for temperature-dependent stored energy

Let $T(x,t)$ be a classical temperature field on an open region of $\mathbb R^3$, with continuous first time and second spatial derivatives. Let $Q(T)$ be the heat energy per unit volume and $k(T)$ the scalar conductivity, both continuously differentiable on the temperature range. Suppose the heat flux is $-k(T)\nabla T$, with no sources or sinks: the rate of change of the stored energy in every smooth volume compactly contained in the region equals the net inward heat flux. Then

$$\partial_t Q(T)=\nabla\!\cdot\!\big(k(T)\nabla T\big),\qquad c(T)\,T_t=\nabla\!\cdot\!\big(k(T)\nabla T\big),\quad c(T)=Q'(T).$$

Here $c$ is heat capacity per unit volume. For constant $c$ and $k$ this becomes $cT_t=k\Delta T$. The temperature form uses differentiability of $Q$; it does not apply across a jump in stored energy at a phase transition.

## Depends on

- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): the local heat flux uses the spatial gradient of temperature.
- [Divergence of a vector field](../../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md): net outward flux per unit volume is measured by the spatial divergence.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): take the time derivative of the stored-energy integral on a fixed compact volume. Continuity gives a uniform bound on the derivative over a small closed time interval.
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): apply the divergence theorem to the flux with the outward normal and use the negative sign for inward flow. The continuous residual integrates to zero on every interior ball, so it vanishes at every point.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the real scalar chain rule at each fixed spatial point gives the time derivative of the stored energy as heat capacity times the time derivative of temperature.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.5, (1.4.10)–(1.4.12), pp. 18–19. The example uses the volume-and-flux argument of Example 1.4.4; the paragraph following (1.4.12) distinguishes temperature-dependent coefficients and a jump of stored energy at a phase transition.
