# Existence of an encircling periodic orbit

Consider $x'=y-f(x)$, $y'=-x$ with the inner and outer sign conditions and odd $f$. There is at least one nonconstant periodic orbit encircling $(0,0)$: the origin lies in the bounded component of the complement of its image. This conclusion does not require $f$ to be increasing beyond its first positive zero.

## Depends on

- [Inner and outer sign conditions](inner-and-outer-sign-conditions.md)
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)

## Proof depends on

- [Energy change in a half-return](energy-change-in-a-half-return.md)
- [Smooth dependence on initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md): for the $C^1$ field the local flow is jointly $C^1$ in time and initial height near the reference crossing, as required by the implicit function theorem.
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): at the crossing of the vertical axis, $x^{\prime}=P(h)\ne0$, so the equation for the hitting time is transverse.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): apply to $-\Delta$, negative at the smaller height and positive at the larger one, to obtain a zero of $\Delta$.

## Expansion

Attach the large-height comparison (7.29)–(7.31), including the backward hit of the positive vertical axis from a hypothetical outer graph contact with $x>\beta$ in the finite-limiting-height case and the estimate $\Delta_2\to-\infty$ left to the reader there (§7.2, pp. 218–219).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=230), author’s preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, conditions (i)–(iii), p. 216, and Theorem 7.8, first assertion, p. 219. The comparison uses (7.28)–(7.31), pp. 218–219; in the case of a finite limiting height at the second crossing of $x=\beta$, verification of the middle integral's divergence to $-\infty$ is posed as an exercise in the text on p. 219. For smooth dependence and the transverse hitting-time argument used to justify continuity, see §6.2, Theorem 6.1, p. 189, and §6.4, Lemma 6.9, p. 197.
