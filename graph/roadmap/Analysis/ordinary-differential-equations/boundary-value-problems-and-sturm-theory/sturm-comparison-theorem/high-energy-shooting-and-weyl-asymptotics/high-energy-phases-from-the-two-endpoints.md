# High-energy phase estimates for left and right shooting

Consider the regular real equation $-(pu^{\prime})^{\prime}+qu=\lambda ru$ on a finite interval $[a,b]$, where $p\in C^1$, $q,r$ are continuous, $p,r>0$, and **the product $pr$ is $C^1$**. Fix separated boundary lines $\cos\eta\,u-\sin\eta\,pu^{\prime}=0$ at the left and right ends, with angles $\alpha\in[0,\pi)$ and $\beta\in(0,\pi]$, respectively. Let $\theta_a$ be the continuous ordinary phase shot from $\theta_a(\lambda,a)=\alpha$, and $\theta_b$ the phase shot back from $\theta_b(\lambda,b)=\beta-\pi$ for the right boundary line. With positive radius this right-shot angle corresponds to an endpoint state in the direction $(-\sin\beta,-\cos\beta)$. For $a\le x\le b$ the high-energy estimates are

$$\theta_a(\lambda,x)=\sqrt\lambda\int_a^x\sqrt{r(t)/p(t)}\,dt+O(1),\qquad \theta_b(\lambda,x)=-\sqrt\lambda\int_x^b\sqrt{r(t)/p(t)}\,dt+O(1)$$

as real $\lambda\to+\infty$. The bounded error is an error in the lifted phase, not a statement that the phase modulo a half-turn converges.

## Depends on

- [Left-normalized Prüfer shooting phase](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/left-normalized-shooting-phase.md)
- [Prüfer coordinates of a nonzero solution](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Modified Prüfer coordinates for a positive scale function](modified-prufer-coordinates.md): the modified high-energy phase.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): for positive $\lambda$ choose $h=\sqrt{\lambda pr}$. Put $X=\sqrt h\,u$ and $Y=pu^{\prime}/\sqrt h$. The sine-first angle is a local argument of $Y+iX$; after a fixed rotation to avoid the logarithm cut, its derivative is the imaginary part of $(Y'+iX')/(Y+iX)$. From the differential equation, $X^{\prime}=h^{\prime}X/(2h)+(h/p)Y$ and $Y^{\prime}=((q-\lambda r)/h)X-h^{\prime}Y/(2h)$. Thus $(YX^{\prime}-XY^{\prime})/(X^2+Y^2)$, the modified phase derivative, has leading term $\sqrt{\lambda}\sqrt{r/p}$; the remaining terms are $-(q/h)\sin^2\widetilde\theta$ and $(h^{\prime}/(2h))\sin(2\widetilde\theta)$.
- [A continuous function attains its minimum on a nonempty compact set](../../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md) and [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the positive product $pr$ has a positive minimum. The continuous $|q|$ and $|(pr)^{\prime}|$ have finite maxima. Thus the remainder in the scaled phase derivative stays bounded for $\lambda\ge1$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate from the endpoint with its fixed boundary line. Reversing the direction of integration gives the minus sign for the right shot.
- [Positive rescaling keeps the lifted Prüfer angles in the same quarter-turn](quarter-turn-control-of-the-phase.md): at the starting endpoint the modified phase has bounded difference from the prescribed phase, and the same quarter-turn bound recovers the ordinary phase at the evaluation point.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=184), AMS GSM 140, §5.5, Lemma 5.24 and (5.107), p. 173, state the estimates for both shooting directions; the book works out the left shot. The calculation here uses $h'/(2h)$ from (5.106), hence $(pr)'/(4pr)$ for $h=\sqrt{\lambda pr}$, not the coefficient printed in the subsequent proof display. For the right endpoint use (5.89), p. 168, as a lift of the boundary line. Pinned Mathlib supplies the [derivative of the square root at a nonzero argument](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Sqrt.lean#L68) and the [absolute bound on real sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L676).
