# Laplace transform of a causal second derivative

Let $g:[0,\infty)\to\mathbb R$ be $C^2$ with $g(0)=0$. Take derivatives at zero from the right. Suppose that $g,g',g''$ are bounded in absolute value by $M e^{at}$ for some $M>0$ and $a\in\mathbb R$. Write $h$ for the extension of $g$ by zero to negative times.

The distributional second derivative of $h$ consists of the ordinary second derivative on positive times and a possible point mass.

$$
D^2h=\mathbf 1_{(0,\infty)}g''+g'(0^+)\delta_0.
$$

For real $s>a$, put $H(s)=\int_0^\infty e^{-st}g(t)\,dt$. Counting the entire mass at zero gives

$$
\mathcal L(D^2h)(s)
=\int_0^\infty e^{-st}g''(t)\,dt+g'(0^+)
=s^2H(s).
$$

## Idea

The two branches of $h$ meet at zero. The first derivative can jump there. The size of this jump is the coefficient of the impulse in the second derivative. In the one-sided derivative rule the initial values are $h(0^-)=h'(0^-)=0$.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) gives the regularity on the closed half-line.
- [Action of a differential operator on distributions](../../../distributions/distributional-derivatives/action-of-a-differential-operator-on-distributions.md) gives the meaning of $D^2h$ across zero.
- [Integral against a scalar point mass](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md) gives the action of $\delta_0$.
- [Laplace transform with a given value](../../../harmonic-analysis/integral-transforms/laplace-transform/has-laplace.md) applies to the ordinary functions in the two integrals.

## Proof depends on

- [Laplace transform of a derivative](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md) applies successively to $g$ and $g'$ on the half-line. The right derivative term cancels the transform of the point mass.

## Sources

- MIT OpenCourseWare, [*Table Entries: Derivative Rules*](https://ocw.mit.edu/courses/18-03sc-differential-equations-fall-2011/22aba4126352ce0f76930d858d8dffa5_MIT18_03SCF11_s29_1text.pdf), 18.03SC, Fall 2011, §1, (1)–(2), for the generalized derivative rule with initial values taken on the left.
- Haynes Miller, [*The Laplace transform and generalized functions*](https://ocw.mit.edu/courses/18-03-differential-equations-spring-2010/916ffb3f993faa81d4f51fddd18ef591_MIT18_03S10_chapter_21.pdf), MIT 18.03, Spring 2010, §§21.3–21.4, for the transform of a point mass at zero and the jump term in a derivative.
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.2.1, Table 6.2, p. 300, for the ordinary second derivative, and §6.4.2, Remark 6.4.1, p. 315, for differentiation across a jump.
