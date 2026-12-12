# Unit improper mass for a self-similar solution of the free Schrödinger equation

Let $k>0$ and $t>0$. A self-similar solution of $u_t=ik\,u_{xx}$ on the real line with spatial integral one is

$$
 u(x,t)=t^{-1/2}F(x/\sqrt t),\qquad F(\xi)=\frac{e^{-i\pi/4}}{\sqrt{4\pi k}}\exp\!\left(\frac{i\xi^2}{4k}\right).
$$

Here integral one means $\lim_{A,B\to+\infty}\int_{-A}^B u(x,t)\,dx=1$ with $A$ and $B$ independent. The modulus is constant in $x$, so the integral is **not** an absolutely convergent Lebesgue integral. Gaussian damping gives the same normalization: $\lim_{\varepsilon\downarrow0}\int_{\mathbb R} e^{-\varepsilon x^2}u(x,t)\,dx=1$.

## Depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../../harmonic-analysis/dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md): the free equation has a purely imaginary diffusion coefficient. Here $d=1$, the time is positive and its scale is $kt$.
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md): the improper mass takes the limits of finite-interval integrals on each half-line; symmetric cancellation at infinity is not being used.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for $u=t^{-1/2}F(\xi)$ with $\xi=x/\sqrt t$, the equation is $ikF^{\prime\prime}=-(F+\xi F^\prime)/2$. Choosing $ikF^\prime+\xi F/2=0$ gives $F=C\exp(i\xi^2/(4k))$, so the sign in the phase is positive. The substitution $x=\sqrt t\,\xi$ leaves the improper mass unchanged whenever the two tails exist.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): put $a=1/(4kt)$ and $b_\varepsilon=\varepsilon-ia$. For $B>A>0$, integrate $e^{-b_\varepsilon x^2}=-(2b_\varepsilon x)^{-1}(e^{-b_\varepsilon x^2})^\prime$ by parts. The two boundary terms and the integral of $1/(2|b_\varepsilon|x^2)$ give a bound $1/(aA)$ for the modulus of the tail integral, uniform for $\varepsilon\ge0$. Evenness gives the same bound on the left. Each undamped improper tail therefore exists, and convergence on a fixed compact interval shows that its integral over the line agrees with the limit of the damped integrals.
- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md): for $\varepsilon>0$ the Gaussian formula at frequency zero gives $\int e^{-b_\varepsilon x^2}\,dx=\sqrt\pi/\sqrt{b_\varepsilon}$ with the principal root. As $\varepsilon\downarrow0$ the denominator tends to $\sqrt a\,e^{-i\pi/4}$. Thus the undamped quadratic exponential has improper integral $\sqrt{4\pi kt}\,e^{i\pi/4}$ and precisely the displayed constant normalizes it. Its constant nonzero absolute value excludes Lebesgue integrability.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=135), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 3, Problem 12, printed p. 125. Finding a self-similar solution with unit spatial integral is posed as an exercise in Problem 12. Appendix 3.C, (3.C.1)–(3.C.4), pp. 118–119, specifies the kernel and square-root branch; the proof verifies the conditional interpretation of the requested integral.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=200), AMS Graduate Studies in Mathematics 157 (2014), §7.1, Lemma 7.3, (7.8), printed pp. 188–189, for Gaussian integration at complex parameters of positive real part.
