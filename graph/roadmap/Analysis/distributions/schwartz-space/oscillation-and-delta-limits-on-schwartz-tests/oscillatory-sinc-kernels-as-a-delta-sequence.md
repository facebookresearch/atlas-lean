# Oscillatory sinc kernels as a delta sequence

On $\mathbb R$, a Schwartz test is a smooth complex function $\varphi$ for which $\sup_x |x^k\varphi^{(j)}(x)|<\infty$ for every pair of nonnegative integers $k,j$. For $n\ge1$, define $s_n(x)=\sin(nx)/(\pi x)$ at $x\ne0$, with the continuous value $n/\pi$ at zero. The associated regular tempered distributions converge to evaluation at the origin:

$$\lim_{n\to\infty}\int_{\mathbb R}s_n(x)\varphi(x)\,dx=\varphi(0)\qquad(\varphi\text{ a Schwartz test}).$$

## Depends on

- [Delta distribution](../../tempered-distributions/definitions-and-examples/delta-distribution.md)
- [Regular tempered distributions of polynomially weighted integrable functions](../../tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Tempered distribution](../../tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Schwartz functions and their seminorm topology](../../tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md): tempered distributions are continuous complex-linear functionals on the Schwartz test space with its derivative-and-weight seminorms.
- [Weak-star topology on the continuous dual](../../../../Topology/topological-modules/weak-star-topology.md): convergence here means convergence of the complex pairings on each fixed test, not convergence in a dual norm.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Sine integral](../../../special-functions/elementary-transcendental-functions/exponential-logarithmic-and-sine-integrals/sine-integral/sine-integral.md): $s_n(x)=(n/\pi)\operatorname{sinc}(nx)$.

## Proof depends on

- [The Dirichlet integral](../../../special-functions/elementary-transcendental-functions/exponential-logarithmic-and-sine-integrals/sine-integral/tendsto-sine-integral-at-top.md): the constant-test-value part of the integral over $[-1,1]$ tends to $\varphi(0)$ after rescaling.
- [Conditional convergence of the Dirichlet integral on $(1, \infty)$](../../../real-functions/integration/improper-integrals/dirichlet-integral-conditionally-converg.md): the untested sinc kernel is not absolutely integrable at infinity, so the proof keeps the test in the tail.
- [Smoothness of fixed-interval integrals](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-fixed-interval-integrals.md): the quotient $(\varphi(x)-\varphi(0))/x$ extends smoothly through zero as $\int_0^1\varphi'(sx)\,ds$. Thus it and its first derivative are bounded on $[-1,1]$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate by parts using $-\cos(nx)/n$ as a primitive of $\sin(nx)$. On $[-1,1]$ use the extended quotient after subtracting the constant test value. On each exterior half-line use $\varphi(x)/x$: its derivative is integrable, its endpoint value at infinity vanishes, and the finite endpoint contributes only $O(1/n)$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=14), §11.4, Proposition 11.22, (11.15)–(11.17) and proof, printed pp. 300–301.
