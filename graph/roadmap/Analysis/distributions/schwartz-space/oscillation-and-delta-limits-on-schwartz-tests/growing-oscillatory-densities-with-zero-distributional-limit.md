# Growing oscillatory densities with zero distributional limit

On $\mathbb R$, a Schwartz test is a smooth complex function $\varphi$ for which $\sup_x |x^k\varphi^{(j)}(x)|<\infty$ for every pair of nonnegative integers $k,j$. For $n=1,2,\ldots$, let $T_n$ act by the regular distribution of $x\mapsto n^3 e^{inx}$. Then $T_n\to0$ as tempered distributions: for every Schwartz test,

$$\lim_{n\to\infty} n^3\int_{\mathbb R}e^{inx}\varphi(x)\,dx=0.$$

## Depends on

- [Regular tempered distributions of polynomially weighted integrable functions](../../tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Tempered distribution](../../tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Schwartz functions and their seminorm topology](../../tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md): tempered distributions are continuous complex-linear functionals on the Schwartz test space with its derivative-and-weight seminorms.
- [Weak-star topology on the continuous dual](../../../../Topology/topological-modules/weak-star-topology.md): convergence here means convergence of the complex pairings on each fixed test, not convergence in a dual norm.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): four differentiations of the exponential supply four powers of $n$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the derivative of $e^{inx}\varphi^{(j)}(x)$ on $[-R,R]$ for $j=0,1,2,3$. The endpoint products vanish as $R\to\infty$, and each test derivative through order four is integrable, by the weight-two Schwartz bounds outside $[-1,1]$ and continuity inside.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): after four integrations by parts the absolute value is at most $n^{-1}\int |\varphi^{(4)}|$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=13), §11.4, Example 11.20, printed p. 299; (11.11), p. 298 (convergence by testing). For the whole-line product rule, see pinned Mathlib [MeasureTheory.integral_mul_deriv_eq_deriv_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean#L1376 "MeasureTheory.integral_mul_deriv_eq_deriv_mul").
