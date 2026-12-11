# Growing oscillatory densities with zero distributional limit

On $\mathbb R$, a Schwartz test is a smooth complex function $\varphi$ for which $\sup_x |x^k\varphi^{(j)}(x)|<\infty$ for every pair of nonnegative integers $k,j$. For $n=1,2,\ldots$, let $T_n$ act by the regular distribution of $x\mapsto n^3 e^{inx}$. Then $T_n\to0$ as tempered distributions: for every Schwartz test,

$$\lim_{n\to\infty} n^3\int_{\mathbb R}e^{inx}\varphi(x)\,dx=0.$$

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md): tempered distributions are continuous complex-linear functionals on the Schwartz test space with its derivative-and-weight seminorms.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): four differentiations of the exponential supply four powers of $n$.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): after four integrations by parts the absolute value is at most $n^{-1}\int |\varphi^{(4)}|$.

## Expansion

Attach the whole-line integrations by parts, with zero boundary terms and integrable fourth derivative by rapid decay, used in Example 11.20, p. 299.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=13), §11.4, Example 11.20, printed p. 299; (11.11), p. 298 (convergence by testing).
