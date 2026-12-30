# Quadratic expansion of the centred exponent for generalised quasi-powers

Let $X_n$ be nonnegative integer-valued random variables. Suppose that for each $n$ the probability generating series

$$p_n(u)=\sum_{k\ge 0}\mathbb P(X_n=k)u^k$$

converges on a fixed open neighbourhood $U$ of $1$ in $\mathbb C$. Let $h_n$ be holomorphic on $U$ and suppose that $p_n(u)e^{-h_n(u)}\to 1$ uniformly on $U$. Assume that $a_n=h_n'(1)$ and $v_n=h_n'(1)+h_n''(1)$ are real and that $v_n\to+\infty$. For all sufficiently large $n$ let $s_n=\sqrt{v_n}>0$. Suppose that

$$\frac{1}{s_n^3}\sup_{u\in U}|h_n^{(3)}(u)|\longrightarrow 0.$$

Then for each $R>0$, the points $e^{z/s_n}$ with $z\in\mathbb C$ and $|z|\le R$ belong to $U$ for all sufficiently large $n$, and

$$\sup_{|z|\le R}\left|h_n(e^{z/s_n})-h_n(1)-\frac{a_n z}{s_n}-\frac{z^2}{2}\right|\longrightarrow 0.$$

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Holomorphic function](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Cauchy–Schwarz inequality for random variables](../../../../../Probability/moments/variances-and-covariances/covariance-of-random-variables/cauchy-schwarz.md)
- [Modulus of the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Holomorphic functions are infinitely differentiable](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Taylor series of a holomorphic function on an open disc](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Expansion

The two estimates to isolate are $a_n=o(s_n^3)$ under the hypotheses above and the cubic bound for the second-order Taylor remainder of a holomorphic function with bounded third derivative on a disc.

## Sources

- [Characteristic-function limit for generalised quasi-powers](../gaussian-and-discrete-schemas/characteristic-function-limit-for-generalised-quasi-powers.md) supplies only the conventions for the generating series, centring and scale. The uniform complex expansion is derived here.
