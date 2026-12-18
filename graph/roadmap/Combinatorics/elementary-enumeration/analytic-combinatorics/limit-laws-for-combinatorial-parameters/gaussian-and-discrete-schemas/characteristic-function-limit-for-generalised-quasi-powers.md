# Characteristic-function limit for generalised quasi-powers

Let $X_n$ take values in $\mathbb Z_{\ge0}$ and have PGFs $p_n$ converging as power series on a fixed complex neighbourhood $U$ of $1$. Suppose $p_n(u)=\exp(h_n(u))(1+o(1))$ uniformly on $U$, with $h_n$ holomorphic there. Set $a_n=h_n'(1)$ and $s_n^2=h_n'(1)+h_n''(1)$, taking real centring and scale. Require $s_n^2\to+\infty$ and

$$\sup_{u\in U}|h_n^{(3)}(u)|/s_n^3\longrightarrow 0,$$

where $s_n$ is the positive square root for large $n$. Then, for every real $t$, the [characteristic function](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md) of $(X_n-a_n)/s_n$ at $t$ tends to $e^{-t^2/2}$.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Characteristic function of a random variable](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/principal-logarithm-holomorphic.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)

## Expansion

The source expands the characteristic function of $X_n$ at $t/\sigma_n$, with $\sigma_n^2=h_n'(1)+h_n''(1)$: from the representation and the conditions on $h_n$, inequalities implied by the Mean Value Theorem (Note IV.18, p. 249) give $h_n(e^{it/\sigma_n})=h_n'(1)\,it/\sigma_n-t^2/2+o(1)$, and the source refers to Sachkov's book (§1.4) for the details. A good expansion adds a page for this expansion of $h_n(e^{it/\sigma_n})$, together with the Taylor bound it rests on, from a source that settles it.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.8, Theorem IX.13 with Eqs. (77)–(78) and its proof, p. 690](https://ac.cs.princeton.edu/home/AC.pdf).
