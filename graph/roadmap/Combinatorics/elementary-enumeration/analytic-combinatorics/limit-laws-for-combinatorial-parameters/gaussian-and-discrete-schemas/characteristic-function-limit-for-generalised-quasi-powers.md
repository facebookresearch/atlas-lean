# Characteristic-function limit for generalised quasi-powers

Let $X_n$ take values in $\mathbb Z_{\ge0}$ and have PGFs $p_n$ converging as power series on a fixed complex neighbourhood $U$ of $1$. Suppose $p_n(u)=\exp(h_n(u))(1+o(1))$ uniformly on $U$, with $h_n$ holomorphic there. Set $a_n=h_n'(1)$ and $s_n^2=h_n'(1)+h_n''(1)$, taking real centring and scale. Require $s_n^2\to+\infty$ and

$$\sup_{u\in U}|h_n^{(3)}(u)|/s_n^3\longrightarrow 0,$$

where $s_n$ is the positive square root for large $n$. Then, for every real $t$, the [characteristic function](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md) of $(X_n-a_n)/s_n$ at $t$ tends to $e^{-t^2/2}$.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Holomorphic function](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Characteristic function of a random variable](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)
- [Characteristic function of a measure](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)

## Proof depends on

- [Quadratic expansion of the centred exponent for generalised quasi-powers](../analytic-estimates-for-quasi-powers/uniform-quadratic-expansion.md)
- [Affine transformation of a characteristic function](../../../../../Probability/central-limit-theorems/de-moivre-laplace-theorem/char-fun-map-affine.md)
- [The generating function at $s = 1$](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf-one.md)
- [Natural powers of the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/natural-powers-of-the-complex-exponential.md)
- [Addition law for the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.8, Theorem IX.13 with Eqs. (77)–(78) and its proof, p. 690](https://ac.cs.princeton.edu/home/AC.pdf).
