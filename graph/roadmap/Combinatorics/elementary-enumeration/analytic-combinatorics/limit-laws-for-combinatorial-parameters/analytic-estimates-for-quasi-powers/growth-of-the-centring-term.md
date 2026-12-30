# Growth of the centring term for generalised quasi-powers

Let $X_n$ be nonnegative integer-valued random variables. Suppose that for each $n$ the
probability generating series

$$
p_n(u)=\sum_{k\ge 0}\mathbb P(X_n=k)u^k
$$

converges on a fixed open neighbourhood $U$ of $1$ in $\mathbb C$. Let $h_n$ be holomorphic
on $U$ and suppose that $p_n(u)e^{-h_n(u)}\to 1$ uniformly on $U$. Assume that
$a_n=h_n'(1)$ and $v_n=h_n'(1)+h_n''(1)$ are real and that $v_n\to+\infty$. For all
sufficiently large $n$ let $s_n=\sqrt{v_n}>0$. Suppose that

$$
\frac{1}{s_n^3}\sup_{u\in U}|h_n^{(3)}(u)|\longrightarrow 0.
$$

Then $a_n=o(s_n^3)$, that is,

$$
\lim_{n\to\infty}\frac{a_n}{s_n^3}=0.
$$

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md), with the complex series specified above.
- [Holomorphic function](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Little-o bounds](../../../../../Analysis/asymptotic-analysis/little-o-along-a-filter/eventual-bounds-at-every-positive-scale.md)

## Proof depends on

- [Cubic remainder for a holomorphic function on a disc](cubic-remainder-on-a-disc.md)
- [Cauchy–Schwarz inequality for random variables](../../../../../Probability/moments/variances-and-covariances/covariance-of-random-variables/cauchy-schwarz.md)
- [The generating function at $s=1$](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf-one.md)
- [Modulus of the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Principal logarithm on the slit plane](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md), restricted to the positive real axis.

## Expansion

Isolate the comparison of the generating series at $1$, $r$ and $r^2$ for positive $r$
near $1$, and the two bounds on the centring term from opposite sides of $1$.

## Sources

The growth estimate is derived here. The [quasi-powers conventions](README.md#conventions)
specify the series, centring and scale only.
