# Quadratic expansion of the centred exponent for generalised quasi-powers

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

Then for each $R>0$, the points $e^{z/s_n}$ with $z\in\mathbb C$ and $|z|\le R$ belong
to $U$ for all sufficiently large $n$, and

$$
\sup_{|z|\le R}\left|h_n(e^{z/s_n})-h_n(1)-\frac{a_n z}{s_n}-\frac{z^2}{2}\right|
\longrightarrow 0.
$$

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md), with the complex series specified above.
- [Holomorphic function](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Proof depends on

- [Growth of the centring term for generalised quasi-powers](growth-of-the-centring-term.md)
- [Cubic remainder for a holomorphic function on a disc](cubic-remainder-on-a-disc.md), both at $0$ for the exponential and at $1$ for $h_n$.
- [Modulus of the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)

## Expansion

Separate the uniform estimates for $e^{z/s_n}-1$ and its square on the closed disc from
the error after substitution in the quadratic Taylor polynomial of $h_n$.

## Sources

The uniform complex expansion is derived here. The [quasi-powers conventions](README.md#conventions)
specify the series, centring and scale only.
