# Existence and uniqueness of recursive utility for Thompson aggregators

Let $W$ be a [Thompson aggregator](thompson-aggregator-and-recursive-utility.md) with $f$ as in (W2). Then there is a recursive utility $u$ for $W$ on $X$ that is continuous on $X$ for the sup norm, and it is the only recursive utility for $W$ on $X$
that is continuous for the sup norm and bounded on every order interval.

*Proof.* The proof below constructs $u$ as the limit of the iterates $W(x_0, W(x_1, \dots W(x_n, 0)\dots))$ and shows uniqueness among recursive utilities
bounded above on every order interval, which contains the stated class.

For $K = [a\mathbf 1, b\mathbf 1]$ let $\bar f_K = \max_{[a, b]}f$ and $\mu_K = \bar f_K/W(a, 0)$, finite by (W4).

*Iterates.* Put $w^n(x) = W(x_0, W(x_1, \dots W(x_n, 0)\dots))$ and $w^{-1} = 0$, so that $w^n(x) = W(x_0, w^{n-1}(\sigma x))$. Let $g_{-1} = 0$ and
$g_n(s) = W(s, g_{n-1}(s))$ for $s \ge 0$. By induction, each $g_n$ is nondecreasing and $g_n \le f$, since $g_n(s) \le W(s, f(s)) \le f(s)$ by (W2), and
$w^n(x) \le g_n(\|x\|_\infty)$, since

$$w^n(x) \le W(\|x\|_\infty, g_{n-1}(\|\sigma x\|_\infty)) \le g_n(\|x\|_\infty) .$$

Monotonicity also gives $w^{n-1} \le w^n$ and
$w^n(x) \ge W(x_0, 0)$. So on $K$ every $w^n$ takes values in $[W(a, 0), \bar f_K]$, and $w^n(x) \le f(\|x\|_\infty)$ everywhere.

*Contraction on $K$.* Let $p, q : K \to [W(a, 0), \bar f_K]$ be functions with $p \le \lambda q$ on $\sigma K \subseteq K$ for some $\lambda \ge 1$, set
$\tilde p(x) = W(x_0, p(\sigma x))$, $\tilde q(x) = W(x_0, q(\sigma x))$, and suppose that $\tilde p$ and $\tilde q$ also take values in $[W(a, 0), \bar f_K]$ on $K$. With $s = \lambda^{-1}$, (W3) gives

$$\tilde q(x) \ge W(x_0, s\,p(\sigma x)) \ge s\tilde p(x) + (1 - s)W(x_0, 0) ,$$

and $W(x_0, 0) \ge W(a, 0) \ge \tilde p(x)/\mu_K$. Hence
$\tilde q \ge \bigl(s + (1 - s)/\mu_K\bigr)\tilde p$. By the weighted inequality of the arithmetic and geometric means,
$s + (1 - s)c = (1 - c)s + c\cdot 1 \ge s^{1 - c}$ with $c = 1/\mu_K \in (0, 1]$, so $\tilde p \le \lambda^{1 - 1/\mu_K}\tilde q$. Writing
$d_K(p, q) = \sup_K|\ln p - \ln q|$ and using the same bound with $p, q$ exchanged,

$$d_K(\tilde p, \tilde q) \le \beta_K\,d_K(p, q),\qquad \beta_K = 1 - \frac{1}{\mu_K} \in [0, 1).$$

*Existence.* Apply this to $p = w^n, q = w^{n-1}$, whose images $w^{n+1}, w^n$ lie in $[W(a, 0), \bar f_K]$ on $K$ by the bound $w^m(x) \le g_m(\|x\|_\infty) \le \bar f_K$: $d_K(w^{n+1}, w^n) \le \beta_K^n d_K(w^1, w^0) \le \beta_K^n\ln\mu_K$, so $\ln w^n$ is uniformly Cauchy on $K$. The
increasing limit $u = \lim w^n$ exists pointwise, and on each $K$ the convergence is uniform. Each $w^n$ is continuous for the sup norm, being a
finite composition of continuous functions of finitely many coordinates. Every $x \in X$ has a sup-norm ball of radius $\tfrac12\inf_tx_t$ contained in
some order interval, so $u$ is continuous. Passing to the limit in $w^n(x) = W(x_0, w^{n-1}(\sigma x))$ with the continuity of $W$ gives
$u(x) = W(x_0, u(\sigma x))$. Monotonicity and the bounds pass to the limit.

*Uniqueness.* Let $u'$ be a recursive utility bounded above on every order interval. On $K$, $u' \ge W(x_0, 0) \ge W(a, 0) > 0$; let $\bar u_K$ bound $u'$ and $u$
on $K$ and replace $\bar f_K$ by $\max\{\bar f_K, \bar u_K\}$ in $\mu_K$. Both $u$ and $u'$ are fixed points of $p \mapsto \tilde p$ on functions from $K$ to the enlarged
interval, so their images lie in that interval, so $d_K(u, u') \le \beta_K d_K(u, u')$ with $d_K(u, u') < \infty$ and $\beta_K < 1$; hence $u = u'$ on $K$, and $K$ is arbitrary. $\square$

The source proves this as its Theorem 4.1 by a sketch: it introduces the sequence space of time-$t$ utilities with the Thompson semidistances on
order intervals, refers to Marinacci and Montrucchio for the contraction estimate, and applies its fixed-point theorem for $0$-local contractions;
details are in a working paper. The page gives a direct proof with the same contraction coefficients, using the iterates from $0$. The proof is this page's own.

## Depends on

- [Thompson aggregator and recursive utility](thompson-aggregator-and-recursive-utility.md)

## Proof depends on

None.

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Section 4.1–4.2, Theorem 4.1 and footnotes 23–28 (printed pp.1134–1136).
