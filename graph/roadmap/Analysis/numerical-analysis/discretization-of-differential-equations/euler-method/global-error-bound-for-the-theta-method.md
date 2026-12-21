# Global error bound for the θ-method

Let $x_0 < X$ be real numbers and write $I = [x_0, X]$. Suppose that
$f : \mathbb{R}^2 \to \mathbb{R}$ satisfies
$|f(x,a)-f(x,b)| \le L|a-b|$ for some $L > 0$, every $x \in I$ and all real $a,b$.
Let $y : \mathbb{R} \to \mathbb{R}$ be of class $C^3$ on $I$ and satisfy
$y'(x) = f(x,y(x))$ for every $x \in I$. Set
$M_k = \sup_{x\in I}|y^{(k)}(x)|$ for $k=2,3$. All derivatives are taken within $I$,
so they are one-sided at the endpoints.

Choose $0 \le \theta \le 1$ and a positive integer $N$. Put $h = (X-x_0)/N > 0$
and $x_n = x_0 + nh$ for $0 \le n \le N$. Assume $\theta Lh < 1$.
Consider any real [θ-method run](is-theta-method-run.md) $u_0,\ldots,u_N$
from a prescribed $y_0 \in \mathbb{R}$: $u_0 = y_0$ and, for $0 \le n < N$,

$$u_{n+1} = u_n + h\big((1-\theta)f(x_n,u_n) + \theta f(x_{n+1},u_{n+1})\big).$$

The initial error $e_0 = y(x_0)-y_0$ need not vanish. For every $n=0,\ldots,N$,
the global error $e_n = y(x_n)-u_n$ satisfies

$$|e_n| \le |e_0| \exp\Big(L\, \frac{nh}{1 - \theta L h}\Big) + \frac{h}{L}\Big(\Big|\frac12 - \theta\Big| M_2 + \frac{h}{3} M_3\Big)\Big[\exp\Big(L\, \frac{nh}{1 - \theta L h}\Big) - 1\Big].$$

## Related topics

- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [First-order convergence of the explicit Euler method](explicit-euler-first-order-convergence.md)

## Sources

- Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, University of Oxford,
  2 March 2022, §2.2, (21) (not read; unverified). The theorem's source note attributes the bound with
  $\frac12-\theta$ to these notes; the bound above uses $|\frac12-\theta|$.
