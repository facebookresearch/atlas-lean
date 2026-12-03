# Riskiness of compound gambles and of sums

*Setting.* Gambles and the riskiness $R$ are as on [the riskiness index page](riskiness-index-duality-characterization.md): a gamble takes finitely many values, each with positive probability, at least one negative, and has positive mean; $R(g)$ is the unique positive solution of $\mathbb E[e^{-g/R(g)}] = 1$. $R(g)$ depends only on the distribution of $g$. For gambles $g, h$ and $p \in (0, 1)$, the *compound* $g^p \oplus h^{1-p}$ is a random variable whose distribution is the mixture: it takes each value $x$ with probability $p\,\mathbb P(g = x) + (1-p)\,\mathbb P(h = x)$.

**Proposition.**

1. For gambles $g, h$ and $p \in (0, 1)$, $g^p \oplus h^{1-p}$ is a gamble and $\min\{R(g), R(h)\} \le R(g^p \oplus h^{1-p}) \le \max\{R(g), R(h)\}$.
2. If $g$ and $h$ are independent gambles on one probability space, then $g + h$ is a gamble and $\min\{R(g), R(h)\} \le R(g + h) \le \max\{R(g), R(h)\}$. In particular, if $g$ and $h$ are independent and identically distributed, $R(g + h) = R(g)$.
3. If $g$ and $h$ are gambles on one probability space and $g + h$ is a gamble (it takes a negative value), then $R(g + h) \le R(g) + R(h)$, with equality if and only if $h = t g$ almost surely for some $t > 0$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

Write $f_g(a) = \mathbb E[e^{-a g}]$ for $a \ge 0$. It is convex with $f_g(0) = 1$ and $f_g'(0) = -\mathbb E[g] < 0$, and $1/R(g)$ is its unique positive solution of $f_g = 1$; so $f_g < 1$ on $(0, 1/R(g))$ and $f_g > 1$ on $(1/R(g), \infty)$. Hence, for $a > 0$: $f_g(a) \le 1$ implies $a \le 1/R(g)$, and $f_g(a) \ge 1$ implies $a \ge 1/R(g)$.

*Elementary convexity.* $e^y \ge 1 + y$ for every real $y$, with equality only at $y = 0$ (the derivative $e^y - 1$ of $e^y - 1 - y$ is negative for $y < 0$ and positive for $y > 0$, so its minimum $0$ is attained only at $0$). Consequently, for $\lambda \in (0, 1)$ and reals $u, v$ with $m = \lambda u + (1 - \lambda) v$,

$$\lambda e^{u} + (1 - \lambda) e^{v} = e^{m}\big(\lambda e^{u - m} + (1 - \lambda) e^{v - m}\big) \ge e^{m}\big(1 + \lambda (u - m) + (1 - \lambda)(v - m)\big) = e^{m},$$

with equality only if $u - m = 0 = v - m$, that is, only if $u = v$.

1. The compound has finitely many values, a negative one with positive probability, and mean $p\,\mathbb E[g] + (1-p)\,\mathbb E[h] > 0$, so it is a gamble, and $f_{g^p \oplus h^{1-p}} = p f_g + (1-p) f_h$. Let $a^* = 1/R(g^p \oplus h^{1-p})$, so $p f_g(a^*) + (1-p) f_h(a^*) = 1$; then $f_g(a^*)$ and $f_h(a^*)$ are not both above $1$ and not both below $1$. If $a^* > \max\{1/R(g), 1/R(h)\}$, both would be above $1$; if $a^* < \min\{1/R(g), 1/R(h)\}$, both would be below $1$. So $a^*$ lies between $1/R(g)$ and $1/R(h)$.
2. $\mathbb E[g + h] > 0$; if $g = x$ and $h = y$ with $x, y < 0$ each with positive probability, independence gives $g + h = x + y < 0$ with positive probability; so $g + h$ is a gamble. Independence gives $f_{g+h} = f_g f_h$, and $f_g(a^*) f_h(a^*) = 1$ at $a^* = 1/R(g + h)$ excludes both factors above $1$ or both below $1$; the rest is as in 1.
3. Put $r = R(g)$, $r' = R(h)$ and $\lambda = r/(r + r') \in (0, 1)$. Then $(g + h)/(r + r') = \lambda (g/r) + (1 - \lambda)(h/r')$, and the elementary convexity above gives

    $$f_{g+h}\Big(\frac{1}{r + r'}\Big) = \mathbb E\big[e^{-\lambda (g/r) - (1-\lambda)(h/r')}\big] \le \lambda\, \mathbb E[e^{-g/r}] + (1 - \lambda)\, \mathbb E[e^{-h/r'}] = 1,$$

    so $1/(r + r') \le 1/R(g + h)$.

    *Equality.* Pointwise, with $u = -g/r$ and $v = -h/r'$, the elementary convexity above gives $e^{\lambda u + (1-\lambda) v} \le \lambda e^{u} + (1-\lambda) e^{v}$, with equality exactly where $u = v$. Suppose $R(g + h) = r + r'$. Then $f_{g+h}(1/(r + r')) = 1$, so the expectation of the nonnegative gap $\lambda e^{u} + (1-\lambda) e^{v} - e^{\lambda u + (1-\lambda) v}$ is $0$. The gap takes finitely many values, so it is $0$ on every outcome of positive probability, and $g/r = h/r'$ almost surely: $h = t g$ with $t = r'/r > 0$. Conversely, if $h = t g$ almost surely with $t > 0$, the defining equation and uniqueness give $R(c g) = c R(g)$ for every $c > 0$ (as $\mathbb E[e^{-cg/(cR(g))}] = 1$), so $R(h) = t R(g)$ and $R(g + h) = R((1 + t) g) = (1 + t) R(g) = R(g) + R(h)$; here $g + h = (1+t) g$ is a gamble.

Part 3 adds the hypothesis that $g + h$ takes a negative value: without it $g + h$ is not a gamble and $R(g + h)$ is undefined in this setting (the source's extended domain, Section V.I, assigns it riskiness $0$). The equality case of 3 (equality exactly when $g$ is a positive multiple of $h$) is the source's; the proof of its "only if" direction above is the page's own.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section V.A (riskiness depends only on the distribution), V.F (compound gambles, statement (5.6.1), p. 819) and V.H (sums: i.i.d. sums, statement (5.8.1), subadditivity (5.8.2), pp. 820–821); proofs in Sections X.J, X.K and X.L (pp. 833–834), using the shape of $a \mapsto \mathbb E[e^{-ag}]$ from the proof of Theorem A (Section X.D).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the strict convexity of the exponential on $\mathbb R$, which the page proves directly where it uses it: `strictConvexOn_exp`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean#L40.
