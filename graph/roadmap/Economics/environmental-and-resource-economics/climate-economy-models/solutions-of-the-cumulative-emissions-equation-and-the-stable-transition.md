# Solutions of the cumulative-emissions equation and the stable transition

Let $a$ and $c$ be real numbers and $b > 0$. This page solves the linear equation

$$
\ddot S = a\dot S + bS - c,
$$

to which the [reduction for cumulative emissions](reduction-to-a-linear-equation-for-cumulative-emissions.md) brings the climate–economy model, and describes its bounded solutions. Put

$$
r_1 = \frac{a - \sqrt{a^2 + 4b}}{2}, \qquad r_2 = \frac{a + \sqrt{a^2 + 4b}}{2}.
$$

**Theorem.**

1. $r_1 < 0 < r_2$, $r_1 + r_2 = a$ and $r_1 r_2 = -b$.
2. For all real $k_1, k_2$ the function $S(t) = k_1 e^{r_1 t} + k_2 e^{r_2 t} + c/b$ satisfies the equation at every $t$. Conversely, let $S : \mathbb{R} \to \mathbb{R}$ be twice differentiable with $\ddot S(t) = a\dot S(t) + bS(t) - c$ for every $t > 0$. Then there are unique real $k_1, k_2$ with

    $$
    S(t) = k_1 e^{r_1 t} + k_2 e^{r_2 t} + \frac{c}{b} \qquad \text{for all } t \ge 0.
    $$

3. If $k_2 = 0$, then $k_1 = S(0) - c/b$, and for $t \ge 0$, with $E = \dot S$,

    $$
    S(t) = \Big(S(0) - \frac{c}{b}\Big)e^{r_1 t} + \frac{c}{b}, \qquad E(t) = r_1\Big(S(0) - \frac{c}{b}\Big)e^{r_1 t}, \qquad \dot E(t) = r_1 E(t),
    $$

    so $S(t) \to c/b$ and $E(t) \to 0$ as $t \to \infty$. If moreover $S(0) < c/b$, then for $t \ge 0$: $E(t) > 0$, $E$ is strictly decreasing, $\dot E(t)/E(t) = r_1$, $\dot E$ is strictly increasing (so the decline of emissions slows), and $S$ increases strictly to $c/b$.

**Proof.** *Part 1.* $\sqrt{a^2 + 4b} > \sqrt{a^2} = |a|$ because $b > 0$, so $r_1 < 0 < r_2$. Also $r_1 + r_2 = a$ and $r_1 r_2 = (a^2 - (a^2 + 4b))/4 = -b$. So $r_1$ and $r_2$ are the roots of $x^2 - ax - b$, and $r_i^2 = a r_i + b$.

*Part 2, the given functions are solutions.* The [complex exponential is its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md); restricting to the real line and applying the chain rule, $\frac{d}{dt}e^{r_i t} = r_i e^{r_i t}$ for real $r_i$ and $t$. So

$$
\ddot S - a\dot S - bS + c = \sum_i k_i (r_i^2 - a r_i - b)e^{r_i t} = 0.
$$

*Part 2, every solution has this form.* Put $y = S - c/b$, which is twice differentiable with $\ddot y = a\dot y + by$ on $(0, \infty)$, and put $u = \dot y - r_2 y$, which is differentiable on $\mathbb{R}$. For $t > 0$,

$$
\dot u = \ddot y - r_2\dot y = (a - r_2)\dot y + by = r_1\dot y - r_1 r_2 y = r_1 u.
$$

So $h(t) = u(t)e^{-r_1 t}$ has $\dot h = (\dot u - r_1 u)e^{-r_1 t} = 0$ on $(0, \infty)$. For $0 \le s < t$, the [mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) on $[s, t]$ gives $h(t) - h(s) = \dot h(\xi)(t - s) = 0$ for some $\xi \in (s, t) \subset (0, \infty)$; so $h = h(0)$ on $[0, \infty)$, and $u(t) = Ce^{r_1 t}$ for $t \ge 0$, where $C = u(0)$. Next, put

$$
F(t) = y(t)e^{-r_2 t} - \frac{C}{r_1 - r_2}e^{(r_1 - r_2)t},
$$

which is differentiable on $\mathbb{R}$. For $t > 0$, $\dot F = (\dot y - r_2 y)e^{-r_2 t} - Ce^{(r_1 - r_2)t} = 0$. By the mean value theorem as before, $F = K$ on $[0, \infty)$ for the constant $K = F(0)$. So $y(t) = k_1 e^{r_1 t} + k_2 e^{r_2 t}$ for $t \ge 0$, with $k_1 = C/(r_1 - r_2)$ and $k_2 = K$.

For uniqueness, suppose that $d_1 e^{r_1 t} + d_2 e^{r_2 t} = 0$ for all $t \ge 0$. Multiplying by $e^{-r_2 t}$ gives $d_1 e^{(r_1 - r_2)t} + d_2 = 0$, and letting $t \to \infty$ (where $r_1 - r_2 < 0$) gives $d_2 = 0$. Then $t = 0$ gives $d_1 = 0$.

*Part 3.* At $t = 0$, $S(0) = k_1 + c/b$. The formulas for $S$, $E$ and $\dot E$ follow by differentiation, and the limits from $r_1 < 0$. If $S(0) < c/b$, then $r_1(S(0) - c/b) > 0$, so $E > 0$, and $\dot E = r_1 E < 0$. Also $\ddot E = r_1^2 E > 0$. Finally $\dot S = E > 0$, and $S(t) = c/b - (c/b - S(0))e^{r_1 t} < c/b$.

**Selection of the stable solution.** In the model, the source selects $k_2 = 0$ in its Appendix B using the transversality condition $\lim_{t\to\infty} e^{(n-\rho)t}\lambda_S = 0$. Part 3 gives, for $k_2 = 0$, the source's transition (30) and the constant rate of change of emissions (31). With $\tilde g = g$ and $\vartheta = 0$, the stationary value $c/b$ is the cumulative-emissions level $S^\ast$ at which the source locates optimal peak warming (its equation (27)).

## Depends on

- [Reduction to a linear equation for cumulative emissions](reduction-to-a-linear-equation-for-cumulative-emissions.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Section 3, the general solution (26) and stationary value (27), printed p. 116; Section 3.2, the transition (30) and the rate of change of emissions (31), printed pp. 118–119; Appendix B, printed p. 125.
