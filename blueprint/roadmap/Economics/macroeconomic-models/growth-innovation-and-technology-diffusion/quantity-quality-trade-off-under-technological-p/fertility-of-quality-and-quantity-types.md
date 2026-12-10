# Fertility of quality and quantity types

In the [household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md), with $\epsilon$, $\underline\beta$ and
$\underline g$ as in [technological progress and the quantity–quality choice](technological-progress-and-the-quantity-quality-choice.md), let two
types have valuations $0 < \beta^b < \underline\beta < \beta^a < 1$.

1. For every $g \ge 0$: $\epsilon(g; \beta^a) > 0$, $\epsilon(g; \beta^a) > \epsilon(g; \beta^b)$, and $\epsilon(g; \beta^b) > 0$ if and only if $g > \underline g(\beta^b)$.
2. Fix rates of progress $g_t, g_{t+1} \ge 0$. Let a type-$i$ parent have human capital $h^i_t = h(\epsilon(g_t; \beta^i), g_t)$ and potential income
   $z^i_t = x^\alpha h^i_t$, where $x > 0$ is effective resources per efficiency unit of labour and $\alpha \in (0, 1)$, and let $n^i_t$ be the
   resulting number of children (with $e^i_{t+1} = \epsilon(g_{t+1}; \beta^i)$). Put $\underline x = (\tilde c/h^b_t)^{1/\alpha}$ and $\bar x = (\tilde z/h^b_t)^{1/\alpha}$. There is a
   unique $\breve x \in (\underline x, \bar x)$ such that, for $x > \underline x$,

    $$n^a_t > n^b_t \text{ if } x < \breve x,\qquad n^a_t = n^b_t \text{ if } x = \breve x,\qquad n^a_t < n^b_t \text{ if } x > \breve x .$$

3. In the setting of part 2, suppose also $g_{t+1} \le \underline g(\beta^b)$, so that $e^b_{t+1} = 0$, and $\tau < \gamma$. Then there is a unique
   $\grave x \in (0, \bar x)$ at which the quantity type has replacement fertility, $n^b_t = 1$.

*Proof.* Part 1: by the cited page $G_g > 0$ and $G_\beta > 0$, so $G(0, g; \beta^a) > G(0, 0; \underline\beta) = 0$; hence $\epsilon(g; \beta^a)$ is not $0$, that is, it is the
positive root of $G(\cdot, g; \beta^a)$. If $\epsilon(g; \beta^b) = 0$ the inequality is clear; otherwise it is the root of $G(\cdot, g; \beta^b)$, and
$G(\epsilon(g; \beta^b), g; \beta^a) > 0$, while $G(\cdot, g; \beta^a)$ changes sign at most once, from positive to negative, at its root, so that root is larger.
The last claim is the case distinction defining $\epsilon$ for $\beta^b \le \underline\beta$.

Part 2: write $e^i = \epsilon(g_{t+1}; \beta^i)$, so $e^a > e^b$ by part 1. Since $h$ is increasing in $e$ and $\epsilon(g_t; \beta^a) > \epsilon(g_t; \beta^b)$, $h^a_t > h^b_t$, hence
$z^a_t > z^b_t$ and $h^a_t(\tau + e^a) > h^b_t(\tau + e^b)$. For $z > \tilde c$ the number of children on the cited page is $\min(\gamma, 1 - \tilde c/z)/(\tau + e)$, since
$1 - \tilde c/z \le \gamma$ exactly when $z \le \tilde z$. With $u = \tilde c x^{-\alpha}$, which is strictly decreasing in $x$, for $x > \underline x$

$$D(x) = n^b_t - n^a_t = \frac{\min(\gamma, 1 - u/h^b_t)}{\tau + e^b} - \frac{\min(\gamma, 1 - u/h^a_t)}{\tau + e^a} .$$

On $(\underline x, \bar x]$ the first term is $(1 - u/h^b_t)/(\tau + e^b)$, a linear function of $u$ with slope $-1/(h^b_t(\tau + e^b))$, and the second term, a continuous piecewise
linear function of $u$, has slope $0$ or $-1/(h^a_t(\tau + e^a))$; so $D$ is continuous and strictly decreasing in $u$, that is, strictly increasing in $x$ there. As
$x \downarrow \underline x$, $u/h^b_t \uparrow 1$, so the first term tends to $0$, while the second tends to $\min(\gamma, 1 - h^b_t/h^a_t)/(\tau + e^a) > 0$; so $D < 0$ near $\underline x$. At
$x \ge \bar x$, $z^a_t > z^b_t \ge \tilde z$, so $D = \gamma/(\tau + e^b) - \gamma/(\tau + e^a) > 0$. By the [intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
$D$ has a zero in $(\underline x, \bar x)$, unique by strict monotonicity, and the signs follow.

Part 3: with $e^b_{t+1} = 0$, $n^b_t = \min(\gamma, 1 - \tilde c/z^b_t)/\tau$ is continuous and nondecreasing in $x$, strictly increasing while $z^b_t < \tilde z$, and equal to
$\gamma/\tau > 1$ once $z^b_t \ge \tilde z$. So $n^b_t = 1$ forces $1 - \tilde c/z^b_t = \tau$, that is $z^b_t = \tilde c/(1-\tau)$, and this lies strictly between $\tilde c$ and
$\tilde z = \tilde c/(1-\gamma)$ because $0 < \tau < \gamma < 1$; translating $z^b_t = x^\alpha h^b_t$ gives the unique $\grave x$, which lies in $(\underline x, \bar x)$. $\square$

## Depends on

- [Household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md)
- [Technological progress and the quantity–quality choice](technological-progress-and-the-quantity-quality-choice.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- O. Galor and O. Moav, "Natural selection and the origin of economic growth", *Quarterly Journal of Economics* 117(4):1133–1191, 2002, <https://doi.org/10.1162/003355302320935007>:
    - Section II.E: Lemma 2 and the argument after it;
    - Section II.B: equation (4) for potential income; Section II.D: equation (11); Section III.B: Lemmas 3 and 4 with their proofs, and the value of $\grave x(0, 0)$ after Assumption A4.
