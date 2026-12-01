# Technological progress and the quantity–quality choice

In the [household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md), assume (A1),
$h_e(0, 0) > 1/\tau$, and let $\underline\beta$ be the value with $G(0, 0; \underline\beta) = 0$. Then the optimal education of a child of a type-$\beta^i$ parent depends only on $(g_{t+1}, \beta^i)$,
$e^i_{t+1} = \epsilon(g_{t+1}; \beta^i)$, where $\epsilon = 0$ if $g_{t+1} \le \underline g(\beta^i)$ and $\beta^i \le \underline\beta$, and otherwise $\epsilon > 0$ solves
$G(\epsilon, g_{t+1}; \beta^i) = 0$, with $\epsilon_g > 0$ and $\epsilon_\beta > 0$ there; here $\underline g(\beta^i) \ge 0$ satisfies $G(0, \underline g(\beta^i); \beta^i) = 0$ for
$\beta^i \le \underline\beta$. The number of children is

$$n^i_t = \begin{cases}\gamma/[\tau + \epsilon(g_{t+1}; \beta^i)] & \text{if } z^i_t \ge \tilde z,\\ (1 - \tilde c/z^i_t)/[\tau + \epsilon(g_{t+1}; \beta^i)] & \text{if } \tilde c \le z^i_t \le \tilde z,\end{cases}\qquad \tilde z = \tilde c/(1-\gamma).$$

Consequently:

1. $\partial n^i_t/\partial g_{t+1} \le 0$ and $\partial e^i_{t+1}/\partial g_{t+1} \ge 0$;
2. if $z^i_t < \tilde z$, then $\partial n^i_t/\partial z^i_t > 0$ and $\partial e^i_{t+1}/\partial z^i_t = 0$;
3. if $z^i_t > \tilde z$, then $\partial n^i_t/\partial z^i_t = \partial e^i_{t+1}/\partial z^i_t = 0$.

The corner and the signs come from the first-order condition for $e$. Given total child-rearing time, maximizing over
$e \ge 0$ requires $G(e, g; \beta) = 0$ if $e > 0$ and $G(0, g; \beta) \le 0$ if $e = 0$. Since $G_e < 0$, an interior solution
exists exactly when $G(0, g; \beta) > 0$, which by $G_g > 0$, $G_\beta > 0$ and the definitions of $\underline\beta$ and $\underline g$ happens
when $\beta^i > \underline\beta$ or $g_{t+1} > \underline g(\beta^i)$. There the implicit function theorem gives

$$\epsilon_g = -\frac{G_g}{G_e} > 0,\qquad \epsilon_\beta = -\frac{G_\beta}{G_e} > 0 .$$

Part 1 follows since $n^i_t$ in the display is decreasing in $\epsilon$, and parts 2 and 3 because $\epsilon$ does not depend on $z^i_t$.

## Depends on

- [Household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Sources

- O. Galor and O. Moav, "Natural selection and the origin of economic growth", *Quarterly Journal of Economics* 117(4):1133–1191, 2002, <https://doi.org/10.1162/003355302320935007>, Section II.D: equations (8)–(9), Assumption A1, Lemma 1, equation (11) and Proposition 1.
