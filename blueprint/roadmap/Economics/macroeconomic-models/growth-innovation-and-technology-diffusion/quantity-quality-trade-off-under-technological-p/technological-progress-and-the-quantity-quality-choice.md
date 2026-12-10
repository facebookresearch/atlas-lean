# Technological progress and the quantity–quality choice

In the [household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md), assume (A1),
$h_e(0, 0) > 1/\tau$, let $\underline\beta$ be the value with $G(0, 0; \underline\beta) = 0$, and let $\beta^i \in (0, 1)$ (the page assumes $\beta^i < 1$; the source's range is $(0, 1]$). Then the optimal education of a child of a type-$\beta^i$ parent depends only on $(g_{t+1}, \beta^i)$,
$e^i_{t+1} = \epsilon(g_{t+1}; \beta^i)$, where $\epsilon = 0$ if $g_{t+1} \le \underline g(\beta^i)$ and $\beta^i \le \underline\beta$, and otherwise $\epsilon > 0$ solves
$G(\epsilon, g_{t+1}; \beta^i) = 0$, with $\epsilon_g > 0$ and $\epsilon_\beta > 0$ there; here $\underline g(\beta^i) \ge 0$ satisfies $G(0, \underline g(\beta^i); \beta^i) = 0$ for
$\beta^i \le \underline\beta$. For potential income $z^i_t > \tilde c$ the number of children is

$$n^i_t = \begin{cases}\gamma/[\tau + \epsilon(g_{t+1}; \beta^i)] & \text{if } z^i_t \ge \tilde z,\\ (1 - \tilde c/z^i_t)/[\tau + \epsilon(g_{t+1}; \beta^i)] & \text{if } \tilde c < z^i_t \le \tilde z,\end{cases}\qquad \tilde z = \tilde c/(1-\gamma).$$

(At $z^i_t = \tilde c$ the subsistence constraint admits only $n^i_t = 0$, where the objective is $-\infty$; the source records $n^i_t = 0$ for $z^i_t \le \tilde c$.)
Consequently, for $z^i_t > \tilde c$:

1. $e^i_{t+1} = \epsilon(g_{t+1}; \beta^i)$ is nondecreasing and $n^i_t$ nonincreasing in $g_{t+1}$; they are differentiable in $g_{t+1}$, with
   $\partial e^i_{t+1}/\partial g_{t+1} \ge 0$ and $\partial n^i_t/\partial g_{t+1} \le 0$, at every $g_{t+1}$ except $g_{t+1} = \underline g(\beta^i)$ when $\beta^i \le \underline\beta$, where
   $\epsilon$ has a kink and only these monotonicity statements are made;

2. if $\tilde c < z^i_t < \tilde z$, then $\partial n^i_t/\partial z^i_t > 0$ and $\partial e^i_{t+1}/\partial z^i_t = 0$;
3. if $z^i_t > \tilde z$, then $\partial n^i_t/\partial z^i_t = \partial e^i_{t+1}/\partial z^i_t = 0$.

## Depends on

- [Household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Sources

- O. Galor and O. Moav, "Natural selection and the origin of economic growth", *Quarterly Journal of Economics* 117(4):1133–1191, 2002, <https://doi.org/10.1162/003355302320935007>, Section II.D: equations (8)–(9), Assumption A1, Lemma 1, equation (11) and Proposition 1.
