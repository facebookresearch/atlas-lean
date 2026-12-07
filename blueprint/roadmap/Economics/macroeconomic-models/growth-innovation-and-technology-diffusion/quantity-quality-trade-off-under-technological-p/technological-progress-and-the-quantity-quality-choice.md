# Technological progress and the quantity–quality choice

In the [household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md), assume (A1),
$h_e(0, 0) > 1/\tau$, let $\underline\beta$ be the value with $G(0, 0; \underline\beta) = 0$, and let $\beta^i \in (0, 1)$ (the source's range is $(0, 1]$; this page treats
$\beta^i < 1$, which its proof uses). Then the optimal education of a child of a type-$\beta^i$ parent depends only on $(g_{t+1}, \beta^i)$,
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

*Proof.* All functions below are continuous in their arguments, as $h$ is twice continuously differentiable.

*The household's problem separates.* Write $T = n^i_t(\tau + e^i_{t+1})$ for total child-rearing time. Since $\ln n = \ln T - \ln(\tau + e)$, the objective is

$$\bigl[(1-\gamma)\ln(z^i_t(1 - T)) + \gamma\ln T\bigr] + \gamma\bigl[\beta^i\ln h(e, g_{t+1}) - \ln(\tau + e)\bigr],$$

and the constraint is $T \le 1 - \tilde c/z^i_t$, which does not involve $e$. The first bracket is strictly concave in $T$ with unconstrained maximum at
$T = \gamma$; for $z^i_t > \tilde c$ the feasible set $0 < T \le 1 - \tilde c/z^i_t$ is nonempty, so the optimal $T$ is $\gamma$ if $z^i_t \ge \tilde z = \tilde c/(1-\gamma)$
and $1 - \tilde c/z^i_t$ if $\tilde c < z^i_t \le \tilde z$, whatever $e$ is, and $e$ maximizes $\phi(e) = \beta^i\ln h(e, g) - \ln(\tau + e)$ over $e \ge 0$, with
$g = g_{t+1}$. This gives the formula for $n^i_t = T/(\tau + \epsilon)$.

*The thresholds.* $G(0, 0; \beta) = \beta h_e(0, 0) - 1/\tau$ is strictly increasing in $\beta$, negative at $\beta = 0$ and positive at $\beta = 1$ by (A1), so a unique
$\underline\beta \in (0, 1)$ has $G(0, 0; \underline\beta) = 0$. For $\beta \le \underline\beta$, $G(0, 0; \beta) \le 0$; as $h_{eg} > 0$, the mean value theorem gives $h_e(0, g) \ge h_e(0, 0)$,
so, as $g \to \infty$,

$$G(0, g; \beta) \ge \beta h_e(0, 0) - h(0, g)/\tau \to \beta h_e(0, 0) > 0 .$$

 By the intermediate value theorem and $G_g > 0$ there is a unique
$\underline g(\beta) \ge 0$ with $G(0, \underline g(\beta); \beta) = 0$, and $G(0, g; \beta) > 0$ exactly when $g > \underline g(\beta)$. For $\beta > \underline\beta$, $G(0, g; \beta) > 0$ for all $g \ge 0$.

*The choice of $e$.* $\phi'(e) = G(e, g; \beta^i)/h(e, g)$, which has the sign of $H(e) = (\tau + e)G(e, g; \beta^i)$, and $H$ is strictly decreasing because
$H_e < 0$ (mean value theorem).

- If $G(0, g; \beta^i) \le 0$, then $H < 0$ on $(0, \infty)$, so $\phi' < 0$ there and, by the mean value theorem, $\phi$ is strictly decreasing: $e = 0$ is the
  unique optimum.

- If $G(0, g; \beta^i) > 0$, the mean value theorem and the decrease of $h_e$ in $e$ give the tangent bound $h(e, g) \le a + be$ with $a = h(0, g) > 0$
  and $b = h_e(0, g) > 0$. Hence

    $$\phi(e) \le \beta^i\bigl[\ln(a + be) - \ln(\tau + e)\bigr] - (1 - \beta^i)\ln(\tau + e) \to -\infty \quad (e \to \infty),$$

    since the bracket tends to $\ln b$ and $\beta^i < 1$. So $\phi(e_1) < \phi(0)$ for some $e_1 > 0$, and by the mean value theorem $\phi'$, hence $G$, is
  negative somewhere in $(0, e_1)$. The intermediate value theorem gives a root $\epsilon$ of $G$ in $(0, e_1)$, unique as $H$ is strictly decreasing. Then
  $\phi' > 0$ on $[0, \epsilon)$ and $\phi' < 0$ on $(\epsilon, \infty)$, so $\phi$ increases and then decreases (mean value theorem) and $\epsilon$ is its unique
  maximum over $e \ge 0$; and $G_e = H_e/(\tau + \epsilon) < 0$ there.

The implicit function theorem then gives

$$\epsilon_g = -\frac{G_g}{G_e} > 0,\qquad \epsilon_\beta = -\frac{G_\beta}{G_e} > 0 .$$

*The comparative statics.* For fixed $\beta^i$, $\epsilon(\cdot; \beta^i)$ is $0$ on $[0, \underline g(\beta^i)]$ when $\beta^i \le \underline\beta$, and positive with $\epsilon_g > 0$ on the
interval where $G(0, g; \beta^i) > 0$ ($g > \underline g(\beta^i)$, or all $g \ge 0$ when $\beta^i > \underline\beta$), so it is increasing there by the mean value theorem; hence
$\epsilon$ is nondecreasing on $[0, \infty)$, and differentiable with $\epsilon_g = 0$ or $\epsilon_g > 0$ at every $g \ne \underline g(\beta^i)$. As $n^i_t = T/(\tau + \epsilon)$ with $T$ not
depending on $g$, $n^i_t$ is nonincreasing in $g$ and $\partial n^i_t/\partial g = -T\epsilon_g/(\tau + \epsilon)^2 \le 0$ wherever $\epsilon$ is differentiable: part 1. Parts 2 and
3 hold because $\epsilon$ does not depend on $z^i_t$, while $T = 1 - \tilde c/z^i_t$ has derivative $\tilde c/(z^i_t)^2 > 0$ for $\tilde c < z^i_t < \tilde z$ and $T = \gamma$ for $z^i_t > \tilde z$. The restriction $\beta^i < 1$ is
used only for the existence of the root: with $\beta^i = 1$ the stated properties of $h$ do not ensure that an optimal $e$ exists. For example, with
$L > 2/\tau$, $h(e, g) = A(e)e^{-g} + B(e)(1 - e^{-g})$, $A(e) = 2 + Le - e^{-e}$ and $B(e) = 2 + Le - 2e^{-e}$ has all the stated properties, and for
$\beta^i = 1$ its $H$ decreases to $\tau L - 2 > 0$, so $\phi$ is strictly increasing and bounded and has no maximum.

## Depends on

- [Household choice of child quantity and quality](household-choice-of-child-quantity-and-quality.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Sources

- O. Galor and O. Moav, "Natural selection and the origin of economic growth", *Quarterly Journal of Economics* 117(4):1133–1191, 2002, <https://doi.org/10.1162/003355302320935007>, Section II.D: equations (8)–(9), Assumption A1, Lemma 1, equation (11) and Proposition 1.
