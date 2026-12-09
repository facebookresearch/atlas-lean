# The barrier value solves the generator equation below the barrier

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) with $q > 0$, suppose the $q$-scale function $W^{(q)}$ is [sufficiently smooth](sufficiently-smooth-functions.md). Then for every barrier level $a > 0$ the value $v_a$ of the barrier strategy satisfies

$$(\Gamma - q)v_a(x) = 0 \qquad \text{for } 0 < x < a,$$

with $\Gamma$ the [generator](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/generator-of-a-spectrally-negative-levy-process.md) of $X$.

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): $v_a$.
- [Generator of a spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/generator-of-a-spectrally-negative-levy-process.md): $\Gamma$.
- [Sufficiently smooth functions for a spectrally negative Lévy process](sufficiently-smooth-functions.md): the hypothesis on $W^{(q)}$.

## Proof depends on

- [Value of a barrier dividend strategy](value-of-a-barrier-dividend-strategy.md): on $[0, a]$, $v_a$ is $W^{(q)}$ divided by the constant $W^{(q)\prime}(a)$, so it suffices to prove the equation for $W^{(q)}$.
- [Stopped scale-function martingale](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/stopped-scale-function-martingale.md): $e^{-q(t \wedge \tau)}W^{(q)}(X_{t \wedge \tau})$ is a $P_x$-martingale for $\tau = \tau_0^- \wedge \tau_a^+$ and $0 < x < a$.
- [Lévy–Itô decomposition](../../../../../Probability/infinite-divisibility-regular-variation/levy-ito-decomposition.md): $X$ is $\sigma B + \gamma t$ plus its large jumps, of finite variation, plus the compensated small jumps, a square-integrable martingale with jumps bounded by $1$; so $X$ is a semimartingale, its jumps form a Poisson point process of intensity $\nu$, and its characteristic function has the stated form.
- [Uniqueness of the Lévy–Khintchin triple](../../../../../Probability/infinite-divisibility-regular-variation/uniqueness-of-the-levy-khintchin-triple.md): the $(\gamma, \sigma^2, \nu)$ of the decomposition are those of the Laplace exponent of $X$, which define $\Gamma$.
- [Semimartingale](../../../../../Probability/stochastic-calculus/it-s-formula/semimartingales-with-jumps/semimartingale.md): the decomposition above is a semimartingale decomposition.
- [Change-of-variables formula for semimartingales with jumps](../../../../../Probability/stochastic-calculus/it-s-formula/change-of-variables-formula-for-semimartingales-with-jumps.md), when $X$ has unbounded variation, and [change of variables for functions of finite variation](../../../../../Probability/stochastic-calculus/it-s-formula/semimartingales-with-jumps/change-of-variables-for-finite-variation-functions.md), pathwise, when it has bounded variation: fix $0 < \varepsilon < x$ and a function $F_\varepsilon$ of class $C^2$ (respectively $C^1$) on $\mathbb R$ equal to $W^{(q)}$ on $[\varepsilon, \infty)$, which exists as $W^{(q)}$ is sufficiently smooth on $(0, \infty)$. Apply the formula to $F_\varepsilon(X)$ and integrate $e^{-qs}$ by parts, up to $T = \tau_a^+ \wedge \inf\{s : X_s < \varepsilon\}$. For $s \le T$, $X_{s-} \ge \varepsilon$, so all integrands are those of $W^{(q)}$; in the jump term at $T$ replace $F_\varepsilon(X_T)$ by $W^{(q)}(X_T)$, adding the difference to both sides.
- [Compensated integrals against a Poisson point process](../../../../../Probability/infinite-divisibility-regular-variation/compensated-integrals-against-a-poisson-point-process.md): with $G_s(y) = e^{-qs}\mathbf 1_{\{s \le T\}}h(X_{s-}, y)$, where $h(z, y)$ $= W^{(q)}(z + y) - W^{(q)}(z)$ $- W^{(q)\prime}(z)\, y\, \mathbf 1_{\{|y| \le 1\}}$, predictable as $X_-$ is left-continuous, and bounded by a constant times $\min(1, y^2)$ because $W^{(q)}$ is bounded on $(-\infty, a + 1]$ and of class $C^2$ (or $C^1$) on $[\varepsilon/2, a + 1]$, the compensated jump sum is a martingale. The stochastic integral against $\sigma B$ and the compensated small jumps is a local martingale. Collecting the drift, diffusion and compensator terms gives $e^{-q(t \wedge T)}W^{(q)}(X_{t \wedge T})$ $= W^{(q)}(x) + L_t$ $+ \int_0^{t \wedge T} e^{-qs}(\Gamma - q)W^{(q)}(X_{s})\, ds$ with $L$ a local martingale.
- [Quadratic variation of continuous local martingales](../../../../../Probability/martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md): the integral term, the difference of a martingale and a local martingale, is a continuous local martingale of finite variation, so its quadratic variation vanishes and it is $0$. Thus $(\Gamma - q)W^{(q)}(X_s) = 0$ for almost every $s < T$, $P_x$-almost surely.
- Continuity of $(\Gamma - q)v_a$ on $(0, a)$, the prerequisite under `## Expansion`: on $(0, a)$, $(\Gamma - q)W^{(q)} = W^{(q)\prime}(a)\,(\Gamma - q)v_a$, as only values on $(-\infty, a)$ enter. The set $A = \{y > 0 : \nu(\{-y\}) > 0\}$ is countable. For $x \in (0, a) \setminus A$, $v_a$ is continuous at $x + z$ for $\nu$-almost every $z < 0$, so the prerequisite makes $(\Gamma - q)v_a$ continuous at $x$; choosing $s_n \downarrow 0$ outside the null set above, $X_{s_n} \to x$ under $P_x$ gives $(\Gamma - q)W^{(q)}(x) = 0$. For $x \in A \cap (0, a)$, take $x_n \downarrow x$ outside $A$ and use the limit from the right in the prerequisite.

## Expansion

This page becomes ready once these prerequisites are stated:

- For $0 < x < a$, $(\Gamma - q)v_a(y) \to (\Gamma - q)v_a(x)$ as $y \downarrow x$, and as $y \to x$ when $\nu(\{-x\}) = 0$ (proof prerequisite).

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 5, equation (4) in the proof of Lemma 5.
- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Section 5, Lemma 4 and its proof (printed p. 175), for $a = c^*$; martingale property (3.7) (printed p. 160).
