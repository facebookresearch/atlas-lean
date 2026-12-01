# Comparison of integrals of decreasing convex functions

Let $\mu$ and $\mu'$ be positive measures on $(0, \infty)$, finite on each interval $(0, c]$ but possibly of
infinite total mass, such that

$$\int_0^x \mu((0, t]) \, dt \le \int_0^x \mu'((0, t]) \, dt \qquad \text{for every } x \ge 0.$$

Let $\varphi \colon (0, \infty) \to [0, \infty)$ be nonincreasing and convex, with $\varphi(t) = 0$ for every $t \ge t_0$, for
some $t_0 > 0$. Then

$$\int \varphi \, d\mu \le \int \varphi \, d\mu',$$

as an inequality in $[0, \infty]$.

This is the step that Oesterlé leaves to the reader at the end of the proof of his Lemme 3 of §3.3
("Le lemme en résulte, compte tenu des hypothèses faites sur $\mu_1$ et $\mu'_1$", p. 316), for
$\varphi(t) = I(xt)$. For $\varphi(t) = \max(y - t, 0)$, both sides are the two sides of the hypothesis at $x = y$:
$\int \max(y - t, 0) \, d\mu(t) = \int_0^y \mu((0, u]) \, du$.

The measures may be infinite, and in Oesterlé's applications they are, but they are finite on each $(0, c]$:
there $\int t^{-\sigma} \, d\mu(t) < \infty$ with $\sigma > 0$, so $\mu((0, c]) \le c^{\sigma} \int t^{-\sigma} \, d\mu(t)$. Examples: $\sum_{(m, n)} \delta_{q(m, n)}$ for a
reduced form $q$, $\sum_n \delta_{n^2}$, and Lebesgue measure on a half-line (his Exemples 1 and 2, p. 316).
For probability measures, the statement is the classical comparison behind second-order stochastic dominance (the
increasing concave order): applied to $-\varphi$, an increasing concave function. These statements are made for
integrable random variables on a probability space, as in the definitions recalled by Guan, Huang and Wang
(p. 2), so they do not cover infinite measures. The proof below uses only Tonelli's theorem and is the source of
this page.

The proof, recorded here. Let $g$ be the right derivative of $\varphi$ on $(0, \infty)$. It is nondecreasing and
right-continuous, as $\varphi$ is convex; it is $\le 0$, as $\varphi$ is nonincreasing; and it is $0$ on $[t_0, \infty)$.
Let $\rho$ be the Stieltjes measure of $g$ on $(0, \infty)$, so that $\rho((u, \infty)) = -g(u)$ for $u > 0$. Since $\varphi$
is convex, it is absolutely continuous on each compact subinterval of $(0, \infty)$. For $t > 0$, Tonelli's theorem gives

$$\int \max(y - t, 0) \, d\rho(y) = \int_t^\infty \rho((u, \infty)) \, du = \int_t^{t_0} (-g(u)) \, du = \varphi(t) - \varphi(t_0) = \varphi(t).$$

By Tonelli's theorem again, with nonnegative integrands (the measures are $\sigma$-finite, being finite on each
$(0, c]$),

$$\int \varphi \, d\mu = \int \Bigl( \int \max(y - t, 0) \, d\mu(t) \Bigr) d\rho(y) = \int \Bigl( \int_0^y \mu((0, u]) \, du \Bigr) d\rho(y),$$

using $\max(y - t, 0) = \int_0^y \mathbf{1}_{t \le u} \, du$. The same holds for $\mu'$, and the hypothesis compares the
inner integrals for every $y$.

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md), for the positive measures $\mu$ and $\mu'$

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md), for the two exchanges of integrals with nonnegative integrands

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, the end of the proof of Lemme 3, and Exemples 1 and 2 (p. 316), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
- Yuanying Guan, Muqiao Huang and Ruodu Wang, *A new characterization of second-order stochastic dominance*, arXiv:2402.13355 (2024), §1, p. 2, for the definition of second-order stochastic dominance on integrable random variables, [https://arxiv.org/abs/2402.13355](https://arxiv.org/abs/2402.13355).
