# Koopmans–Diamond–Williamson aggregator

For $\theta, \beta, \delta, \eta > 0$ let

$$W(x, y) = \frac1\theta\ln\bigl(1 + \eta x^\delta + \beta y\bigr),\qquad x, y \ge 0 .$$

1. $W$ is a [Thompson aggregator](thompson-aggregator-and-recursive-utility.md). Hence it has a sup-norm continuous recursive utility on the streams bounded away
    from zero, the only one among the sup-norm continuous recursive utilities bounded on every order interval, by
    [existence and uniqueness of recursive utility for Thompson aggregators](existence-and-uniqueness-of-recursive-utility-for-thompson-aggregators.md).

2. The smallest $\alpha$ with $|W(x, y) - W(x, y')| \le \alpha|y - y'|$ for all $x > 0$ and $y, y' \ge 0$ is $\alpha = \beta/\theta$.
3. If $\beta \ge \theta$, there is no continuous $\varphi : X \to (0, \infty)$ with

    $$M = \sup_{x\in X}\frac{W(\pi x, 0)}{\varphi(x)} < \infty\qquad\text{and}\qquad \chi = \sup_{x\in X}\frac{\alpha\,\varphi(\sigma x)}{\varphi(x)} < 1,$$

    so the weighted-contraction conditions of the continuous existence theorem for Blackwell aggregators fail.

*Proof.* Part 1: (W1) and (W4) are immediate, as $W(x, 0) = \theta^{-1}\ln(1 + \eta x^\delta) > 0$ for $x > 0$. (W3) holds because $W$ is concave in $y$. For (W2),
$e^{\theta y} \ge 1 + \theta y + \tfrac12\theta^2y^2$, so $W(x, y) \le y$ holds whenever $\tfrac12\theta^2y^2 + (\theta - \beta)y \ge \eta x^\delta$, in particular whenever
$\tfrac12\theta^2y^2 - \beta y - \eta x^\delta \ge 0$, which holds at the positive root

$$y = f(x) = \bigl(\beta + \sqrt{\beta^2 + 2\theta^2\eta x^\delta}\bigr)/\theta^2;$$

$f$ is continuous.

Part 2:

$$\partial_yW = \beta/\bigl(\theta(1 + \eta x^\delta + \beta y)\bigr) \le \beta/\theta,$$

with values arbitrarily close to $\beta/\theta$ as $x, y \to 0$.

Part 3: suppose such a $\varphi$ exists. For $x \in X$ and $n \ge 1$, $W(x_n, 0) = W(\pi\sigma^nx, 0) \le M\varphi(\sigma^nx)$ and
$\alpha^n\varphi(\sigma^nx) \le \chi^n\varphi(x)$, so $\alpha^nW(x_n, 0) \le M\chi^n\varphi(x)$. At $x = a\mathbf 1$ with $a > 0$ this reads $W(a, 0) \le M(\chi/\alpha)^n\varphi(a\mathbf 1)$
for all $n$; since $\alpha \ge 1 > \chi$, the right side tends to $0$, contradicting $W(a, 0) > 0$. $\square$

The source states this example as its Remark 4.3, with the argument for part 3. Its further
example of Thompson aggregators of the form $(x^\eta + \beta y^\sigma)^{1/\rho}$ (Remark 4.1) is not stated here.

## Depends on

- [Thompson aggregator and recursive utility](thompson-aggregator-and-recursive-utility.md)
- [Existence and uniqueness of recursive utility for Thompson aggregators](existence-and-uniqueness-of-recursive-utility-for-thompson-aggregators.md)

## Proof depends on

None.

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Section 4, Remarks 4.1 and 4.3 (printed pp.1134, 1136–1137).
