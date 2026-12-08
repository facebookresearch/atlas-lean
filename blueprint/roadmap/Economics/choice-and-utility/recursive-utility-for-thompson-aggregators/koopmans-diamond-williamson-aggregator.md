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

The source states this example as its Remark 4.3, with the argument for part 3. Its further
example of Thompson aggregators of the form $(x^\eta + \beta y^\sigma)^{1/\rho}$ (Remark 4.1) is not stated here.

## Depends on

- [Thompson aggregator and recursive utility](thompson-aggregator-and-recursive-utility.md)
- [Existence and uniqueness of recursive utility for Thompson aggregators](existence-and-uniqueness-of-recursive-utility-for-thompson-aggregators.md)

## Proof depends on

None.

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Section 4, Remarks 4.1 and 4.3 (printed pp.1134, 1136–1137).
