# Grossman–Stiglitz Impossibility of Informationally Efficient Markets

If information is costly and prices aggregate it perfectly, nobody is paid for acquiring it; but if nobody acquires it, prices carry no information and acquiring it pays. In the Gaussian model with constant absolute risk aversion, an equilibrium in which traders choose whether to become informed therefore fails to exist when prices are noiseless and information is cheap enough, while noise in supply restores a unique equilibrium with partially revealing prices.

## Statement

*Model.* There is a riskless asset with gross return normalized to $1$ and a risky asset with payoff $u = \theta + \varepsilon$, where $\theta \sim N(\bar{\theta}, \sigma_\theta^2)$ with $\sigma_\theta^2 > 0$, $\varepsilon \sim N(0, \sigma_\varepsilon^2)$ with $\sigma_\varepsilon^2 > 0$, and the per-capita supply of the risky asset is $x \sim N(\bar{x}, \sigma_x^2)$ with $\sigma_x^2 \ge 0$; the random variables $\theta$, $\varepsilon$, $x$ are independent. A unit mass of traders with identical initial wealth has utility $V(W) = -e^{-aW}$ of final wealth, $a > 0$. A fraction $\lambda \in [0, 1]$ of traders pays a cost $c > 0$ to observe $\theta$; the others observe only the price. Equilibrium in the asset market is a [rational expectations equilibrium](rational-expectations-information-economy.md): each trader maximizes expected utility conditional on own information and the price, and the market clears for every $(\theta, x)$.

For $\lambda \in (0, 1]$ put $w_\lambda = \theta - \frac{a \sigma_\varepsilon^2}{\lambda} (x - \bar{x})$, and let $w_0$ be uninformative about $\theta$, so that $\operatorname{Var}(u \mid w_0) = \sigma_\theta^2 + \sigma_\varepsilon^2$. Then:

1. *Price equilibrium.* For each $\lambda \in (0, 1]$ there is a rational expectations equilibrium whose price is an affine function of $w_\lambda$ with nonzero slope, and for $\lambda = 0$ there is one whose price depends on $x$ alone, with uninformed conditional mean equal to the constant prior mean $\bar{\theta}$ at every price.
2. *Value of information.* In these equilibria, with $W_I$ and $W_U$ the final wealth of an informed trader (net of $c$) and an uninformed trader,

    $$
    \frac{\mathbb{E}\, V(W_I)}{\mathbb{E}\, V(W_U)} = \gamma(\lambda), \qquad \gamma(\lambda) = e^{ac} \sqrt{\frac{\operatorname{Var}(u \mid \theta)}{\operatorname{Var}(u \mid w_\lambda)}} .
    $$

    Since $V < 0$, informed traders are better off exactly when $\gamma(\lambda) < 1$.
3. *Overall equilibrium.* An *overall equilibrium* is a $\lambda^* \in [0, 1]$ with $\gamma(\lambda^*) = 1$ if $0 < \lambda^* < 1$, $\gamma(0) \ge 1$ if $\lambda^* = 0$, and $\gamma(1) \le 1$ if $\lambda^* = 1$.
4. *Impossibility without noise.* If $\sigma_x^2 = 0$ and

    $$
    0 < c < \frac{1}{2a} \log\Bigl(1 + \frac{\sigma_\theta^2}{\sigma_\varepsilon^2}\Bigr),
    $$

    then no overall equilibrium exists: for $\lambda > 0$ the price reveals $\theta$, so $\gamma(\lambda) = e^{ac} > 1$, while $\gamma(0) < 1$.
5. *Existence and uniqueness with noise.* If $\sigma_x^2 > 0$, then $\gamma$ is continuous and strictly increasing on $[0, 1]$, so there is exactly one overall equilibrium, and for $\lambda^* > 0$ the equilibrium price is not fully revealing.

## Depends on

- [Rational Expectations Information Economy](rational-expectations-information-economy.md)

## Proof depends on

- [Rational Expectations Information Economy](rational-expectations-information-economy.md)

## Expansion

1. *Demands.* With exponential utility and Gaussian payoffs, a trader with conditional mean $m$ and variance $s^2$ of $u$ demands $(m - P)/(a s^2)$ units of the risky asset at price $P$; for informed traders $m = \theta$ and $s^2 = \sigma_\varepsilon^2$.
2. *Linear price.* Conjecture a price affine in $w_\lambda$, compute uninformed demand from the conditional distribution of $u$ given $w_\lambda$, and solve market clearing $\lambda X_I + (1 - \lambda) X_U = x$ for the coefficients; the variable $w_\lambda$ is exactly the combination of $\theta$ and $x$ that informed demand puts into the clearing condition.
3. *Expected-utility ratio.* Conditional on the price, the informed trader's expected utility involves $\mathbb{E}\exp\bigl(-(\theta - P)^2 / (2\sigma_\varepsilon^2)\bigr)$ with $\theta$ conditionally Gaussian; the Gaussian integral produces the factor $\sqrt{\sigma_\varepsilon^2 / \operatorname{Var}(u \mid w_\lambda)}$, and the cost $c$ contributes $e^{ac}$.
4. *Conditional variance.* With $k = a\sigma_\varepsilon^2 / \lambda$,

    $$
    \operatorname{Var}(u \mid w_\lambda) = \sigma_\varepsilon^2 + \frac{\sigma_\theta^2\, k^2 \sigma_x^2}{\sigma_\theta^2 + k^2 \sigma_x^2},
    $$

    which equals $\sigma_\varepsilon^2$ when $\sigma_x^2 = 0$ and, when $\sigma_x^2 > 0$, decreases strictly in $\lambda$ and tends to $\sigma_\theta^2 + \sigma_\varepsilon^2$ as $\lambda \to 0$.
5. *Conclusions.* Part 4 follows by evaluating $\gamma(0) = e^{ac} \sqrt{\sigma_\varepsilon^2 / (\sigma_\theta^2 + \sigma_\varepsilon^2)} < 1$ under the stated bound on $c$. Part 5 follows from the monotonicity in step 4 and the intermediate value theorem.

## Sources

- Sanford J. Grossman and Joseph E. Stiglitz, "On the Impossibility of Informationally Efficient Markets", *The American Economic Review* 70(3):393–408, 1980.
- Sanford J. Grossman, "On the Efficiency of Competitive Stock Markets Where Trades Have Diverse Information", *The Journal of Finance* 31(2):573–585, 1976, [doi:10.1111/j.1540-6261.1976.tb01907.x](https://doi.org/10.1111/j.1540-6261.1976.tb01907.x).
- Markus K. Brunnermeier, *Asset Pricing under Asymmetric Information*, Oxford University Press, 2001, [doi:10.1093/0198296983.001.0001](https://doi.org/10.1093/0198296983.001.0001).
