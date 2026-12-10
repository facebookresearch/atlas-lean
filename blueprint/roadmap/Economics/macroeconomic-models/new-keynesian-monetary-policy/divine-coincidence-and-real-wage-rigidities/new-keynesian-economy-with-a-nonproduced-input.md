# New Keynesian economy with a nonproduced input

Monopolistically competitive firms with demand elasticity $\epsilon > 1$ produce with the [Cobb–Douglas production function](../../../producer-theory/cobb-douglas-cost-function/cobb-douglas.md)
$Y = M^\alpha N^{1-\alpha}$, $\alpha \in [0, 1)$, from a nonproduced
input in exogenous supply $M$ and labour $N$; lower-case letters are logarithms, and the log price markup is $\mu_p = \log(\epsilon/(\epsilon-1))$.
Real marginal cost is $mc = w - (y - n) - \log(1-\alpha)$. Households have period utility $\log C - e^{\xi}N^{1+\varphi}/(1+\varphi)$, $\varphi \ge 0$, with discount factor
$\beta \in (0, 1)$, so $mrs = c + \varphi n + \xi$, and goods market clearing gives $c = y$. The *first-best* allocation (competitive markets,
$w = mpn = mrs$) has $(1+\varphi)n_1 = \log(1-\alpha) - \xi$ and $y_1 = \alpha m + (1-\alpha)n_1$. The *second-best* (flexible-price) allocation has
$mc + \mu_p = 0$ with the wage-setting condition in force. With Calvo pricing (a fraction $\theta \in (0, 1)$ of firms keeps its price each period, so $\lambda > 0$ below),
the model's inflation equation, which the source takes as the log-linear approximation near the zero-inflation steady state, is
$\pi = \beta\mathbb{E}\pi_{+1} + \lambda(mc + \mu_p)$ with $\lambda = \theta^{-1}(1-\theta)(1-\beta\theta)$.

## Depends on

- [Cobb–Douglas production function](../../../producer-theory/cobb-douglas-cost-function/cobb-douglas.md)

## Proof depends on

None.

## Sources

- O. Blanchard and J. Galí, "Real wage rigidities and the New Keynesian model", *Journal of Money, Credit and Banking* 39(s1):35–65, 2007, <https://doi.org/10.1111/j.1538-4616.2007.00015.x>, Section 1: equations (2)–(11) and (13).
