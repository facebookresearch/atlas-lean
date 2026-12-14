# Free boundary problem for the shadow price

For the [Merton problem with proportional transaction costs](merton-problem-with-proportional-transaction-costs.md), assume $0 < \mu < \sigma^2$ and set $\underline C = \log(1 - \underline\lambda)$ and $\bar C = \log(1 + \bar\lambda)$. There are $\underline\beta < \bar\beta$ and a strictly decreasing $g : [\underline\beta, \bar\beta] \to [\underline C, \bar C]$ solving

$$g'' = \Big(-\frac{2\mu}{\sigma^2} + \frac{2}{1 + e^{-y}}\Big) + \Big(\frac{4\mu}{\sigma^2} - \frac{2}{1 + e^{-y}} - 1 - \frac{2\delta}{\sigma^2}(1 + e^y)\Big)g' + \Big(-\frac{2\mu}{\sigma^2} + 1 + \frac{4\delta}{\sigma^2}(1 + e^y)\Big)(g')^2 - \frac{2\delta}{\sigma^2}(1 + e^y)(g')^3$$

on $[\underline\beta, \bar\beta]$, with $g(\underline\beta) = \bar C$, $g(\bar\beta) = \underline C$ and $g'(\underline\beta) = g'(\bar\beta) = 0$.

## Depends on

- [Merton problem with proportional transaction costs](merton-problem-with-proportional-transaction-costs.md)

## Proof route

Start the equation at $\underline\beta_\Delta = y_0 - \Delta$, where $y_0 = -\log(\sigma^2/\mu - 1)$ solves $2/(1 + e^{-y}) = 2\mu/\sigma^2$, with $g = \bar C$ and $g' = 0$. The cubic structure of the right side keeps $g'$ in a bounded interval, so the solution does not explode, and a comparison argument produces a first later zero $\bar\beta_\Delta$ of $g'$, with $g$ strictly decreasing in between. The terminal value $g(\bar\beta_\Delta)$ tends to $\bar C$ as $\Delta \to 0$, and a continuity argument in $\Delta$ shows that every value below $\bar C$ is attained, so a suitable $\Delta$ achieves $g(\bar\beta_\Delta) = \underline C$.

## Sources

- J. Kallsen and J. Muhle-Karbe, "On using shadow prices in portfolio optimization with transaction costs", *The Annals of Applied Probability* 20(4):1341–1358, 2010, <https://doi.org/10.1214/09-AAP648>, read from the IMS electronic reprint arXiv:1010.4989v1, which differs from the original only in pagination and typographic detail: Section 3, (3.15)–(3.16); Section 4, the standing assumption (4.1) and Proposition 4.2 with its proof.
