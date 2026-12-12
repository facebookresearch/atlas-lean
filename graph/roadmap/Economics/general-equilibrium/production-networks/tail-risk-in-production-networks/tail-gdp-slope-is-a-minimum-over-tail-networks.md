# The tail slope of GDP is a minimum over tail networks

Take the [nested CES production network economy](nested-ces-production-network-economy.md) with $\sigma_i < 1$ for every $i$, and let $\lambda(\theta)$ be the slope in [log GDP approaches a linear asymptote](log-gdp-approaches-a-linear-asymptote.md). A *tail network* is an $N \times N$ matrix $M$ whose row $i$ has a single entry $1$, in a column $j$ with $A_{i,j} > 0$, and zeros elsewhere; there are finitely many. For each tail network let

$$D_M^{\top} = \beta^{\top}(I - \alpha M)^{-1}.$$

**Theorem.** For every $\theta \in \mathbb{R}^N$,

$$\lambda(\theta) = \min_M D_M^{\top}\theta,$$

the minimum over all tail networks. Consequently $\lambda(\theta) \le -\lambda(-\theta)$.

**Proof.** Each row of $\alpha M$ is nonnegative and sums to $\alpha < 1$, so $I - \alpha M$ is invertible and $\varphi_M = -(I - \alpha M)^{-1}\theta$ is the unique solution of $\varphi_M = -\theta + \alpha M\varphi_M$. This is the recursion of [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md) for the economy in which unit $i$ uses only the input $j$ selected in row $i$ of $M$, whose operator is $f_M(\psi) = M\psi$. The operator $f$ of the given economy has

$$f_i(\psi) = \max_{l \in S_i}\psi_l \ge (M\psi)_i,$$

so [larger recursion operators give larger slopes](larger-recursion-operators-give-larger-slopes.md) gives $\varphi(\theta) \ge \varphi_M$ for every tail network $M$. Choose $M^*$ selecting in row $i$ an input $j \in S_i$ with $\varphi_j(\theta) = \max_{l \in S_i}\varphi_l(\theta)$. Then $\varphi(\theta) = -\theta + \alpha M^*\varphi(\theta)$, so $\varphi(\theta) = \varphi_{M^*}$. Since $\beta \ge 0$, $\beta^{\top}\varphi(\theta) \ge \beta^{\top}\varphi_M$ for every $M$, with equality at $M^*$, and

$$\lambda(\theta) = -\beta^{\top}\varphi(\theta) = \min_M \bigl(-\beta^{\top}\varphi_M\bigr) = \min_M D_M^{\top}\theta.$$

For the last claim, let $M$ attain the minimum at $\theta$. Then $\lambda(-\theta) \le D_M^{\top}(-\theta) = -\lambda(\theta)$. ∎

## Depends on

- [Nested CES production network economy](nested-ces-production-network-economy.md)
- [Log GDP approaches a linear asymptote](log-gdp-approaches-a-linear-asymptote.md)

## Proof depends on

- [The tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md)
- [Larger recursion operators give larger slopes](larger-recursion-operators-give-larger-slopes.md)

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 5.1.1, Proposition 4 with equation (18) and the sentence after it, and Appendix A.3, the restricted networks $A_k$ and (49)–(52). Locators are to the published article: pages 2101 and 2118–2119.
