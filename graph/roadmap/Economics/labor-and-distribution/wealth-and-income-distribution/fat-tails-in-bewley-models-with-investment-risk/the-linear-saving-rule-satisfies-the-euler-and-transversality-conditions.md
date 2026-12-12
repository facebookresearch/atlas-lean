
# The linear saving rule satisfies the Euler and transversality conditions

In the problem without earnings of the [income fluctuation problem with capital income risk](income-fluctuation-problem-with-capital-income-risk.md), under (A1), let

$$\varphi = 1 - \mu = 1 - \bigl(\beta\, \mathbb E R^{1-\gamma}\bigr)^{1/\gamma} \in (0, 1).$$

Then the plan $c_t = \varphi a_t$, $a_{t+1} = R_{t+1} \mu a_t$, from any $a_0 > 0$, satisfies the Euler equation with equality,

$$u'(c_t) = \beta\, \mathbb E_t\bigl[R_{t+1}\, u'(c_{t+1})\bigr],$$

and the transversality condition $\lim_{t \to \infty} \mathbb E\bigl[\beta^t u'(c_t)\, a_t\bigr] = 0$.

## Depends on

- [Income fluctuation problem with capital income risk](income-fluctuation-problem-with-capital-income-risk.md)

## Proof depends on

The proof is a direct computation; it cites no outside theorem.

By (A1), $0 < \mu < 1$, so $\varphi \in (0, 1)$ and $c_t < a_t$.

*Euler equation.* $u'(c) = c^{-\gamma}$, and $c_{t+1} = \varphi R_{t+1} \mu a_t$. So

$$\beta\, \mathbb E_t[R_{t+1} c_{t+1}^{-\gamma}] = \beta (\varphi \mu a_t)^{-\gamma}\, \mathbb E R^{1-\gamma} = (\varphi a_t)^{-\gamma}\, \mu^{-\gamma}\, \beta\, \mathbb E R^{1-\gamma} = (\varphi a_t)^{-\gamma},$$

since $\mu^\gamma = \beta\, \mathbb E R^{1-\gamma}$.

*Transversality.* $a_t = a_0 \mu^t \prod_{k=1}^t R_k$, so by independence

$$\mathbb E[\beta^t u'(c_t)\, a_t] = \varphi^{-\gamma} \beta^t\, \mathbb E a_t^{1-\gamma} = \varphi^{-\gamma} a_0^{1-\gamma} \bigl(\beta \mu^{1-\gamma}\, \mathbb E R^{1-\gamma}\bigr)^t = \varphi^{-\gamma} a_0^{1-\gamma} \mu^t \to 0.$$

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The wealth distribution in Bewley economies with capital income risk", *Journal of Economic Theory* 159:489–515, 2015, <https://doi.org/10.1016/j.jet.2015.07.013> (version read: the published article, from the Internet Archive capture of 16 September 2026 of the co-author's former link, <https://shenghaozhu.weebly.com/uploads/2/3/0/5/23050810/benhabibbisinzhu2015.pdf>): Section 3.1, Proposition 1 and (3) (p. 494), and Appendix A, (16) (pp. 505–506). That the plan is optimal is stated on [a separate page](the-linear-saving-rule-is-optimal-without-earnings.md).
