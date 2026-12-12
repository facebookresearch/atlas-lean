# A family of IPO minimizers on three actions

Fix one context, three actions $y_1,y_2,y_3$, a uniform reference policy on all three, and a behavior policy $\mu=(1/2,1/2,0)$. Fix $\tau>0$ and write $p_i=\mathbb E_{z\sim\mu}[p^*(y_i\succ z)]$ for the mean preference probability of action $y_i$ against $\mu$.

Among policies positive on $y_1$ and $y_2$, every policy $\pi=(a,b,1-a-b)$ with $a,b>0$, $a+b\leq1$, and

$$
\frac{a}{b}=\exp\!\left(\frac{p_1-p_2}{\tau}\right)
$$

is a global minimizer of the [IPO root-finding loss](../identity-preference-optimization-loss.md).

## Depends on

- [Identity preference optimization loss](../identity-preference-optimization-loss.md)

## Proof depends on

None.

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, Appendix A.2, the three-action example and its ratio condition.
