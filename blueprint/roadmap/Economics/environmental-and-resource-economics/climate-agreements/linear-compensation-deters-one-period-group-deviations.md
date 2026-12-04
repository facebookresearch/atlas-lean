# Linear compensation deters one-period group deviations

Consider the [linear compensation strategy](linear-compensation-strategy.md) in the repeated public good game of Heitzig, Lessmann and Zou, with cost sensitivity $\gamma^\star = \gamma(Q^\star)$ and group marginal benefits $\beta_G = \sum_{i \in G} f_i'(Q^\star)$ at the target.

**Theorem.** If the compensation factor satisfies

$$
\alpha > \frac{n}{\gamma^\star \delta} \max_{G} \frac{\gamma^\star - \beta_G}{n - |G|},
$$

the maximum taken over groups $G$ of fewer than $n$ players, then no group of players profits from deviating from its liabilities for one period, whatever the current liabilities. If all players have the same benefit function and $\gamma^\star \le \sum_i f_i'(Q^\star)$, then $\alpha > 1/\delta$ suffices.

*Proof sketch.* If a group $G$ falls short of its joint liability by $x > 0$ in some period, its joint payoff that period rises by at most $x(\gamma^\star - \beta_G)$. The other players comply, so its joint shortfall is $x$ and the mean shortfall is $x/n$; hence its joint liability next period rises by at least $\alpha x (n - |G|)/n$, raising its costs by at least $\gamma^\star$ times that amount. Discounted by $\delta$, this exceeds the gain under the bound on $\alpha$. Contributing more than the liability is never rewarded, because excesses are not counted. For the last clause: with equal benefit functions, $\beta_G = |G| \sum_i f_i'(Q^\star)/n \ge |G|\gamma^\star/n$, so $\gamma^\star - \beta_G \le \gamma^\star (n - |G|)/n$ and the bound is at most $1/\delta$. The hypothesis $\gamma^\star \le \sum_i f_i'(Q^\star)$ is stated here because the model page does not imply it; the source's cost-sharing rules ($\gamma = g(Q)/Q$ or $\gamma = g'(Q)$) satisfy it at the optimum.

## Depends on

- [Linear compensation strategy in repeated public good games](linear-compensation-strategy.md)

## Proof depends on

None.

## Sources

- J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games", *Proceedings of the National Academy of Sciences* 108(38):15739–15744, 2011, <https://doi.org/10.1073/pnas.1106265108>; authors' final draft as accepted for publication in PNAS on 25 July 2011, hosted by the authors' institute (article page = PDF page − 1): "Results", equations [2]–[5] and the one-period deviation argument, p. 4. The multi-period and renegotiation claims are not stated on this page.
