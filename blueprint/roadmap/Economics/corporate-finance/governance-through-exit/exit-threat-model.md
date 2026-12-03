# Exit by an informed large shareholder as a disciplining device

There are three periods. In period $0$ a manager $M$ decides whether to take an action, $\tilde a \in \{0, 1\}$. Without the action the firm is worth $\nu$, which is common knowledge. The action's effect $\tilde\delta \ge 0$ has a continuous distribution with support $[0, \bar\delta]$, where $\bar\delta > 0$ may be infinite; $M$ observes $\tilde\delta$ before deciding.

- In *Model B* the action is bad for shareholders: it lowers firm value to $\nu - \tilde\delta$ and gives $M$ a private benefit $\beta > 0$.
- In *Model G* the action is good for shareholders: it raises firm value to $\nu + \tilde\delta$ and costs $M$ a private cost $\beta > 0$.

$\beta$ is fixed and known. $M$'s compensation is $\omega_1 P_1 + \omega_2 P_2$ with $\omega_1, \omega_2 > 0$, where $P_1$ and $P_2$ are the firm's prices in periods $1$ and $2$, set by risk-neutral competitive market makers from public information; $\tilde a$ and $\tilde\delta$ become public in period $2$. It is assumed that $\beta/\omega_2 < \bar\delta$.

A large shareholder $L$ privately observes $\tilde a$ in period $1$ (*action-only monitoring*; no investor observes $\tilde\delta$ before period $2$). With probability $\theta \in (0, 1)$, independent of her information, $L$ must sell her whole stake in period $1$ for liquidity reasons; otherwise she sells exactly when the expected firm value given her information is below the price at which she would exit, which reflects the information in her sale. Ties are broken toward taking the action and toward selling. The equilibrium concept is Bayesian Nash equilibrium. Without $L$, $M$ takes the action if and only if $\tilde\delta \le \beta/\omega_2$ in Model B and if and only if $\tilde\delta \ge \beta/\omega_2$ in Model G: without $L$, $P_1$ does not depend on the action, so in Model B acting gives $\beta + \omega_2(\nu - \tilde\delta)$ against $\omega_2\nu$, with ties toward acting, and symmetrically in Model G acting gives $\omega_2(\nu + \tilde\delta) - \beta$ against $\omega_2\nu$. An equilibrium with $L$ is *disciplining* when $L$'s presence lowers the expected agency cost, which is $\mathbb{E}(\tilde\delta\tilde a)$ in Model B and $\mathbb{E}(\tilde\delta(1 - \tilde a))$ in Model G.

## Depends on

No page of this wiki. The definition uses only standard objects: a continuous distribution on an interval, conditional expectations and competitive pricing by expected value.

## Proof depends on

None: this page is a definition and has no proof.

## Sources

- A. R. Admati and P. Pfleiderer, "The “Wall Street Walk” and Shareholder Activism: Exit as a Form of Voice", *Review of Financial Studies* 22(7):2645–2685, 2009, [doi:10.1093/rfs/hhp037](https://doi.org/10.1093/rfs/hhp037), Section 1 (the general model and the definition of disciplining, non-disciplining and dysfunctional equilibria) and Section 2 (action-only monitoring); locators refer to the Stanford research paper version of July 2007 marked as forthcoming in the journal.
