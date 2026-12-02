# Imitation economy with heterogeneous firms

Time is discrete. A representative consumer with discount factor $\beta$ and utility $\sum_t\beta^t u(Y_t)$ consumes aggregate
output, so $1/(1 + r_t) = \beta u'(Y_{t+1})/u'(Y_t)$. A unit mass of risk-neutral firms have productivities $z$ with
cross-sectional CDF $F_t$ and $m_t = \min\operatorname{supp}F_t$; a producing firm produces $z$. Each period a firm either
produces, or forgoes production and enters the next period with a productivity drawn from $F_t$ conditional on
$z \ge m_{t+1}$ (imitating a producer):

$$V_t(z) = \max\Bigl\{z + \tfrac{1}{1 + r_t}V_{t+1}(z),\ \tfrac{1}{1 + r_t}\int V_{t+1}(z')\,dF_t(z' \mid z' \ge m_{t+1})\Bigr\}.$$

Optimal behaviour is a reservation productivity. Indeed $V_{t+1}$ is nondecreasing in $z$: a firm with productivity $z' > z$ can follow
any plan available to $z$ (imitating at the same dates, with the same draws) and produces at least as much in every period. So the value of
producing, $z + V_{t+1}(z)/(1 + r_t)$, is strictly increasing in $z$, while the value of imitating does not depend on $z$; hence the firms that
imitate are those below a threshold $\hat m_t$. Producers keep $z \ge \hat m_t$ and imitators draw from $F_t$ conditional on $z' \ge m_{t+1}$, so in a
rational-expectations equilibrium the threshold is $\hat m_t = m_{t+1}$, the new minimum of the support. The mass $F_t(m_{t+1})$ below it is
redistributed in proportion to $f_t$ on $[m_{t+1}, \infty)$, so $f_{t+1} = f_t/(1 - F_t(m_{t+1}))$ there, and by induction the density evolves by truncation,
$f_t(z) = f_0(z)/(1 - F_0(m_t))$ on $[m_t, \infty)$. Output is $Y_t = \int_{m_{t+1}}^\infty z\,dF_t(z)$.

A *competitive equilibrium* is $F_0$ with sequences $(m_t, V_t, r_t)_{t\ge0}$ such that, given $(r_t)$, the $m_{t+1}$ are the
reservation productivities of the firm problem with value functions $V_t$, and given $(m_t)$, the $r_t$ satisfy the consumer's
condition. A sequence $(F_t, m_t)$ is *scale invariant* if $F_t(\tilde z m_t)$ is the same for all $t$ and $\tilde z \ge 1$.
A *balanced-growth competitive equilibrium* is a competitive equilibrium with a constant $g > 1$ such that
$\operatorname{supp}F_0 = [m_0, \infty)$, $(F_t, m_t)$ is scale invariant, and $Y_{t+1} = gY_t$ for all $t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Perla and C. Tonetti, "Equilibrium imitation and growth", *Journal of Political Economy* 122(1):52–76, 2014, <https://doi.org/10.1086/674362>, Section II.A–D: equations (1)–(5) and Definitions 1–3.
