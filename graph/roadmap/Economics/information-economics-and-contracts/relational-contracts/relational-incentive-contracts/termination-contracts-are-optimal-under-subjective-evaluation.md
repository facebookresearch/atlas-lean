# Termination contracts are optimal under subjective evaluation

Modify [relational contracts](relational-contracts-between-a-principal-and-an-agent.md) as follows: the agent's cost $c : [0, \bar e] \to \mathbb{R}$ is the same every period, the agent's action $e_t$ is private, and the principal privately observes $y_t$ and then sends a report $m_t$ in a large set $\mathcal M$; compensation consists of a base payment $w_t \in \mathbb{R}$ and an adjustment $b_t : \mathcal M \to \mathbb{R}$. Assume, as for [moral hazard](optimal-relational-contracts-under-moral-hazard-pay-two-levels.md), that effort is a continuous choice in $[0, \bar e]$ with $c' , c'' > 0$, that the density $f(y \mid e)$ of $F(y \mid e)$ has the monotone likelihood ratio property, and that $F(y \mid e = c^{-1}(x))$ is convex in $x$, where $c^{-1}$ inverts $c$. A contract has the *full review property* if after any history up to $t$ and compensation offer at $t$, any two outputs $y_t \ne y_t'$ lead to distinct reports $m_t \ne m_t'$. A *termination contract* is one in which, in every period in which trade occurs, $W_t = w + b(y_t)$, $e_t = e$ and $m_t = y_t$, and trade continues beyond $t$ with probability $\alpha(y_t)$ and otherwise ceases forever, for some $w \in \mathbb{R}$, $b : \mathcal Y \to \mathbb{R}$, $e \in [0, \bar e]$ and $\alpha : \mathcal Y \to [0, 1]$. Then:

1. if an optimal full review contract exists, a termination contract achieves the same expected surplus;
2. an optimal termination contract has a one-step form: for some $e \le e^{FB}$ and threshold $\hat y$, if $y_t < \hat y$ then $W_t = w$ and the relationship terminates, and if $y_t \ge \hat y$ then $W_t = w + b$ and the relationship continues, with $w = \bar u + c(e) + k$ and $b = \frac{\delta}{1 - \delta}(s - \bar s - k)$ for some $k \in [0, s - \bar s]$, where the expected surplus is

$$
s = \bar s + \frac{(1 - \delta)\,\mathbb{E}[y - c - \bar s \mid e]}{1 - \delta[1 - F(\hat y \mid e)]}.
$$

## Depends on

- [Relational contracts between a principal and an agent](relational-contracts-between-a-principal-and-an-agent.md)

## Proof depends on

None.

## Sources

- J. Levin, "Relational incentive contracts", *American Economic Review* 93(3) (2003), 835–857: Section IV, the subjective performance model, Definition 2 and Theorem 7, with the proof in the Appendix. The source writes $c$ for $c(e)$ in the surplus formula and maintains the assumptions on costs and output of Section III.B, which this page states.
