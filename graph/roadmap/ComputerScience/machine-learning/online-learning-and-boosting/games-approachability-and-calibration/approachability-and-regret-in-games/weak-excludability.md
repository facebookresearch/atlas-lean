# Weak excludability

In the setting of [weak approachability](weak-approachability.md), with finite nonempty action sets $A$ and $B$, a vector payoff $g : A \times B \to \mathbb{R}^k$ and the distance $d(z, C) = \inf_{w \in C} \lVert z - w \rVert$ (equal to $+\infty$ when $C$ is empty), let $C \subseteq \mathbb{R}^k$ be a closed set. For $\delta > 0$ let $C^\delta = \{ z \in \mathbb{R}^k : d(z, C) \ge \delta \}$, the complement of the open $\delta$-neighbourhood $\{ z : d(z, C) < \delta \}$ of $C$; it is a closed set. The set $C$ is called weakly excludable by player 2 when some $\delta > 0$ makes $C^\delta$ [weakly approachable](weak-approachability.md) by player 2: for each $\varepsilon > 0$ there is $N$ such that for all $n \ge N$ player 2 has a strategy $\tau_n$ in the $n$-stage game with the following property: against any $n$-stage strategy $\sigma$ of player 1,

$$
\mathbb{E}_{\sigma, \tau_n}\bigl[ d(\bar g_n, C^\delta) \bigr] \le \varepsilon .
$$

## Depends on

- [Weak approachability](weak-approachability.md)

## Proof depends on

None.

## Sources

- V. Perchet, *Approachability, regret and calibration: implications and equivalences*, Journal of Dynamics and Games 1(2) (2014), 181–254; numbering and pages of arXiv:1301.2663v1: §1.1, p. 5, for the open $\delta$-neighbourhood $E^\delta$ of a closed set $E$; Definition 1.6, p. 28, for weak excludability: for some $\delta > 0$, Nature can weakly approach the set of points at distance at least $\delta$ from $E$. <https://arxiv.org/abs/1301.2663v1>
