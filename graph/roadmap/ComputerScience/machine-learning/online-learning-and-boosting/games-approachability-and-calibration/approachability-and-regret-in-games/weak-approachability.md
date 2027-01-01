# Weak approachability

Let $A$ and $B$ be finite nonempty sets of actions of player 1 and player 2, and let $g : A \times B \to \mathbb{R}^k$ be a vector payoff. For $n \ge 1$, in the $n$-stage repeated game player 1 chooses an action $a_m \in A$ and player 2 an action $b_m \in B$ at each stage $m = 1, \dots, n$, and both players observe all actions played at earlier stages. A strategy $\sigma$ of player 1 in the $n$-stage game assigns to every history $h = (a_1, b_1, \dots, a_{m-1}, b_{m-1})$ with $1 \le m \le n$ (the empty history when $m = 1$) a probability distribution $\sigma(h)$ on $A$; a strategy $\tau$ of player 2 assigns to every such history a probability distribution $\tau(h)$ on $B$. Given the history $h$ before stage $m$, the actions $a_m$ and $b_m$ are drawn independently from $\sigma(h)$ and $\tau(h)$, so the pair $(\sigma, \tau)$ determines a probability distribution $\mathbb{P}_{\sigma, \tau}$ on $(A \times B)^n$, with expectation $\mathbb{E}_{\sigma, \tau}$. The average payoff is

$$
\bar g_n = \frac{1}{n} \sum_{m=1}^{n} g(a_m, b_m).
$$

For $z \in \mathbb{R}^k$ and $D \subseteq \mathbb{R}^k$, $d(z, D) = \inf_{w \in D} \lVert z - w \rVert$ is the Euclidean distance from $z$ to $D$, with $d(z, \emptyset) = +\infty$, so that the empty set is weakly approachable by neither player.

A closed set $D \subseteq \mathbb{R}^k$ is called weakly approachable by player 1 when, for each $\varepsilon > 0$, there is $N$ such that for all $n \ge N$ player 1 has a strategy $\sigma_n$ in the $n$-stage game with the following property: against any $n$-stage strategy $\tau$ of player 2,

$$
\mathbb{E}_{\sigma_n, \tau}\bigl[ d(\bar g_n, D) \bigr] \le \varepsilon .
$$

Symmetrically, $D$ is called weakly approachable by player 2 when, for each $\varepsilon > 0$, there is $N$ such that for all $n \ge N$ player 2 has a strategy $\tau_n$ in the $n$-stage game with $\mathbb{E}_{\sigma, \tau_n}[d(\bar g_n, D)] \le \varepsilon$ against any $n$-stage strategy $\sigma$ of player 1. The strategy may vary with the number $n$ of stages.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Perchet, *Approachability, regret and calibration: implications and equivalences*, Journal of Dynamics and Games 1(2) (2014), 181–254; numbering and pages of arXiv:1301.2663v1: §1.1, p. 5, for the repeated game, strategies, the probability $\mathbb{P}_{\sigma, \tau}$ and the distance $d_E$; Definition 1.6, p. 28, for weak approachability by the player against Nature, and by Nature in its definition of weak excludability, and the remark after it on the dependence of the strategy on $n$. <https://arxiv.org/abs/1301.2663v1>
