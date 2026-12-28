# Vieille's weak approachability theorem

In the setting of [weak approachability](weak-approachability.md), with finite nonempty action sets $A$ and $B$, a vector payoff $g : A \times B \to \mathbb{R}^k$ and the $n$-stage repeated games in which both players observe past actions, every closed set $C \subseteq \mathbb{R}^k$ can be [weakly approached](weak-approachability.md) by player 1 or [weakly excluded](weak-excludability.md) by player 2: at least one of the following holds.

1. for every $\varepsilon > 0$ there is $N$ such that for every $n \ge N$ player 1 has a strategy $\sigma_n$ in the $n$-stage game with $\mathbb{E}_{\sigma_n, \tau}[d(\bar g_n, C)] \le \varepsilon$ for every strategy $\tau$ of player 2;
2. there is $\delta > 0$ such that, with $C^\delta = \{ z \in \mathbb{R}^k : d(z, C) \ge \delta \}$, for every $\varepsilon > 0$ there is $N$ such that for every $n \ge N$ player 2 has a strategy $\tau_n$ in the $n$-stage game with $\mathbb{E}_{\sigma, \tau_n}[d(\bar g_n, C^\delta)] \le \varepsilon$ for every strategy $\sigma$ of player 1.

## Depends on

- [Weak approachability](weak-approachability.md)
- [Weak excludability](weak-excludability.md)

## Proof depends on

- [Value of the differential game of cumulated payoffs](value-of-the-cumulated-payoff-differential-game.md)
- [The n-stage games approximate the differential game of cumulated payoffs](n-stage-games-approximate-the-differential-game.md)

## Sources

- V. Perchet, *Approachability, regret and calibration: implications and equivalences*, Journal of Dynamics and Games 1(2) (2014), 181–254; numbering and pages of arXiv:1301.2663v1: Theorem 1.9 with its proof sketch, p. 28, which follows Vieille's proof. In the statement of Theorem 1.9 the second alternative is printed as weak approachability where weak excludability is meant, as the preceding sentence, which asks whether every closed set is of one of the two kinds, shows. <https://arxiv.org/abs/1301.2663v1>
- V. Perchet and M. Quincampoix, *A differential game on Wasserstein space. Application to weak approachability with partial monitoring*, Journal of Dynamics and Games 6(1) (2019), 65–85; numbering and pages of arXiv:1811.04575v1: Proposition 2, p. 2, credited to Vieille, and Theorem 11 with its proof, pp. 10–11, a different proof (§1.5, p. 6) in a variant where the players choose and observe points of convex compact sets and the stage outcome is bilinear. <https://arxiv.org/abs/1811.04575v1>
- Original result: N. Vieille, *Weak approachability*, Mathematics of Operations Research 17(4) (1992), 781–791, as credited by Perchet, p. 28, who reports that it answers a question raised by Blackwell (not read; unverified). <https://doi.org/10.1287/moor.17.4.781>
