# Classification of finite partial-monitoring games

Bartók, Foster, Pál, Rakhlin and Szepesvári classified finite non-degenerate partial monitoring games against stochastic opponents into four categories with minimax regret zero, order square root of T, order T to the two thirds, or linear.

**Theorem (Bartók–Foster–Pál–Rakhlin–Szepesvári, 2014).** A finite partial monitoring game is given by $N \ge 1$ actions, $M \ge 1$ outcomes, a loss matrix $L \in \mathbb{R}^{N \times M}$ and a feedback matrix $H$ with entries in a finite alphabet; in each round the learner chooses an action $I_t$, the opponent's outcome $J_t$ is drawn i.i.d. from an unknown distribution $p$ on $[M]$ (stochastic opponent), the learner suffers $L_{I_t, J_t}$ and observes only $H_{I_t, J_t}$. Call the game trivial if some action is optimal for every $p$. For non-degenerate games (no degenerate actions, as defined in the source), the minimax expected regret $R_T$ satisfies exactly one of the following:

1. $R_T = 0$ if the game is trivial;
2. $R_T = \tilde\Theta(\sqrt T)$ if the game is nontrivial and locally observable;
3. $R_T = \Theta(T^{2/3})$ if the game is globally observable but not locally observable;
4. $R_T = \Theta(T)$ if the game is not globally observable,

where $\tilde\Theta$ hides logarithmic factors and the constants depend on the game. Global observability means that for every pair of actions the difference of their loss vectors lies in the span of the signal matrices of all actions; local observability requires this for every pair of neighbouring actions using only their own signal matrices.

## Expansion

The cell decomposition of the probability simplex into regions where each action is optimal defines the neighbouring pairs. Upper bounds: for locally observable games, the CBP algorithm estimates loss differences between neighbouring actions from their own feedback and eliminates actions with confidence widths of order $\sqrt{\log T/t}$, giving $\tilde O(\sqrt T)$; for globally observable games, an explore-then-exploit scheme estimates all needed loss differences using all actions, giving $O(T^{2/3})$. Lower bounds: if a neighbouring pair is not locally observable, two outcome distributions indistinguishable by the pair's feedback force exploration through other actions, giving $\Omega(T^{2/3})$; without global observability, two distributions are indistinguishable under all feedback but have different optimal actions, giving linear regret. Degenerate games are excluded because their cell structure breaks the neighbourhood argument (this gap was closed later by Lattimore and Szepesvári).

Key unstated prerequisites needed before this node is ready for formalization:

- Finite partial monitoring games, the cell decomposition and neighbouring actions.
- Local and global observability conditions via signal matrices.
- Confidence-based elimination (CBP) and change-of-measure lower bounds for partial monitoring.

## Depends on

- [Estimation-to-decisions meta-algorithm](estimation-to-decisions.md)

## Proof depends on

- [Estimation-to-decisions meta-algorithm](estimation-to-decisions.md)
- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../online-learning-and-boosting/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Sources

- G. Bartók, D. P. Foster, D. Pál, A. Rakhlin and Cs. Szepesvári, "Partial monitoring—classification, regret bounds, and algorithms", Mathematics of Operations Research 39(4) (2014), 967–997, [doi:10.1287/moor.2014.0663](https://doi.org/10.1287/moor.2014.0663) (classification theorem for non-degenerate games against stochastic opponents).
