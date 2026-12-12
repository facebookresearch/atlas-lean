# Constant-bonus implementation without discounting when the low type's efficient experimentation is at least as long

Suppose $\delta = 1$ and $\bar t_H \le \bar t_L$, and let $C^H = (\bar t_H, W^H_0, l^H_{\bar t_H})$ and $C^L = (t_L, W^L_0, l^L_{t_L})$ be the optimal onetime-penalty menu of [the optimal contracts for that case](optimal-experimentation-contracts-when-the-low-type-experiments-longer.md), with $t_L \ge 1$. Then the constant-bonus contracts

$$
\big(t_L,\ W^L_0 + l^L_{t_L},\ b^L\big) \text{ with } b^L = -l^L_{t_L} > 0, \qquad \big(\bar t_H,\ W^H_0 + l^H_{\bar t_H},\ b^H\big) \text{ with } b^H = -l^H_{\bar t_H} > 0,
$$

for the low and the high type, form an optimal menu that gives both parties the same payoffs, for each type and each action plan, as $(C^H, C^L)$.

## Proof sketch

With $\delta = 1$, each onetime-penalty contract is [equivalent](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md) to the constant-bonus contract above. Equivalent contracts give both types the same payoff from every action plan, and the principal the same payoff, so the sets of optimal action plans, the values of all incentive, participation and self-selection constraints, and the principal's objective are unchanged. The constant-bonus menu is therefore feasible and attains the optimum. The bonuses are positive because the penalties $l^L_{t_L}$ and $l^H_{\bar t_H}$ are negative.

## Depends on

- [Optimal experimentation contracts without discounting when the low type's efficient experimentation is at least as long](optimal-experimentation-contracts-when-the-low-type-experiments-longer.md)

## Proof depends on

- [Optimal experimentation contracts without discounting when the low type's efficient experimentation is at least as long](optimal-experimentation-contracts-when-the-low-type-experiments-longer.md)
- [Every experimentation contract has equivalent penalty and bonus forms](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md)

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Section 6, Theorem 6; the source notes that the result follows from Theorem 5 and the proof of Proposition 1. This page gives the up-front transfers explicitly and assumes $t_L \ge 1$. Notation: this page writes $\bar t_\theta$ for the first-best stopping time of type $\theta$ and $t_\theta$ for a second-best stopping time; the source writes these as $t^\theta$ and $\bar t^\theta$. Read in the authors' accepted manuscript (Warwick Research Archive Portal record 81646, dated January 13, 2016).
