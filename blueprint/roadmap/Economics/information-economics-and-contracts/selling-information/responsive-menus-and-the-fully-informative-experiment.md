# Responsive menus and the fully informative experiment

In [selling experiments](selling-experiments-to-a-privately-informed-buyer.md):

1. for every incentive compatible and individually rational mechanism there is a responsive, incentive compatible and individually rational mechanism with the same price and the same outcome for every type;
2. if a menu is optimal, then adding to it the fully informative experiment $\bar E$, at the price $\bar t = \sup(\{t(E) : E \in \mathcal M,\ t(E) \le M\} \cup \{0\})$ with $M = \max_\theta V(\bar E, \theta)$, gives an optimal menu.

## Proof

For 1, fix $\theta$, write $E(\theta) = (S, \pi)$, and merge the signals by the action $\theta$ takes: let $\pi'_{ij} = \sum_{k : \alpha_\theta(s_k) = a_j}\pi_{ik}$ and $\alpha'_\theta(s_j) = a_j$. For each $k$ with $\alpha_\theta(s_k) = a_j$, $\sum_i\theta_i\pi_{ik}u_{ij} \ge \sum_i\theta_i\pi_{ik}u_{ij'}$ for all $j'$, trivially if $s_k$ has probability $0$ under $\theta$; summing over these $k$ shows that $a_j$ is optimal for $\theta$ after $s_j$, so the new mechanism is responsive. The state-action distribution of $\theta$ is unchanged, hence so is its outcome, and

$$
V(E'(\theta), \theta) = \sum_j\sum_i\theta_i\pi'_{ij}u_{ij} - u(\theta) = V(E(\theta), \theta).
$$

For any other type $\theta'$,

$$
\max_{j'}\sum_i\theta'_i\pi'_{ij}u_{ij'} \le \sum_{k : \alpha_\theta(s_k) = a_j}\max_{j'}\sum_i\theta'_i\pi_{ik}u_{ij'}
$$

because a maximum of sums is at most the sum of maxima, so $V(E'(\theta), \theta') \le V(E(\theta), \theta')$. Prices are unchanged, so individual rationality is preserved and every incentive constraint is weakly relaxed.

For 2, every experiment's value is at most that of $\bar E$: for each $k$ and $j$,

$$
\sum_i\theta_i\pi_{ik}u_{ij} \le \sum_i\theta_i\pi_{ik}\max_{j'}u_{ij'},
$$

and summing over $k$ gives

$$
V(E, \theta) \le \sum_i\theta_i\max_ju_{ij} - u(\theta) = V(\bar E, \theta).
$$

Hence a purchase at a price above $M$ is never optimal, and every price paid under a choice rule for $\mathcal M$ is at most $\bar t$. Fix such a choice rule and let $U(\theta) = \max(0, \sup_{E \in \mathcal M}(V(E, \theta) - t(E)))$, which is lower semicontinuous, as a supremum of continuous functions of $\theta$, and so Borel. On the Borel set where $V(\bar E, \theta) - \bar t > U(\theta)$ let the type buy $\bar E$, and elsewhere keep its choice. This is a choice rule for the enlarged menu, and every type pays at least as much as before, so the enlarged menu's revenue is at least that of $\mathcal M$; as $\mathcal M$ is optimal, so is the enlarged menu.

## Depends on

- [Selling experiments to a privately informed buyer](selling-experiments-to-a-privately-informed-buyer.md)

## Proof depends on

None beyond the definitions linked under Depends on.

## Sources

- D. Bergemann, A. Bonatti and A. Smolin, "The design and price of information", *American Economic Review* 108(1) (2018), 1–49, <https://doi.org/10.1257/aer.20161079>: Section II.B, Proposition 1 (Responsive Menus) with its proof in the Appendix, and Section II.C, part (i) of Proposition 2 (Optimal Experiments). The page states part (i) of Proposition 2 as the addition of $\bar E$ to an optimal menu at a price no lower than any price paid.
