# Responsive menus and the fully informative experiment

In [selling experiments](selling-experiments-to-a-privately-informed-buyer.md):

1. for every incentive compatible and individually rational mechanism there is a responsive, incentive compatible and individually rational mechanism with the same price and the same outcome for every type;
2. the fully informative experiment $\bar E$ is part of an optimal menu.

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

For 2, see the source's proof of Proposition 2(i) (adding $\bar E$ at a price no lower than any price paid preserves optimality).

## Depends on

- [Selling experiments to a privately informed buyer](selling-experiments-to-a-privately-informed-buyer.md)

## Proof depends on

None beyond the definitions linked under Depends on.

## Sources

- D. Bergemann, A. Bonatti and A. Smolin, "The design and price of information", *American Economic Review* 108(1) (2018), 1–48, <https://doi.org/10.1257/aer.20161079>: Section II.B, Proposition 1 (Responsive Menus) with its proof in the Appendix, and Section II.C, part (i) of Proposition 2 (Optimal Experiments).
