# Aggregative game and backward reply correspondence

Consider a game $\Gamma_t = ((\pi_i, S_i)_{i \in I}, t)$ with a finite set of players $I = \{1, \dots, I\}$, strategy sets $S_i \subseteq \mathbb{R}^N$, a compact product $S = \prod_i S_i$, a parameter $t \in T \subseteq \mathbb{R}^M$, and payoffs $\pi_i : S \times T \to \mathbb{R}$ that are upper semicontinuous on $S \times T$ and continuous on $S_{-i} \times T$. A function $g : S \to \mathbb{R}$ is *additively separable* if $g(s) = H\bigl(\sum_{i \in I} h_i(s_i)\bigr)$ for strictly increasing functions $H, h_1, \dots, h_I$.

- The game is *aggregative* if there are a continuous, additively separable *aggregator* $g : S \to X \subseteq \mathbb{R}$ and *reduced payoffs* $\Pi_i : S_i \times X \times T \to \mathbb{R}$ with $\pi_i(s_i, s_{-i}, t) = \Pi_i(s_i, g(s), t)$ for every $i$ and every $s \in S$.
- A strategy profile $s^*$ is an *equilibrium* if

    $$s^*_i \in \operatorname{arg\,max}_{s_i \in S_i} \Pi_i(s_i, g(s_i, s^*_{-i}), t)$$

    for every $i$; then $Q = g(s^*)$ is an *equilibrium aggregate*.

- A player's best replies depend on the others only through $\sum_{j \ne i} h_j(s_j)$: $R_i(s_{-i}, t) = \tilde R_i\bigl(\sum_{j \ne i} h_j(s_j), t\bigr)$. For an aggregate $Q \in X = g(S)$, the *backward reply correspondence* is

    $$B_i(Q, t) = \{s_i \in S_i : s_i \in \tilde R_i(H^{-1}(Q) - h_i(s_i), t)\},$$

    the best replies consistent with $Q$, and the *aggregate backward reply correspondence* is $Z(Q, t) = \{g(s) : s_i \in B_i(Q, t) \text{ for all } i\}$.

- The game has *strategic substitutes* if each $S_i$ is a lattice and each $\pi_i$ is supermodular in $s_i$ and has decreasing differences in $s_i$ and $s_{-i}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Acemoglu and M. K. Jensen, "Aggregate comparative statics", *Games and Economic Behavior* 81:27–49, 2013, <https://doi.org/10.1016/j.geb.2013.03.009>: Section 2 (Definitions 1 and 2, the reduced best replies (2), the backward reply correspondences (3)–(4)) and Section 3 (Definition 3).
