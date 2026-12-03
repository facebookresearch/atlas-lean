# Price of stability

Consider a cost game with a finite set $I$ of players, finite strategy sets $S_i$ and real costs $c_i$ on the profiles $s = (s_i)_{i \in I}$, with social cost $C(s) = \sum_{i \in I} c_i(s)$. When there is a profile, that is, when every $S_i$ is nonempty, let $\mathrm{OPT} = \min_s C(s)$ be the optimal social cost. For a set $E$ of real functions on the profiles, a number $\rho$ is the *price of stability* of $E$ if there is a profile, $\mathrm{OPT} > 0$, every member $\sigma$ of $E$ is a probability distribution on the profiles, that is, $\sigma(s) \ge 0$ for every profile $s$ and $\sum_s \sigma(s) = 1$, and $\rho \cdot \mathrm{OPT}$ is the greatest lower bound of the expected social costs $\sum_s \sigma(s)\, C(s)$, $\sigma \in E$.

## Remarks

Then $\rho = \inf_{\sigma \in E} \sum_s \sigma(s)\, C(s) / \mathrm{OPT}$, and no $\rho$ qualifies when $E$ is empty, when $\mathrm{OPT} \le 0$, or when a member of $E$ is not a distribution. In the sources the set $E$ is a class of equilibria: Anshelevich, Dasgupta, Kleinberg, Tardos, Wexler and Roughgarden call the ratio of the cost of the best Nash equilibrium to the optimum the price of stability (abstract and Section 1), and the Edinburgh lecture writes it for social costs as the least social cost of a Nash equilibrium over the optimal social cost, maximised over a class of games. The [price of anarchy](is-price-of-anarchy.md) takes the least upper bound instead.

## Sources

- E. Anshelevich, A. Dasgupta, J. Kleinberg, É. Tardos, T. Wexler and T. Roughgarden, *The price of stability for network design with fair cost allocation*, SIAM Journal on Computing, <https://doi.org/10.1137/070680096>: the abstract (the price of stability as the ratio of the cost of the best Nash equilibrium to the optimum) and Section 1, read in the authors' copy, <https://timroughgarden.org/papers/pos.pdf>.
- AGTA Lecture 12: Inefficiency of Equilibria — University of Edinburgh, Algorithmic Game Theory and its Applications (2025), slide "Price of Stability (Anshelevich et al. 2006)" (the definitions for social costs). <https://opencourse.inf.ed.ac.uk/sites/default/files/2025-02/agta_-_lecture_12_-_inefficiency_of_equilibria.pdf>
