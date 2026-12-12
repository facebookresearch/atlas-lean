# Kinks of Poissonian interacting trajectories per unit time

Let $G_0, G_1, \ldots$ be
independent exponential random variables of rate $r > 0$, let $A_0, A_1, \ldots$ be independent
random variables with the law $\gamma$, a probability measure on $\mathbb{R}$ with
$\gamma((-\infty, 0]) = 0$, and let $G$ and $A$ be independent. For the system with the birth times
$T_i = G_0 + \cdots + G_{i-1}$ and the initial slopes $A_i$, let $K_T$ be the number of kinks up to
the time $T$ and $E_0 = 0, E_1, E_2, \ldots$ the renewal extinction times. Then the renewal cycles,
the pairs $(E_{i+1} - E_i, K_{E_{i+1}} - K_{E_i})$, are independent and identically distributed;
$E_1$ and $K_{E_1}$ are integrable with positive means; and
$K_T / T \to \mathbb{E}\, K_{E_1} / \mathbb{E}\, E_1$ almost surely as $T \to \infty$.

Source's version: Corollary 3.7 states the limit, in $(0, \infty)$ for every $\gamma$. Its proof
states that the kink counts form a renewal reward process with the renewal times $E_i$, with i.i.d.
increments at the $E_i$ that are independent of the $E_i$; here the cycles are stated in the
pairwise form, the pairs of cycle lengths and cycle kink counts being i.i.d.

## Sources

- Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Corollary 3.7, Equation (11), and the proofs of Proposition 3.5 and Corollary 3.7 (Section 4.4); numbering of arXiv:2502.11561v4 (the version read).
