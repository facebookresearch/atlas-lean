# Langmuir birth–death process

A finite-state continuous-time birth–death process models probe–target hybridization on an oligonucleotide microarray with linear Langmuir adsorption–desorption kinetics plus a density-dependent non-specific-hybridization noise term that vanishes at the boundaries.

**Definition.** Fix an integer $N \ge 1$ (total number of probe sites), positive real constants $c_1, c_2 > 0$, and a nonnegative function $g : (0, 1) \to [0, \infty)$. A **Langmuir birth–death (LBD) process** on the finite state space $\{0, \dots, N\}$ (counting occupied probe sites) is a continuous-time birth–death process with birth and death rates

$$
b(k) = c_1 (N - k) + \mathcal{C}(k, N), \qquad d(k) = c_2 k + \mathcal{C}(k, N), \qquad k = 0, \dots, N,
$$

where the non-specific-hybridization noise term satisfies

$$
\mathcal{C}(k, N) = \frac{N^2}{2}\,g(k/N) \quad (0 < k < N), \qquad \mathcal{C}(0, N) = \mathcal{C}(N, N) = 0.
$$

**Three canonical models.** For a positive constant $c_3 > 0$, the source defines three LBD specifications $M_1$, $M_2$, and $M_3$ by:

- $M_1$: $\mathcal{C}_1(k, N) = c_3 N k$ for $0 \le k < N$ and $\mathcal{C}_1(N, N) = 0$;
- $M_2$: $\mathcal{C}_2(k, N) = c_3 N (N - k)$ for $0 < k \le N$ and $\mathcal{C}_2(0, N) = 0$ (the reflection $N - k$ of $M_1$);
- $M_3$: $\mathcal{C}_3(k, N) = c_3 k (N - k)$ for $0 \le k \le N$ (vanishing continuously at both boundaries).

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Langmuir–incomplete gamma distribution](langmuir-incomplete-gamma-distribution.md) defines the limiting law of $M_1$ (atom at $1$) and of the reflected occupancy for $M_2$ (so $M_2$'s limiting law has an atom at $0$).
- [Limit theorem for stationary distributions of Langmuir birth–death processes](limit-theorem-for-stationary-langmuir-birth-death-processes.md) establishes the $N \to \infty$ stationary limits for $M_1$, $M_2$, and $M_3$.
- [Stationary law of a finite birth–death chain](../../../../../Probability/markov-chains/birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md) gives the unique stationary distribution by detailed balance.

## Expansion

Since $c_1, c_2 > 0$ and $g \ge 0$ (from the stochastic Langmuir equation in Section 2 of the source), the rates satisfy $b(k) > 0$ for $0 \le k < N$, $b(N) = 0$, $d(k) > 0$ for $0 < k \le N$, and $d(0) = 0$, so every LBD process stays on $\{0, \dots, N\}$ and has a unique stationary distribution. On $(0, 1)$, the density-dependent form $\mathcal{C}(k, N) = \frac{N^2}{2} g(k/N)$ recovers $M_1$, $M_2$, and $M_3$ via $g(u) = 2 c_3 u$, $2 c_3 (1 - u)$, and $2 c_3 u (1 - u)$, respectively.

In the deterministic Langmuir equation $\dot u = d_1 x - (d_1 x + d_2) u$ for occupied probe fraction $u(t) \in (0, 1)$ at target concentration $x$, the steady state is $u = d_1 x / (d_1 x + d_2)$. Adding linear-noise stochastic forcing $\sqrt{C d_1 x u}\,Z_t$ yields a boundary-free diffusion whose stationary gamma density puts positive mass on $u > 1$ and zero mass at saturation $u = 1$. Setting $c_1 = d_1 x$, $c_2 = d_2$, and $c_3 = C d_1 x / 2$ makes $M_1$ a finite-state discrete analogue on $\{0, \dots, N\}$. Summing detailed balance shows that every LBD process preserves the exact Langmuir mean $\mathbb{E}[X_N / N] = c_1 / (c_1 + c_2)$ at every finite $N \ge 1$.

## Sources

- Grzegorz A. Rempala and Iwona Pawlikowska, "Limit theorems for hybridization reactions on oligonucleotide microarrays", *Journal of Multivariate Analysis* 99(9) (2008), 2082–2095, <https://doi.org/10.1016/j.jmva.2008.02.014>; section and definition locators verified in the authors' manuscript arXiv:0802.1192v1 (2008), Section 2 (stochastic Langmuir equation, Definition 2.1, and models $M_1$–$M_3$) and Section 3 (first remark after Theorem 1), <https://doi.org/10.48550/arXiv.0802.1192>.
