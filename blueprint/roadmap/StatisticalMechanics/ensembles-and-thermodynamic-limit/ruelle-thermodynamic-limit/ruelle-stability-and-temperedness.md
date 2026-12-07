# Ruelle stability, superstability, and temperedness of pair potentials

A pair potential $\Phi$ on $\mathbb{R}^d$ is stable if total $N$-body energy is bounded below linearly in $N$, tempered if its long-range repulsive part is bounded by $C|x|^{-\lambda}$ with $\lambda > d$, and superstable if it enforces a quadratic local-density penalty.

Let $d \ge 1$ and let $\Phi : \mathbb{R}^d \to (-\infty, +\infty]$ be a Lebesgue-measurable even function ($\Phi(-x) = \Phi(x)$). For $N \ge 0$ and $x = (x_1, \dots, x_N) \in (\mathbb{R}^d)^N$, the $N$-body pair potential energy is

$$
U_N(x_1, \dots, x_N) = \sum_{1 \le i < j \le N} \Phi(x_i - x_j),
$$

with $U_0 = U_1 = 0$.

1. **Stability (Ruelle).** $\Phi$ is *stable* if there exists a constant $B \ge 0$ such that for every integer $N \ge 1$ and every $(x_1, \dots, x_N) \in (\mathbb{R}^d)^N$,

$$
U_N(x_1, \dots, x_N) \ge -B N.
$$

Stability prevents thermodynamic collapse ($U_N \sim -c N^2$ as $N \to \infty$).

2. **Temperedness (regularity at infinity).** $\Phi$ is *tempered* (from above) if there exist $R_0 > 0$, $C \ge 0$, and $\lambda > d$ such that

$$
\Phi(x) \le C |x|^{-\lambda} \qquad \text{for all } x \in \mathbb{R}^d \text{ with } |x| \ge R_0.
$$

Temperedness limits long-range repulsion so separated boxes can be combined with controlled energy cost; Ruelle's *lower regularity* condition (Ruelle 1970, §1 (LR) and Proposition 1.3), used to construct infinite-volume Gibbs measures, asks for summable control of the attraction between unit cells and allows the negative part of $\Phi$ to be bounded by any decreasing integrable radial function; a power-law bound $\lvert \Phi(x) \rvert \le C \lvert x \rvert^{-\lambda}$ with $\lambda > d$ on the attractive tail is one sufficient example.

3. **Superstability.** Partition $\mathbb{R}^d$ into unit cubes $\Delta_r = r + [0, 1)^d$ ($r \in \mathbb{Z}^d$), and let $n_r(x)$ be the number of particles of $x$ in $\Delta_r$. The potential $\Phi$ is *superstable* if there exist constants $A > 0$ and $B \ge 0$ such that for every $N \ge 1$ and $x \in (\mathbb{R}^d)^N$,

$$
U_N(x_1, \dots, x_N) \ge \sum_{r \in \mathbb{Z}^d} \big(A\, n_r(x)^2 - B\, n_r(x)\big).
$$

The hard-core potential and the Lennard-Jones potential $\Phi(x) = 4\varepsilon((\sigma/|x|)^{12} - (\sigma/|x|)^6)$ in $d = 3$ (repulsion of order $|x|^{-12}$ near $0$, attractive tail of order $|x|^{-6}$) are superstable and tempered.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapter 3, Definitions 3.2.1 and 3.2.2, [doi:10.1142/4090](https://doi.org/10.1142/4090).
- D. Ruelle, "Superstable interactions in classical statistical mechanics", *Communications in Mathematical Physics* 18 (1970), 127–159, §1, [doi:10.1007/BF01646091](https://doi.org/10.1007/BF01646091).
