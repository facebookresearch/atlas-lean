# Smallest singular value of heavy-tailed random matrices via the small-ball method

Applying the small-ball lower bound to linear functionals on the unit sphere proves that the smallest singular value of an $N \times d$ normalized matrix with i.i.d. isotropic heavy-tailed rows satisfying $L_2$–$L_1$ norm equivalence is bounded below by a constant $c_3 > 0$ once $N \ge c_1 d$.

Let $N \ge d \ge 1$, and let $X_1, \dots, X_N$ be i.i.d. isotropic random vectors in $\mathbb{R}^d$ ($\mathbb{E}[X_1 X_1^\top] = I_d$). Form the normalized design matrix $\Gamma = \frac{1}{\sqrt{N}} [X_1, \dots, X_N]^\top \in \mathbb{R}^{N \times d}$ with smallest singular value $s_{\min}(\Gamma) = \inf_{u \in \mathbb{S}^{d-1}} \|\Gamma u\|_2$.

Assume there exists $L \ge 1$ such that the $L_2$–$L_1$ norm equivalence

$$
\|\langle X_1, u \rangle\|_{L^2} \le L \|\langle X_1, u \rangle\|_{L^1} \qquad \text{for all } u \in \mathbb{S}^{d-1}
$$

holds. Then (Koltchinskii–Mendelson Theorem 1.4) there exist constants $c_1, c_2, c_3 > 0$ depending only on $L$ such that whenever $N \ge c_1 d$, with probability at least $1 - 2 \exp(-c_2 N)$,

$$
s_{\min}(\Gamma) \ge c_3.
$$

Notably, this lower bound holds even when the largest singular value of $\Gamma$ fails to concentrate at $O(1)$ because of heavy tails.

## Depends on

- [Mendelson's small-ball condition](mendelson-small-ball-condition.md)
- [Small-ball lower bound for the quadratic empirical process](small-ball-lower-bound-quadratic-process.md)

## Proof depends on

- [Small-ball lower bound for the quadratic empirical process](small-ball-lower-bound-quadratic-process.md)

## Sources

- V. Koltchinskii and S. Mendelson, *Bounding the smallest singular value of a random matrix without concentration*, International Mathematics Research Notices 2015(23) (2015), 12991–13008, Theorem 1.4. <https://doi.org/10.1093/imrn/rnv096>
