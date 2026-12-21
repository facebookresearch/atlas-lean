# Strictly balanced small urn

On a filtered probability space with law $P$ and history
$\mathcal F_n$, the adapted row $C_n$ records the masses of $d+1$ colors indexed from zero.
The initial total is a fixed $t_0>0$. Almost surely all configurations are nonnegative with
positive total, and draw $D_n$, observed by time $n+1$, adds row $D_n$ of the real replacement
matrix $R$ to $C_n$ to give $C_{n+1}$. This is tenability along the process, even when entries
of $R$ are negative. Given $\mathcal F_n$, each color is drawn with probability equal to its
share of the mass.

The columns of the real matrix $U$ form a right eigenbasis of $R$ with inverse matrix $V$.
The eigenvalues $a_i$ are nonincreasing, $a_0>0$, and $2a_i\lt a_0$ for every $i>0$.
Column zero of $U$ consists of ones and row zero of $V$ is a probability vector.

## Sources

- [K. P. Choi, G. Kaur and T. Wu, *On asymptotic joint distributions of cherries and pitchforks for random phylogenetic trees* (Eqs. (1)–(7), assumptions (A1)–(A4)) (not read; unverified)](<https://doi.org/10.1007/s00285-021-01667-2>).
