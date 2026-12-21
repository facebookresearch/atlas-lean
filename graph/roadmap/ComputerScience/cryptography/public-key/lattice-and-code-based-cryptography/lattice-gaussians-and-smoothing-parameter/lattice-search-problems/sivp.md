# Shortest independent vectors problem

**Shortest independent vectors problem** $\mathrm{SIVP}_\gamma$, the generalized independent
vectors problem $\mathrm{GIVP}^{\phi}_\gamma$ for the lattice function $\phi = \lambda_n$. Let
$\gamma \ge 1$ be a real number and let $b$ be a basis of $\mathbb{R}^n$, with the Euclidean norm,
generating the lattice $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$. A family
$s = (s_1, \dots, s_n)$ of vectors of $\mathbb{R}^n$ is an acceptable output of
$\mathrm{SIVP}_\gamma$ on the input $b$ exactly when $s_1, \dots, s_n$ are linearly independent
over $\mathbb{R}$ and, for every $i$,

$$s_i \in L, \qquad \|s_i\| \le \gamma\,\lambda_n(L),$$

where $\lambda_n(L)$, the $n$-th successive minimum of $L$, is the infimum of the real numbers
$r > 0$ such that $L$ contains $n$ linearly independent vectors of norm at most $r$. For $n = 0$
the empty family is an acceptable output. The hypothesis $\gamma \ge 1$ is a convention of this
page: the conditions above do not involve it.

## Sources

- D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian Measures*, SIAM Journal on Computing 37(1), 2007, Definition 2.5 and the remark after Definition 2.6 (numbered as in the authors' version of December 14, 2005).
