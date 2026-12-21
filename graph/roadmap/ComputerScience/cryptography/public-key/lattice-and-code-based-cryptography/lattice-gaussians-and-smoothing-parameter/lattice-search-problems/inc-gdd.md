# Incremental guaranteed distance decoding problem

**Incremental guaranteed distance decoding problem** $\mathrm{IncGDD}^{\phi}_{\gamma,g}$. Let
$\gamma \ge 1$ and $g > 0$ be real numbers and let $\phi$ be a lattice function, here any
real-valued function on the $\mathbb{Z}$-submodules of $\mathbb{R}^n$. An input $I$ consists of
a basis $b$ of $\mathbb{R}^n$, with the Euclidean norm, generating the lattice
$L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$, a target $t \in \mathbb{R}^n$, a family
$S = (s_1, \dots, s_n)$ of vectors of $L$ linearly independent over $\mathbb{R}$, and a real
number $r > \gamma\,\phi(L)$. A vector $s \in \mathbb{R}^n$ is an acceptable output of
$\mathrm{IncGDD}^{\phi}_{\gamma,g}$ on the input $I$ exactly when

$$s \in L, \qquad \|s - t\| \le \frac{\|S\|}{g} + r,$$

where $\|S\| = \max_i \|s_i\|$, which is $0$ for $n = 0$. The hypotheses $\gamma \ge 1$ and
$g > 0$ are conventions of this page: the conditions above do not involve them.

## Sources

- D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian Measures*, SIAM Journal on Computing 37(1), 2007, Definition 5.6, with $\|S\|$ as in Definition 2.5; the case $g = 8$ is written $\mathrm{IncGDD}^{\phi}_{\gamma,8}$ in Lemmas 5.10 and 5.11 (numbered as in the authors' version of December 14, 2005).
