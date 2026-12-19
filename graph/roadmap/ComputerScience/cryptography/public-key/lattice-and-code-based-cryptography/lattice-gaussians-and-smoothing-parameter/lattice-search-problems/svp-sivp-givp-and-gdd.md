# Shortest vector problem

Let $\gamma \ge 1$ be a real number and let $b$ be a basis of $\mathbb{R}^n$, with the Euclidean norm, generating the lattice $L = \{\sum_i x_i b_i : x_i \in \mathbb{Z}\}$. A vector $v \in \mathbb{R}^n$ is an acceptable output of the shortest vector problem $\mathrm{SVP}_\gamma$ on the input $b$ exactly when

$$v \in L, \qquad v \ne 0, \qquad \|v\| \le \gamma\,\lambda_1(L),$$

where $\lambda_1(L)$, the first minimum of $L$, is the infimum of the norms of the nonzero vectors of $L$. For $n = 0$ no vector is an acceptable output. The hypothesis $\gamma \ge 1$ is a convention of this definition: the conditions above do not involve it.

## Remarks

Other pages state these related results.

- [Acceptable outputs of SVP, compared with every nonzero lattice vector](svp-iff-forall-norm-le-mul-norm.md) restates $\mathrm{SVP}_\gamma$ as $\|v\| \le \gamma\|w\|$ for every nonzero $w \in L$.
- [Shortest independent vectors problem](sivp.md) states $\mathrm{SIVP}_\gamma$: $n$ linearly independent vectors of $L$, each of norm at most $\gamma\,\lambda_n(L)$.
- [Generalized independent vectors problem](givp.md) states $\mathrm{GIVP}^{\phi}_\gamma$, which replaces $\lambda_n$ by an arbitrary lattice function $\phi$.
- [Guaranteed distance decoding problem](gdd.md) states $\mathrm{GDD}^{\phi}_\gamma$: for a target $t$, a vector of $L$ within distance $\gamma\,\phi(L)$ of $t$.
- [Inputs of the incremental guaranteed distance decoding problem](inc-gddinput.md) and [Incremental guaranteed distance decoding problem](inc-gdd.md) state $\mathrm{IncGDD}^{\phi}_{\gamma,g}$ for $g > 0$: given also $n$ linearly independent vectors $S$ of $L$ and a real $r > \gamma\,\phi(L)$, a vector $s$ of $L$ with $\|s - t\| \le \|S\|/g + r$, where $\|S\| = \max_i \|s_i\|$. The case $g = 8$, $\mathrm{IncGDD}^{\phi}_{\gamma,8}$, is also written $\mathrm{IncGDD}^{\phi}_{\gamma}$.

## Sources

- D. Micciancio and S. Goldwasser, "Complexity of Lattice Problems: A Cryptographic Perspective", Springer, 2002, Chapter 1, Definition 1.3 (p. 18), and (1.17) (p. 9) for $\lambda_1$.
- D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian Measures", SIAM Journal on Computing 37(1), 2007, §2, for full-rank lattices and $\lambda_1$ (numbered as in the authors' version of December 14, 2005).
