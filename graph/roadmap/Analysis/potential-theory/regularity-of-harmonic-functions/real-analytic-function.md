# Real-analytic functions on open subsets of $\mathbb{R}^n$

Let $n \ge 1$ and let $\Omega \subseteq \mathbb{R}^n$ be an open set. For a multi-index
$\alpha = (\alpha_1, \dots, \alpha_n) \in \mathbb{N}_0^n$ write $|\alpha| = \alpha_1 + \dots + \alpha_n$ and
$h^\alpha = h_1^{\alpha_1} \cdots h_n^{\alpha_n}$ for $h \in \mathbb{R}^n$.

A function $u : \Omega \to \mathbb{R}$ is real-analytic on $\Omega$ if it is given by a convergent power series
near each point: for every $x_0 \in \Omega$ there are real coefficients $(c_\alpha)_{\alpha \in \mathbb{N}_0^n}$ and a
radius $r > 0$ such that the open ball $B_r(x_0)$ is contained in $\Omega$ and, for every $x \in B_r(x_0)$,

$$\sum_{|\alpha| \le k} c_\alpha (x - x_0)^\alpha \longrightarrow u(x) \qquad \text{as } k \to \infty.$$

The set of real-analytic functions on $\Omega$ is written $C^\omega(\Omega)$.

## Depends on

- [Multi-index monomial](../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean space $\mathbb{R}^n$](../../function-spaces/sobolev-embedding-theorem/e.md)

## Sources

- J. K. Hunter, *Notes on Partial Differential Equations*, lecture notes, University of California, Davis (revised 2014), §1.8, the paragraph defining real-analytic functions and $C^\omega(\Omega)$, p. 11, [author's copy](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf).
