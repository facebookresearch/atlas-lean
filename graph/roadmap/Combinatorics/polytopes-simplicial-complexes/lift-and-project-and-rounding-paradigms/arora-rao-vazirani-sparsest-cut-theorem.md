# Arora–Rao–Vazirani sparsest cut approximation theorem

Rounding the Goemans–Linial semidefinite relaxation via the ARV structure theorem yields a polynomial-time $O(\sqrt{\log n})$-approximation for uniform sparsest cut and bounds the Goemans–Linial integrality gap by $O(\sqrt{\log n})$.

Let $G = (V, E)$ be a finite undirected graph on $n = |V| \ge 2$ vertices with nonnegative edge capacities $c : E \to \mathbb{R}_{\ge 0}$, uniform sparsest cut optimum $\phi^*(G) = \min_{0 < |S| < n} c(\delta(S)) / (|S|\,|V \setminus S|)$, and Goemans–Linial SDP optimum $\mathrm{SDP}(G)$. Then there exists an absolute constant $C > 0$ such that

$$
\mathrm{SDP}(G) \le \phi^*(G) \le C \sqrt{\log n} \, \mathrm{SDP}(G),
$$

and a cut $U \subseteq V$ ($0 < |U| < n$) achieving sparsity at most $C \sqrt{\log n}\, \mathrm{SDP}(G)$ can be computed in randomized polynomial time.

## Proof idea

For the lower bound $\mathrm{SDP}(G) \le \phi^*(G)$, every cut $S$ ($0 < |S| < n$) induces a feasible two-point $\ell_2^2$ embedding placing $S$ at $0$ and $V \setminus S$ at a vector of squared norm $1 / (|S|\,|V \setminus S|)$, achieving objective $c(\delta(S)) / (|S|\,|V \setminus S|)$. For the upper bound, let $(v_i)_{i \in V}$ be an optimal (or near-optimal) $\ell_2^2$ embedding normalized so that $\sum_{i, j} \|v_i - v_j\|_2^2 = n^2$ (rescaling the objective by $n^2$). Either some vertex $w$ has a ball $B(w, 1/4)$ containing at least $n/4$ vertices, or a large subset of vertices lies inside a ball of constant radius centered at a vertex $w$ with average pairwise $\ell_2^2$-distance $\Omega(1)$ (yielding a well-spread unit-ball embedding after shifting $w$ to $0$ and rescaling). In the first case, let $B = B(w, 1/4)$ be the heavy ball; sweeping threshold cuts $U_t = \{ i : \min_{b \in B} \|v_i - v_b\|_2^2 \le t \}$ over $t \ge 0$ (using the $\ell_2^2$ triangle inequality on distances to $B$) yields a constant-factor cut of sparsity $O(\mathrm{SDP}(G))$. In the second case, the ARV structure theorem produces two sets $S, T$ of size $\Omega(n)$ at $\ell_2^2$-distance $\Delta = \Omega(1 / \sqrt{\log n})$, and sweeping threshold cuts $U_t = \{ i : d(i, S) \le t \}$ for $t \in [0, \Delta]$ cuts each edge $\{i, j\}$ with probability at most $\|v_i - v_j\|_2^2 / \Delta$ while separating every pair in $S \times T$, producing a cut of sparsity $O(\sqrt{\log n}\, \mathrm{SDP}(G))$.

## Depends on

- [Negative-type metrics and the Goemans–Linial SDP relaxation](negative-type-metric-and-goemans-linial-sdp.md)

## Proof depends on

- [The ARV structure theorem](arv-structure-theorem-statement.md), in the variant for vectors in the unit ball that the source proves in its Section 6 and that page describes, not only the statement for unit vectors
- [Negative-type metrics and the Goemans–Linial SDP relaxation](negative-type-metric-and-goemans-linial-sdp.md)

## Sources

- S. Arora, S. Rao, and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5 (§2–3), <https://doi.org/10.1145/1502793.1502794>
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, Ch. 15 (§15.4), <https://doi.org/10.1017/CBO9780511921735>
