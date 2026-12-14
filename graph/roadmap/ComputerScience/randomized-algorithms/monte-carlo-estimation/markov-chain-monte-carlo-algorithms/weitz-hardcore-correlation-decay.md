# Weitz's deterministic FPTAS for the hard-core model up to uniqueness

Weitz shows that the hard-core model on any graph of maximum degree $\Delta$ has strong spatial mixing for every fugacity below the uniqueness threshold of the $\Delta$-regular tree, and turns this, via the tree of self-avoiding walks, into a deterministic FPTAS for the independence polynomial.

**Theorem (Weitz, 2006).** For an integer $\Delta \ge 3$ let

$$
\lambda_c(\Delta) = \frac{(\Delta - 1)^{\Delta - 1}}{(\Delta - 2)^{\Delta}}
$$

be the uniqueness threshold of the hard-core model on the infinite $\Delta$-regular tree. For a finite graph $G$ and $\lambda > 0$ let $Z_G(\lambda) = \sum_{I} \lambda^{|I|}$, the sum over all independent sets $I$ of $G$ (including $\emptyset$). Fix $\Delta \ge 3$ and a rational $\lambda$ with $0 < \lambda < \lambda_c(\Delta)$. There is a deterministic algorithm that, given a graph $G$ with $n$ vertices and maximum degree at most $\Delta$ and a rational $\varepsilon \in (0, 1)$, outputs $Y$ with $(1 - \varepsilon)\, Z_G(\lambda) \le Y \le (1 + \varepsilon)\, Z_G(\lambda)$ in time bounded by a polynomial in $n$ and $\varepsilon^{-1}$, whose degree depends only on $\Delta$ and $\lambda$.

## Expansion

Order the vertices $v_1, \dots, v_n$; then $Z_G(\lambda)^{-1} = \prod_i \Pr_{G_i}[v_i \notin I]$ where $G_i = G - \{v_1, \dots, v_{i-1}\}$ and the probability is under the hard-core measure $\mu(I) \propto \lambda^{|I|}$, so it suffices to estimate each occupation probability to relative error $\varepsilon/n$. Weitz's key lemma constructs the tree $T_{\mathrm{SAW}}(G, v)$ of self-avoiding walks from $v$, with certain leaves fixed to be occupied or unoccupied according to the order in which a walk closes a cycle, and shows that the marginal of $v$ in $G$ equals the marginal of the root in $T_{\mathrm{SAW}}$, under any boundary condition.

On trees the marginal ratio satisfies the recursion $R_v = \lambda \prod_{w} (1 + R_w)^{-1}$ over children $w$. For $\lambda < \lambda_c(\Delta)$ the tree recursion contracts in a suitable potential, which gives strong spatial mixing with exponential decay on all trees of maximum degree $\Delta$, hence on all such graphs. Truncating $T_{\mathrm{SAW}}$ at depth $O(\log(n/\varepsilon))$ and evaluating the recursion costs $\Delta^{O(\log(n/\varepsilon))} = (n/\varepsilon)^{O(1)}$ and changes the marginal by at most a factor $1 \pm \varepsilon/n$.

Key unstated prerequisites needed before this node is ready for formalization:

- The independence polynomial $Z_G(\lambda)$ and the hard-core measure $\mu(I) \propto \lambda^{|I|}$ on independent sets.
- The telescoping identity $Z_G(\lambda)^{-1} = \prod_i \Pr_{G_i}[v_i \notin I]$.
- The self-avoiding-walk tree theorem: the marginal at $v$ in $G$ equals the root marginal in $T_{\mathrm{SAW}}(G, v)$ with the prescribed boundary.
- Contraction of the hard-core tree recursion below $\lambda_c(\Delta)$, giving strong spatial mixing with exponential decay rate on trees of maximum degree $\Delta$.

## Depends on

- [Evaluating the independence polynomial](../../../../GraphTheory/independence-and-domination/independence-polynomial-of-claw-free-graphs/aeval-independence-poly.md)

## Proof depends on

- [Evaluating the independence polynomial](../../../../GraphTheory/independence-and-domination/independence-polynomial-of-claw-free-graphs/aeval-independence-poly.md)

## Sources

- D. Weitz, "Counting independent sets up to the tree threshold", Proceedings of the Thirty-Eighth Annual ACM Symposium on Theory of Computing (STOC 2006), 140–149, [https://doi.org/10.1145/1132516.1132538](https://doi.org/10.1145/1132516.1132538) (main results, as stated in the abstract: strong spatial mixing below the tree threshold for graphs of maximum degree $\Delta$ and the resulting deterministic FPTAS for the hard-core partition function).
