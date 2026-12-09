# Exactness of recursive conic canonicalization for DCP problems

Recursively replacing every non-affine atom in a DCP-compliant optimization problem by its conic graph implementation produces an equivalent conic optimization problem with the exact same optimal value and explicit primal lift and projection maps, relying crucially on the monotonicity conditions of the DCP ruleset.

Let $(P)$ be a DCP-compliant minimization problem built from an atom library $\mathcal{A}$ in which every convex (resp. concave) atom admits an exact conic graph implementation over a product cone $\mathcal{K}$. Define the **recursive epigraph canonicalization** $(P_{\text{conic}})$ by replacing the objective $e_0$ with an epigraph variable $t_0$ constrained by $e_0 \le t_0$, and inductively rewriting every inequality $h(g_1, \dots, g_k) \le t$ (for a convex atom $h$) as:

- introduce auxiliary variables $s_i$ for each non-affine child $g_i$ (reusing $s_i = g_i$ if $g_i$ is affine);
- impose the conic graph implementation of $h(s_1, \dots, s_k) \le t$;
- recursively canonicalize $g_i \le s_i$ whenever $h$ is nondecreasing in coordinate $i$ (so $g_i$ is convex), and $g_i \ge s_i$ whenever $h$ is nonincreasing in coordinate $i$ (so $g_i$ is concave).

Then $(P)$ and $(P_{\text{conic}})$ are **exact canonicalization equivalents**:

1. Every feasible point $x$ of $(P)$ extends to a feasible point $(x, s, y, t_0)$ of $(P_{\text{conic}})$ with $t_0 = \llbracket e_0 \rrbracket(x)$ (by setting $s_i = \llbracket g_i \rrbracket(x)$ and choosing the graph-implementation witnesses $y$).
2. Conversely, for every feasible $(x, s, y, t_0)$ of $(P_{\text{conic}})$, structural induction using the extended coordinatewise monotonicity of each atom $h$ guarantees $\llbracket h(g_1, \dots, g_k) \rrbracket(x) \le h(s_1, \dots, s_k) \le t$, proving that $x$ is feasible for $(P)$ and satisfies $\llbracket e_0 \rrbracket(x) \le t_0$.
3. Therefore $\operatorname{val}(P) = \operatorname{val}(P_{\text{conic}})$, and projecting any optimal solution $(x^\star, s^\star, y^\star, t_0^\star)$ of $(P_{\text{conic}})$ onto $x^\star$ yields an optimal solution of $(P)$.

## Depends on

- [Soundness of DCP syntactic curvature verification](soundness-of-dcp-curvature-verification.md)
- [Conic graph implementations of convex and concave atoms](conic-graph-implementation-of-convex-atoms.md)

## Proof depends on

- [Soundness of DCP syntactic curvature verification](soundness-of-dcp-curvature-verification.md)
- [Conic graph implementations of convex and concave atoms](conic-graph-implementation-of-convex-atoms.md)
- [Epigraph reformulation equivalence and convexity characterization](epigraph-reformulation-equivalence.md)

## Sources

- M. Grant and S. Boyd, "Graph implementations for nonsmooth convex programs," in *Recent Advances in Learning and Control*, LNCIS 371:95–110, Springer, 2008, Section 4 (Theorem 1), [doi:10.1007/978-1-84800-155-8_7](https://doi.org/10.1007/978-1-84800-155-8_7).
- A. Agrawal, R. Verschueren, S. Diamond, and S. Boyd, "A rewriting system for convex optimization problems," *Journal of Control and Decision* 5(1):42–60, 2018, Section 3–4, [doi:10.1080/23307706.2017.1397554](https://doi.org/10.1080/23307706.2017.1397554).
