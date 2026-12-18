# Soundness of DCP syntactic curvature verification

By structural induction over DCP expression trees, every expression certified as affine, convex, or concave by the Grant–Boyd DCP composition rules defines a mathematically affine, convex, or concave function on its implied domain, and every DCP-compliant problem is a convex optimization problem.

Let $\mathcal{A}$ be a sound DCP atom library in which every atom $\phi \in \mathcal{A}$ satisfies its declared curvature, sign, and extended coordinatewise monotonicity specifications. Let $\operatorname{infer}(e) \in \mathcal{K}_{\text{curv}} \times \mathcal{K}_{\text{sign}}$ denote the recursive DCP attribute-inference algorithm over expression trees $e$. Then:

1. **Expression soundness:** For every expression tree $e$:
   - if $\operatorname{curv}(e) = \mathsf{const}$, then $\llbracket e \rrbracket$ is constant on $\mathbb{R}^n$;
   - if $\operatorname{curv}(e) \preceq \mathsf{affine}$, then $\llbracket e \rrbracket$ is affine on $\mathbb{R}^n$;
   - if $\operatorname{curv}(e) \preceq \mathsf{convex}$, then $\llbracket e \rrbracket$ is convex on $\mathbb{R}^n$ (taking value $+\infty$ outside its implied domain);
   - if $\operatorname{curv}(e) \preceq \mathsf{concave}$, then $\llbracket e \rrbracket$ is concave on $\mathbb{R}^n$ (taking value $-\infty$ outside its implied domain);
   - and $\operatorname{sign}(e)$ soundly over-approximates the sign of $\llbracket e \rrbracket$ on its implied domain.
2. **Problem soundness:** Every DCP-compliant optimization problem has a convex feasible set (as an intersection of convex implied domains, sublevel sets $\{x : \llbracket u_r \rrbracket(x) - \llbracket v_r \rrbracket(x) \le 0\}$ of convex functions, and affine hyperplanes $\{x : \llbracket p_s \rrbracket(x) = \llbracket q_s \rrbracket(x)\}$) and a convex objective to minimize (or concave objective to maximize).

Proof proceeds by structural induction on the expression tree $e$: base cases (constants and variables) are immediate, affine combinations follow from convexity of nonnegative weighted sums and negation duality between convex and concave functions, and atom applications follow directly from the multivariate extended-value convex composition rule.

## Depends on

- [DCP expression trees, atom specifications, and compliant problems](dcp-expression-tree-and-atom-library.md)
- [Multivariate extended-value convex composition rule](multivariate-convex-composition-rule.md)

## Proof depends on

- [DCP expression trees, atom specifications, and compliant problems](dcp-expression-tree-and-atom-library.md)
- [Multivariate extended-value convex composition rule](multivariate-convex-composition-rule.md)
- [Finite sums of convex functions are convex](../../../convex-functions-and-duality/convex-on-finset-sum.md)

## Sources

- M. Grant, S. Boyd, and Y. Ye, "Disciplined convex programming," in *Global Optimization: From Theory to Implementation*, Springer, 2006, Section 3.2–3.3, [doi:10.1007/0-387-30528-9_7](https://doi.org/10.1007/0-387-30528-9_7).
- M. C. Grant, *Disciplined Convex Programming*, PhD thesis, Stanford University, 2004, Theorem 3.1, [Stanford PDF](https://web.stanford.edu/~boyd/papers/pdf/mcg_thesis.pdf).
