# Syntactic incompleteness of the DCP ruleset

The Grant–Boyd DCP rules are sufficient but not necessary for convexity: concrete convex functions such as $f(x) = \sqrt{x^2 + 1}$ are rejected when written via elementary composition $\sqrt{\cdot} \circ ((\cdot)^2 + 1)$ and require rewriting through an equivalent DCP atom such as $\|(x, 1)\|_2$.

Consider the function $f \colon \mathbb{R} \to \mathbb{R}$ defined by $f(x) := \sqrt{x^2 + 1}$.

**Mathematical convexity:** Direct differentiation gives $f'(x) = \frac{x}{\sqrt{x^2 + 1}}$ and

$$
f''(x) = \frac{1}{(x^2 + 1)^{3/2}} > 0 \qquad \forall x \in \mathbb{R},
$$

so $f$ is strictly convex on $\mathbb{R}$.

**DCP rejection of the naive syntax tree:** In the expression tree $e_{\text{naive}} := \operatorname{sqrt}(\operatorname{square}(x) + 1)$, the inner subexpression $g(x) = x^2 + 1$ has curvature $\mathsf{convex}$ (not affine) and sign $\mathsf{nonneg}$, while the outer atom $\operatorname{sqrt}$ has curvature $\mathsf{concave}$ and monotonicity $\mathsf{nondec}$. Because the concave composition rule requires a $\mathsf{concave}$ (or $\mathsf{affine}$) argument for a nondecreasing concave outer atom, the DCP analyzer assigns $\operatorname{curv}(e_{\text{naive}}) = \mathsf{unknown}$ and rejects $e_{\text{naive}}$.

**DCP-compliant equivalent reformulation:** Rewriting $f(x)$ via the Euclidean norm atom $e_{\text{dcp}} := \|(x, 1)\|_2$ composes the convex atom $\|\cdot\|_2$ with the affine vector argument $(x, 1)$, so $\operatorname{curv}(e_{\text{dcp}}) = \mathsf{convex}$ is accepted while denoting the identical function $\llbracket e_{\text{dcp}} \rrbracket = \llbracket e_{\text{naive}} \rrbracket = f$.

## Depends on

- [Soundness of DCP syntactic curvature verification](soundness-of-dcp-curvature-verification.md)
- [Positive semidefinite Hessian implies convexity](../../../convex-functions-and-duality/second-order-condition-for-convexity/convex-on-of-hessian-nonneg.md)

## Proof depends on

- [Soundness of DCP syntactic curvature verification](soundness-of-dcp-curvature-verification.md)
- [Positive semidefinite Hessian implies convexity](../../../convex-functions-and-duality/second-order-condition-for-convexity/convex-on-of-hessian-nonneg.md)

## Sources

- M. Grant, S. Boyd, and Y. Ye, "Disciplined convex programming," in *Global Optimization: From Theory to Implementation*, Springer, 2006, Section 3.3, [doi:10.1007/0-387-30528-9_7](https://doi.org/10.1007/0-387-30528-9_7).
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 3.2.4, [book site](https://web.stanford.edu/~boyd/cvxbook/).
