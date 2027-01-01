# Strong Sobolev approximation with small disagreement

Let $u\in W^{1,p}(\mathbb R^n)$ be real valued, with $1<p<\infty$. For every $\varepsilon>0$ there exists a globally Lipschitz $v\in W^{1,p}(\mathbb R^n)$ for which **both**

$$
|\{x\in\mathbb R^n:v(x)\ne u(x)\}|<\varepsilon
\qquad\text{and}\qquad
\|v-u\|_{W^{1,p}(\mathbb R^n)}<\varepsilon .
$$

The first inequality uses Lebesgue measure and does not depend on the representative of $u$. The second controls the function and its first weak derivatives, not just the values.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md): Kinnunen’s displayed finite-exponent norm takes the $p$th root of the sum of the component $p$th powers; the linked sum of component norms is equivalent (Remarks 1.9(2), p. 5).
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Bounded Lipschitz extension from a maximal sublevel set](bounded-lipschitz-extension-from-a-maximal-sublevel-set.md): use the extensions that agree with the input off the exceptional set. On the good set their weak gradients also agree almost everywhere, by locality on coincidence sets. For a bounded Lipschitz extension the coordinate line derivatives are its weak partials: test the line-derivative integration-by-parts identity against compactly supported smooth functions. Almost-everywhere differentiability and the derivative norm bound give $|\nabla v_\lambda|\le C(n)\lambda$ almost everywhere.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): write $B_\lambda=\{|u|>\lambda\}\cup\{M(|\nabla u|)>\lambda\}$. Then $\lambda^p|B_\lambda|$ is at most the sum of the integrals of $|u|^p$ and $M(|\nabla u|)^p$ over their respective superlevel sets. Both integrable tails vanish. The integrals of $|u|^p$ and $|\nabla u|^p$ over $B_\lambda$ vanish as well, so the bounds on the truncated function and its gradient give convergence in the full norm.
- [Strong $L^p$ bound for centered maximal averages](../level-set-bounds-for-centered-maximal-averages/strong-lp-bound-for-centered-maximal-averages.md)
- [Weak-gradient bound for bounded Lipschitz functions](weak-gradient-bound-for-lipschitz-functions.md)

## Expansion

Attach zero-set locality for the weak gradient (Remarks 2.4(1), p. 31) and its bounded-ball application (proof of Theorem 5.61, pp. 155–156). On each bounded ball, the difference $w=u-v_\lambda$ belongs to $W^{1,p}$: the input does by restriction, and the bounded Lipschitz extension and its weak partial derivatives are essentially bounded on a set of finite measure. Apply the positive-part formula (Theorem 2.3, pp. 29–30) to $w$ and $-w$. Both positive parts have zero weak gradient almost everywhere on $\{w=0\}$, so $w=w_+-(-w)_+$ also has zero weak gradient there. A countable cover by bounded balls gives agreement of the weak gradients almost everywhere on the good set, without assuming global $W^{1,p}$ membership of the extension.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.6, Theorem 5.61, p. 154; proof, pp. 154–156](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=157). For the bounded Lipschitz step see Theorem 3.31 and Remark 3.38, pp. 79–82; the pin supplies [line-derivative integration by parts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Rademacher.lean#L168-L175), [Rademacher’s theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Rademacher.lean#L384-L389), and [the Lipschitz bound for the derivative norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Basic.lean#L922-L927).
- Juha Kinnunen, Sobolev Spaces, Department of Mathematics, Aalto University (2026 edition), §5.1, Theorem 5.3(2), p. 122. https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf

