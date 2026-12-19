# Lipschitz approximation with small disagreement in $W^{1,1}$

Fix $n\ge1$ and a measurable representative of a real function $u\in W^{1,1}(\mathbb R^n)$. Given $\varepsilon>0$, there is a globally Lipschitz $v:\mathbb R^n\to\mathbb R$ in $W^{1,1}(\mathbb R^n)$ satisfying both

$$
 \bigl|\{x\in\mathbb R^n:v(x)\ne u(x)\}\bigr|<\varepsilon,
 \qquad
 \|v-u\|_{W^{1,1}(\mathbb R^n)}<\varepsilon.
$$

Here set size is Lebesgue measure. The full norm of $v-u$ is its $L^1$ norm plus the sum of the $L^1$ norms of its first weak partial derivatives. Global Lipschitz continuity means that $|v(x)-v(y)|\le L|x-y|$ for some finite $L$ and all $x,y\in\mathbb R^n$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Euclidean space $\mathbb{R}^n$](../../function-spaces/sobolev-embedding-theorem/e.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Real Lipschitz extension with the same constant](real-lipschitz-extension-with-the-same-constant.md)
- [Decay of superlevel measures for the maximal gradient](decay-of-superlevel-measures-for-the-maximal-gradient.md)

## Proof depends on

- [Two-point and Hölder bounds from fractional gradient averages](fractional-maximal-averages-of-sobolev-gradients/two-point-and-holder-bounds-from-fractional-gradient-averages.md): use order zero and one common exceptional null set for all pairs.
- [Clipping is 1-Lipschitz](../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/stochastic-free-boundary-tumour-control-model/abs-clip-sub-clip-le.md): clipping to $[-\lambda,\lambda]$ preserves the prescribed values on the good set.
- [Bounded Lipschitz representatives on Euclidean space](../../function-spaces/sobolev-embedding-theorem/lipschitz-representatives-and-gradient-length/bounded-lipschitz-representatives-on-euclidean-space.md): the clipped extension has bounded weak derivatives.
- [Gradient length from centered oscillations](../../function-spaces/sobolev-embedding-theorem/lipschitz-representatives-and-gradient-length/gradient-length-from-centered-oscillations.md): the gradient of the $2C_n\lambda$-Lipschitz clipped extension has length at most $2C_n\lambda$ almost everywhere, which bounds each weak partial derivative.
- [Weak gradients of minima and maxima](../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/weak-gradients-of-minima-and-maxima.md): use equality of the weak gradients on the coincidence set, locally on bounded balls.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): control the function and gradient integrals on the shrinking exceptional sets.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf), Department of Mathematics, Aalto University, 2026, §5.6, [Theorem 5.61 and proof, pp. 154–156](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=157) (both conclusions and the construction for $1<p<\infty$), [Remark 5.62, p. 156](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=159) (the endpoint $p=1$ and replacement tail estimate); §1.2, p. 5 (norm and representatives).
- Same notes, §5.4, Remark 5.38, p. 145, and §5.3, Remarks 5.23(1), pp. 134–135 (endpoint pointwise estimate); §5.5, Definition 5.51 and Corollary 5.53, p. 150 (common null set and localized estimate at order zero); §5.6, Theorem 5.59, p. 153 (extension).
- Same notes, §3.4, Theorem 3.31 and proof, pp. 79–81 (bounded Lipschitz functions and the bound on each weak partial), Remark 3.38, p. 82 (gradient length); §2.2, Remarks 2.4(1,3), p. 31 (locality on the coincidence set).
