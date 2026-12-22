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

## Proof depends on

- [Clipping is 1-Lipschitz](../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/stochastic-free-boundary-tumour-control-model/abs-clip-sub-clip-le.md): extend the restriction on the good set by McShane's theorem, then clip at $\pm\lambda$. This keeps its Lipschitz bound and fixes the prescribed values there.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the $L^1$ tails of $|u|$ and $|Du|$ vanish. Remark 5.62 bounds the maximal-function superlevel measure by a tail of $|Du|$ itself, not by an integral of its maximal function.

## Expansion

Attach the endpoint two-point bound (Remark 5.38), localized maximal estimate (Remark 5.62), the real Lipschitz extension from an arbitrary subset (Theorem 5.59, p. 153), and equality of weak gradients on the coincidence set (Remarks 2.4(1,3)) used in the truncation proof.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§5.6, Remark 5.62, p. 156](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=159) (endpoint assertion), [Theorem 5.61 and proof, pp. 154–156](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=157) (the two conclusions and construction), and [Theorem 5.59, p. 153](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=156) (real Lipschitz extension).
- Same text, [§5.4, Remark 5.38, p. 145](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=148) and [§5.3, Remarks 5.23(1), pp. 134–135](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=137) (endpoint pointwise estimate); [§2.1, Remarks 2.4(1,3), p. 31](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=34) (gradient locality); [§3.4, Theorem 3.31, p. 79](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=82) and [Remark 3.38, p. 82](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=85) (weak gradient of a bounded Lipschitz function).
