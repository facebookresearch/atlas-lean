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
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Bounded Lipschitz extension from a maximal sublevel set](bounded-lipschitz-extension-from-a-maximal-sublevel-set.md): use the extensions that agree with the input off the exceptional set. On the good set their weak gradients also agree almost everywhere, by locality on coincidence sets.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): write $B_\lambda=\{|u|>\lambda\}\cup\{M(|\nabla u|)>\lambda\}$. Then $\lambda^p|B_\lambda|$ is at most the sum of the integrals of $|u|^p$ and $M(|\nabla u|)^p$ over their respective superlevel sets. Both integrable tails vanish. The integrals of $|u|^p$ and $|\nabla u|^p$ over $B_\lambda$ vanish as well, so the bounds on the truncated function and its gradient give convergence in the full norm.

## Expansion

Supply the strong maximal inequality of Theorem 5.3(2), the weak-gradient bound for globally Lipschitz functions, and equality of weak gradients almost everywhere on the coincidence set used on pp. 155–156.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.6, Theorem 5.61, p. 154; proof, pp. 154–156](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=157).
