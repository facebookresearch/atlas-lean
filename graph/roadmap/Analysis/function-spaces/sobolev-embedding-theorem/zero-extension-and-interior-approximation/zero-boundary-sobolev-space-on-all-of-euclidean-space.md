# The zero-boundary Sobolev space on Euclidean space

For $1\le p<\infty$ the first-order Sobolev spaces on $\mathbb R^n$ satisfy

$$
 W^{1,p}_0(\mathbb R^n)=W^{1,p}(\mathbb R^n).
$$

In particular every $u\in W^{1,p}(\mathbb R^n)$ can be approximated in its $W^{1,p}$ norm by smooth functions compactly supported in $\mathbb R^n$.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../mem-sobolev-wk.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Compact interior support gives zero Sobolev boundary values](compact-interior-support-gives-zero-boundary-values.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [The closure of a subset of a topological space is closed](../../../../Topology/topological-spaces/closure-is-closed.md)
- [Expanding-ball cutoffs with uniformly bounded gradients](expanding-ball-cutoffs-with-uniformly-bounded-gradients.md)
- [Sobolev-norm convergence under expanding-ball cutoffs](sobolev-norm-convergence-under-expanding-ball-cutoffs.md)

## Expansion


The expanding-ball cutoffs and the convergence estimate using the weak product rule give compactly supported approximants that converge in $W^{1,p}(\mathbb R^n)$. To conclude, apply the compact-interior-support criterion to put each cutoff product in $W^{1,p}_0(\mathbb R^n)$, then use closedness in $W^{1,p}(\mathbb R^n)$ to put the limit there.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.9, Lemma 1.28 and proof, pp. 24–25](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=27) (whole-space equality for finite $p$).
- Kinnunen, [§1.9, Definition 1.23, p. 21](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=24) (the zero-boundary space and its norm).
