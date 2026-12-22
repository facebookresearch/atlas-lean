# Smooth representative from all local Sobolev orders

Fix an open set $\Omega\subseteq\mathbb R^n$, $n\ge1$, and one exponent $1\le p<\infty$. Suppose that the real function class $u$ lies in $W^{k,p}_{\mathrm{loc}}(\Omega)$ for every positive integer $k$: on every relatively compact open subset, $u$ and its weak derivatives through order $k$ belong to $L^p$. Then there is a single $v\in C^\infty(\Omega)$ with $v=u$ Lebesgue-almost everywhere on $\Omega$.

Here smoothness is asserted on $\Omega$ itself; no differential equation or boundary regularity is assumed.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Multi-indices of order at most `k`](../sobolev-classes-on-space-time-cylinders/multi-indices.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smooth here means continuously differentiable to every finite order on the open set.
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the smooth function represents the original class up to a Lebesgue-null set.

## Proof depends on

- [Partial derivatives preserve test functions](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/is-test-function-on-partial-deriv.md): a differentiated smooth compactly supported test is still a test on the same open set.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): reorder derivatives of the smooth test in the weak integral identity. Thus the coordinate weak derivatives of $D^\alpha u$ are the classes $D^{\alpha+e_j}u$; the higher orders needed to repeat the first-order embedding are available.
- [Sobolev–Gagliardo–Nirenberg embedding on bounded C¹ domains](../sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-embedding-on-domains.md): use the subcritical first-order gain on interior balls.
- [Comparison of $L^p$ seminorms for $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): on bounded interior sets this comparison only lowers an exponent; any gain comes from a Sobolev embedding.
- [Sobolev embedding into continuous functions on bounded Lipschitz domains](../../numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md): apply the first-order case above the dimension to each weak derivative on a ball.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): recover the increments of the absolutely continuous interval representatives.
- [Local smooth approximation of Sobolev functions by mollification](../sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md): identify coordinate derivatives locally before gluing.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.5, Remark 3.41 and the first-order embedding summary, pp. 83–84](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=86); [§2.6, Remark 2.37(2), interval weak derivatives, p. 56](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=59).
- For the derivative identifications used in the verification, see Kinnunen, [§1.1, Remark 1.3(1) and Lemma 1.4, pp. 3–4](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=6) and [§1.3, Lemma 1.14(1)–(2), pp. 9–10](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12). For gluing on overlaps, pinned Mathlib gives [equality on an open set of continuous functions agreeing almost everywhere there](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L113-L117).

## Related topics

- [Sobolev embedding theorem (Morrey regime)](sobolev-embedding.md)
