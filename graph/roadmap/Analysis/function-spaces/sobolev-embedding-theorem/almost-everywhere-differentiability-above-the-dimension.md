# Almost-everywhere differentiability above the Sobolev dimension threshold

Let $n\ge1$ and $n<p\le\infty$. Let $u$ be a real class in $W^{1,p}_{\mathrm{loc}}(\mathbb R^n)$: the function and all its first weak partial derivatives belong to $L^p$ on every relatively compact open subset. Let $v$ be its continuous representative, obtained locally from Morrey’s inequality, and let $G$ represent its weak gradient. For Lebesgue-almost every $x\in\mathbb R^n$,

$$
\lim_{\substack{y\to x\\y\ne x}}
\frac{|v(y)-v(x)-G(x)\cdot(y-x)|}{|y-x|}=0.
$$

Thus $v$ is Fréchet differentiable at such an $x$, with differential $h\mapsto G(x)\cdot h$. The displacement $y-x$ may approach zero from any direction; the assertion concerns the continuous representative, not arbitrary pointwise versions of $u$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](e.md)
- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): use each first coordinate derivative on relatively compact open subsets; together these derivatives give the weak gradient represented by $G$.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): $v$ is continuous and agrees with the Sobolev class almost everywhere; changing its values on a null set need not preserve the conclusion for that version.
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): work on bounded cubes. Use $q=p$ if $p<\infty$; for $p=\infty$ fix any finite $q>n$, since the function and its weak partials then belong locally to $L^q$.
- [Lebesgue differentiation theorem for doubling measures](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): for finite $q>n$, apply Lebesgue differentiation on centered closed balls to the locally integrable functions $z\mapsto |G(z)-a|^q$ for all $a\in\mathbb Q^n$. There is a single null set outside which their ball averages converge to $|G(x)-a|^q$ simultaneously.
- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): write $\operatorname{avg}_B$ for the Lebesgue average on $B$. On balls centered at such an $x$, Minkowski bounds $(\operatorname{avg}_B |G-G(x)|^q)^{1/q}$ by $(\operatorname{avg}_B |G-a|^q)^{1/q}+|a-G(x)|$. Its limsup is at most $2|a-G(x)|$ for every rational vector $a$, hence zero. The same vanishing holds on shrinking centered cubes, since the integrand is nonnegative and each cube lies in a concentric ball with a fixed volume ratio.
- [Partial derivatives of test functions integrate to zero](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/integral-partial-deriv-eq-zero.md): fix a good point $x$ and write $A(z)=v(x)+G(x)\cdot(z-x)$. For a smooth test $\varphi$ compactly supported inside a cube, $A\varphi$ is also a test. Expanding $\partial_i(A\varphi)$ under the integral shows that the weak partial of $A$ is the constant $G_i(x)$. Thus the affine remainder $w=v-A$ has weak gradient $G-G(x)$ there.
- [Morrey estimate with the gradient on the same cube](morrey-estimate-with-the-gradient-on-the-same-cube.md): for finite $q>n$, this gives the continuous representative $v$ on $\mathbb R^n$. For the affine remainder, the two-point bound uses $|y-x|^{1-n/q}\|G-G(x)\|_{L^q(Q)}$ on any closed axis-parallel cube $Q$ containing $x$ and $y$.
- [Density of full-measure sets](../../../MeasureTheory/measures/regular-measures/almost-everywhere-properties-hold-on-a-dense-set.md) and [equality of continuous maps that agree on a dense set](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): identify the continuous representative of the remainder with $v-A$ at every point.
- [Spatial mean](../sobolev-classes-on-space-time-cylinders/spatial-mean.md): choose the cube $Q$ centered at $x$ of side $\ell=4|y-x|$, so $x,y$ are interior points. Here $\operatorname{avg}_Q h=|Q|^{-1}\int_Q h$. The local Morrey estimate (3.24) for the continuous remainder gives $|w(y)-w(x)|\le C(n,q)\ell(\operatorname{avg}_Q|G-G(x)|^q)^{1/q}$. On each fixed cube the bound extends from a full-measure set of pairs to every interior pair by continuity. Divide by $|y-x|$ and use $w(x)=0$: the limit holds for every approach to $x$, not only almost every approaching point.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.3, Theorem 3.28 and its proof, p. 78](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=81); [(3.24), p. 76, and Remarks 3.25(1), (3), p. 77](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=79).
- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §3.3: [Remarks 3.25(1), (3), p. 77](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=80) for the continuous representative and the local bound; [proof of Theorem 3.28, p. 78](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=81) for the use of [(3.24), p. 76](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=79) on the affine remainder.
- Pinned Mathlib supplies [agreement on an open set of continuous functions equal almost everywhere there](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L113-L117), applied on overlaps with Lebesgue measure. Its [Rademacher theorem for Lipschitz maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Rademacher.lean#L384-L389) gives almost-everywhere differentiability, but does not assume the local Sobolev hypotheses or identify the derivative with the weak gradient here.
- Mathlib v4.36.0, [`MeasureTheory.Measure.dense_of_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L107-L110) and [`Continuous.ext_on`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Hausdorff.lean#L516-L519), for uniqueness of the continuous representative.

## Related topics

- [Sobolev embedding theorem (Morrey regime)](sobolev-embedding.md)
