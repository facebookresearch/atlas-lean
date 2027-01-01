# Critical Sobolev bound on cube mean oscillation

Let $n\ge1$, let $u\in W^{1,n}(\mathbb R^n)$ be real, and write $Du$ for its weak gradient. For each cube $Q=x+[-\ell/2,\ell/2]^n$ with $\ell>0$, let $u_Q=|Q|^{-1}\int_Q u$ denote its Lebesgue average. Then $u$ has bounded mean oscillation, with

$$
 [u]_{\mathrm{BMO}}:=\sup_Q\frac1{|Q|}\int_Q|u(y)-u_Q|\,dy
 \le C_n\|Du\|_{L^n(\mathbb R^n)}.
$$

The constant depends only on the dimension; the supremum ranges over all centers and side lengths.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/cube-coverings/coordinate-cube.md)
- [Spatial mean](../../../function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Comparison of $L^p$ seminorms for $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): on a cube with normalized volume, the mean absolute deviation is at most the $n$th root of the mean $n$th-power deviation. In the cube Poincaré bound, $\ell\,|Q|^{-1/n}=1$, so the local gradient norm is bounded by its whole-space norm.
- [Poincaré estimate using the gradient on the same cube](../../../function-spaces/sobolev-embedding-theorem/sobolev-oscillation-on-cubes/same-cube-poincare-estimate.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Remark 3.16(2), p. 73](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=76); [Theorem 3.12, pp. 70–71](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=73) (cube and oscillation estimate).
