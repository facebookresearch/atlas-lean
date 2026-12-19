# Exponential oscillation of critical Sobolev data

Let $n\ge1$ and let $u\in W^{1,n}(\mathbb R^n)$ be real with $G=\|Du\|_{L^n(\mathbb R^n)}>0$. There exist constants $a_n>0$ and $C_n<\infty$, depending only on $n$, such that for every cube $Q=x+[-\ell/2,\ell/2]^n$ of side $\ell>0$,

$$
 \frac1{|Q|}\int_Q \exp\!\left(a_n\frac{|u(x)-u_Q|}{G}\right)\,dx\le C_n,
 \qquad u_Q=\frac1{|Q|}\int_Q u(x)\,dx.
$$

More precisely, if $b=[u]_{\mathrm{BMO}}=\sup_Q |Q|^{-1}\int_Q |u-u_Q|>0$, there are dimensional constants $c_1,c_2>0$ for which

$$
 \frac1{|Q|}\int_Q e^{\gamma|u(x)-u_Q|}\,dx
 \le 1+\frac{c_1\gamma b}{c_2-\gamma b}
 \quad\text{whenever }0<\gamma<c_2/b.
$$

In particular every real $u\in W^{1,n}(\mathbb R^n)$ belongs to $L^q_{\mathrm{loc}}(\mathbb R^n)$ for each $1\le q<\infty$. The exponential bound concerns the centered oscillation, not the uncentered exponential on all of $\mathbb R^n$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/cube-coverings/coordinate-cube.md)
- [Spatial mean](../../../function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bounded mean oscillation on cubes](bounded-mean-oscillation-on-cubes.md)

## Proof depends on

- [Critical Sobolev bound on cube mean oscillation](critical-sobolev-bound-on-cube-mean-oscillation.md): the cube oscillation seminorm is controlled by the global gradient norm, so the exponent in the John–Nirenberg bound can be chosen inversely proportional to that gradient norm.
- [John–Nirenberg exponential bound on cubes](john-nirenberg-exponential-bound-on-cubes.md)

## Expansion


The John–Nirenberg exponential bound on cubes supplies the estimate used in Kinnunen, §3.2, Remark 3.16(3), with the choice $\gamma=c_2/(2b)$ when $b>0$. The arbitrary-dimensional John–Nirenberg proof remains to be supplied, and the critical Sobolev bound on cube mean oscillation still needs its proof dependencies expanded.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Remark 3.16(2–3), p. 73](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=76), specifically the estimate obtained by choosing the exponential parameter and the finite local powers that follow.

## Related topics

- [John–Nirenberg inequality](exists-volume-abs-sub-average-gt-le.md): the existing interval result bounds the distribution of the deviation using its BMO seminorm.
