# Poincaré inequality on cubes

**Theorem (Kinnunen, §3.2, Theorem 3.12, pp. 70–71).** Let $n\ge 1$, let $\Omega\subseteq\mathbb R^n$ be open, and let $1\le p<\infty$. Suppose $u$ is a real function in $W^{1,p}_{\mathrm{loc}}(\Omega)$, meaning that $u$ and its weak first derivatives belong to $L^p$ on every open subset compactly contained in $\Omega$. Write $Du$ for the weak gradient and $|Du|$ for its Euclidean norm. For a closed axis-parallel cube $Q\subset\Omega$ of side length $\ell>0$, write $|Q|$ for its Lebesgue volume and $u_Q=|Q|^{-1}\int_Q u$ for its average. There is a constant $C_{n,p}$ depending only on $n$ and $p$ such that, for every such cube,

$$
\left(\frac{1}{|Q|}\int_Q |u-u_Q|^p\right)^{1/p}
\le C_{n,p}\,\ell\left(\frac{1}{|Q|}\int_Q |Du|^p\right)^{1/p}.
$$

**Proof.** For smooth $u$, write $Q=\prod_{j=1}^n[a_j,b_j]$ and join $y,z\in Q$ by replacing the coordinates of $y$ by those of $z$, one at a time. The fundamental theorem of calculus, Hölder's inequality on each coordinate interval, and the power bound for a sum of $n$ nonnegative terms give

$$
|u(z)-u(y)|^p\le n^p\ell^{p-1}\sum_{j=1}^n\int_{a_j}^{b_j}|Du(z_1,\ldots,z_{j-1},t,y_{j+1},\ldots,y_n)|^p\,dt.
$$

Hölder's inequality for the normalized average in $y$ bounds $|u(z)-u_Q|^p$ by the average of $|u(z)-u(y)|^p$. Integrate in $z$ and apply Fubini: in each summand the $n$ used coordinates give the integral of $|Du|^p$ over $Q$, and the $n+1$ unused coordinates give $\ell^{n+1}$. Dividing this factor by $|Q|=\ell^n$ leaves $\ell$. The unnormalized inequality is therefore $\int_Q|u-u_Q|^p\le n^{p+1}\ell^p\int_Q|Du|^p$.

For general $u$, take smooth approximants converging in $W^{1,p}$ on the interior of $Q$. Their cube averages converge by Hölder's inequality, and a subsequence converges almost everywhere on $Q$. Fatou's lemma on the oscillation side and convergence in $L^p$ on the gradient side pass the estimate to $u$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/cube-coverings/coordinate-cube.md)
- [Spatial mean](../../../function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Comparison of $L^p$ seminorms for $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): compare the first and $p$th moments for the normalized cube average.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Theorem 3.12 and its proof, pp. 70–71](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=73).
