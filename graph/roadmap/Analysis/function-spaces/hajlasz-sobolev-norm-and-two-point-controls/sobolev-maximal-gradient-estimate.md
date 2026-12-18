# The maximal gradient supplies a Sobolev two-point control

For every integer $n\ge 1$ there is a finite constant $C_n>0$ such that for every $1<p<\infty$ and every real Lebesgue $L^p$ class $u\in W^{1,p}(\mathbb R^n)$, the function $C_nM(|Du|)$ belongs to $\mathcal D(u)$. Here $Du=(D_1u,\ldots,D_nu)$ is the weak gradient, lengths are Euclidean, and the centered maximal average is

$$
M(|Du|)(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)} |Du(z)|\,dz,
$$

with $B(x,r)=\{z\in\mathbb R^n:|z-x|<r\}$ and $|B(x,r)|$ its Lebesgue volume. In particular, for any fixed measurable representative of $u$, one can choose a single Lebesgue-null set $N$ such that the maximal values are finite on $\mathbb R^n\setminus N$ and

$$
|u(x)-u(y)|\le C_n|x-y|\bigl(M(|Du|)(x)+M(|Du|)(y)\bigr)
$$

for all distinct $x,y\in\mathbb R^n\setminus N$.

## Depends on

- [The infimum norm of two-point controls](the-infimum-norm-of-two-point-controls.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Maximal-gradient estimate for continuously differentiable functions](smooth-maximal-gradient-estimate.md)
- [Strong $L^p$ bound for centered maximal averages](../../harmonic-analysis/real-variable-methods/level-set-bounds-for-centered-maximal-averages/strong-lp-bound-for-centered-maximal-averages.md)

## Sources

- Juha Kinnunen, Sobolev Spaces, Department of Mathematics, Aalto University, 2026 edition, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf, §5.4, Theorem 5.37, pp. 144–145.
