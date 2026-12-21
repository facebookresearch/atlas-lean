# Mean oscillation on a real interval from the weak derivative

Let $u\in W^{1,1}_{\mathrm{loc}}(\mathbb R)$ be real valued, with weak derivative $g$. For each $x\in\mathbb R$ and $r>0$ put $I=(x-r,x+r)$ and $u_I=|I|^{-1}\int_I u$. There is a constant $C$ independent of $u,x,r$ such that

$$
\frac{1}{|I|}\int_I |u-u_I|\le C r\,\frac{1}{|I|}\int_I |g|.
$$

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): use first order and exponent one on relatively compact open intervals.
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Spatial mean](../../../function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Lebesgue measure of an open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md)

## Proof depends on

- [Nikodym’s characterization by absolute continuity on coordinate lines](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/nikodym-characterization-on-coordinate-lines.md): use the forward implication in dimension one on $I$. The transverse space $\mathbb R^0$ has just one point of mass one, so its only slice cannot be exceptional.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): apply it on closed segments whose two endpoints lie in the open interval.
- [Norm bound on an interval in either orientation](absolute-bound-for-an-oriented-integral.md)
- [Bochner integral under almost everywhere equality](integral-unchanged-by-null-modification.md): the derivative of the representative agrees almost everywhere with the weak derivative.
- [Monotonicity of a nonnegative integral under almost inclusion](set-integral-comparison-under-almost-inclusion.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Bochner integral of a difference](integrating-a-difference.md)
- [Norm of an integral under a constant bound](integral-norm-under-a-constant-bound.md): first average the difference of two values, then the absolute deviation from the mean.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University lecture notes, PDF of 20 September 2026, [§5.5, first ball inequality after Definition 5.51, p. 150](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=153) (dimension one). The [interval calculation opening §5.3, pp. 132–133](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=135) treats smooth functions. For the representative and its increments see [§2.6, Theorems 2.34 and 2.36, p. 55](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58), and [Remark 2.37(2) and the forward proof, pp. 56–58](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=59).
