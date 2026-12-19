# A Sobolev zero extension with nonzero limiting value at a puncture

Let $\Omega=B(0,1)\setminus\{0\}\subset\mathbb R^n$, $n\ge1$, and set $u(x)=1-|x|$ on $\Omega$. Let $E_0u$ be $u$ on $\Omega$ and zero on its complement. For every $1<p<\infty$, $E_0u$ represents the same $W^{1,p}(\mathbb R^n)$ class as the continuous cone $U(x)=\max\{1-|x|,0\}$. In particular $E_0u(0)=0$, but $\lim_{\Omega\ni x\to0}u(x)=U(0)=1$. In this exponent range,

$$
u\in W^{1,p}_0(\Omega)\quad\Longleftrightarrow\quad p\le n.
$$

In particular, when $p>n$, a zero extension can be a whole-space Sobolev function without its restriction being a Sobolev limit of smooth functions compactly supported in $\Omega$.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): almost-everywhere equality and the Sobolev norms use Lebesgue volume on the ambient Euclidean space.
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof sketch

For $1<p\le n$, the continuous cone is quasicontinuous and its only nonzero value outside $\Omega$ is on a set of zero Sobolev $p$-capacity. Corollary 4.35 therefore gives membership. For $p>n$, Remark 4.36 would require a continuous whole-space representative that vanishes at every exterior point, including the origin. It agrees with $u$ almost everywhere on the open punctured ball, hence everywhere there by continuity, so its limit at the origin is one instead. The example also uses the exterior ball-average criterion: the means at the origin tend to one, and this point cannot be discarded as a capacity-zero exception.

## Proof depends on

- [Atomless measures have null singletons](../../../MeasureTheory/measures/atomless-measures/null-singleton-class.md): Euclidean Lebesgue volume in positive dimension assigns zero mass to the origin, so changing its value changes neither the Sobolev class nor any ball integral.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): every nonempty open ball in $\Omega$ has positive volume, so a continuous candidate equal to $u$ almost everywhere on $\Omega$ equals it throughout $\Omega$.
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): compare the integral of the continuous cone $U$ on the centered ball with the integrals of the two constant bounds.
- [Exterior quasieverywhere vanishing implies zero Sobolev boundary values](exterior-quasieverywhere-vanishing-implies-zero-sobolev-boundary-values.md)
- [Continuous extension criterion above the dimension](capacity-and-zero-sobolev-boundary-values/continuous-extension-criterion-above-the-dimension.md)

## Expansion


Exterior quasieverywhere vanishing gives zero Sobolev boundary values for the cone when the puncture has zero capacity. The cutoff lemma belongs to the proof of that sufficiency theorem. Above the dimension, the continuous extension criterion rules out zero boundary values at the puncture. Attach the singleton-capacity results for $1<p<n$, $p=n$, and $p>n$ from [Inhomogeneous Sobolev capacity: balls and points](inhomogeneous-sobolev-capacity-balls-and-points/README.md), and the exterior ball-average criterion from [Capacity and zero Sobolev boundary values](capacity-and-zero-sobolev-boundary-values/README.md).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, Example 4.40, p. 120](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=123); [Corollary 4.35, Remark 4.36 and Theorem 4.37, pp. 117–118](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=120). The singleton-capacity cases used in the example are [§4.2, Remark 4.12(2), p. 99](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=102) and [Remark 4.13 and Lemma 4.14, pp. 100–101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=103). For the bounded Lipschitz cone’s whole-space regularity, see [Theorem 3.31, pp. 79–80](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=82).
