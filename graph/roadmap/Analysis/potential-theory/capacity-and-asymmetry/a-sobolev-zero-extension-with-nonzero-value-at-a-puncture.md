# A Sobolev zero extension with nonzero limiting value at a puncture

Let $\Omega=B(0,1)\setminus\{0\}\subset\mathbb R^n$, $n\ge1$, and set $u(x)=1-|x|$ on $\Omega$. For every $1<p<\infty$, extending $u$ by zero on the complement gives a class in $W^{1,p}(\mathbb R^n)$. Nevertheless,

$$
u\in W^{1,p}_0(\Omega)\quad\Longleftrightarrow\quad p\le n.
$$

In particular, when $p>n$, a zero extension can be a whole-space Sobolev function without its restriction being a Sobolev limit of smooth functions compactly supported in $\Omega$.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Lebesgue measure on Euclidean spaces](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/README.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof sketch

The cone $U(x)=\max\{1-|x|,0\}$ is Lipschitz and compactly supported. Its weak gradient is bounded and vanishes outside the closed unit ball, so it belongs to every whole-space $W^{1,p}$ in the stated range. The literal zero extension takes value zero at the puncture, whereas $U(0)=1$; the two functions agree Lebesgue-almost everywhere.

For $1<p\le n$, the origin has zero Sobolev $p$-capacity. The continuous representative $U$ vanishes on the complement of $\Omega$ except at that one point. Thus it vanishes there $p$-quasieverywhere, as required by the zero-boundary characterization. For $p>n$, the origin has positive $p$-capacity. The exterior ball-average test would then require an average tending to zero at the origin itself. Instead, for $0<r<1$ the mean of $U$ on $B(0,r)$ lies between $1-r$ and $1$, and hence tends to one. Changing the value at the single point does not change any of these averages.

## Proof depends on

- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): compare the integral of the cone on the centered ball with the integrals of the two constant bounds.

## Expansion

Supply the inhomogeneous singleton-capacity threshold and the exterior vanishing criteria (quasicontinuous representative or ball averages) in Corollary 4.35 and Theorem 4.37.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, Example 4.40, p. 120](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=123); [Corollary 4.35, Remark 4.36 and Theorem 4.37, pp. 117–118](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=120). The singleton-capacity cases used in the example are [§4.2, Remark 4.12(2), p. 99](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=102) and [Remark 4.13 and Lemma 4.14, pp. 100–101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=103).
