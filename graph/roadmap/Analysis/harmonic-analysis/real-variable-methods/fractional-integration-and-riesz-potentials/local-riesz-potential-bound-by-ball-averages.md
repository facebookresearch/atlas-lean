# Local Riesz potential bound by ball averages

Let $0<\alpha<n$ and let $f$ be locally integrable on $\mathbb R^n$, meaning that $f$ is Lebesgue measurable and $\int_B |f(y)|\,dy<\infty$ on every bounded ball $B$. For every center $x\in\mathbb R^n$ and every $r>0$,

$$
\int_{B(x,r)}\frac{|f(y)|}{|x-y|^{n-\alpha}}\,dy\le C(n,\alpha)\,r^\alpha Mf(x).
$$

Here $Mf(x)=\sup_{s>0}|B(x,s)|^{-1}\int_{B(x,s)}|f(y)|\,dy$ uses all positive-radius Euclidean balls centered at $x$.

## Depends on

- [Euclidean Riesz potential](euclidean-riesz-potential.md): use the unnormalized Euclidean scalar kernel.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the truncated integral and the maximal averages use balls centered at the same point.
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): both sides may be nonnegative extended values.

## Proof depends on

- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): sum over successively smaller concentric annuli; the omitted center is null.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): on the annulus with outer radius $s$ and inner radius $s/2$, the kernel is at most $(s/2)^{\alpha-n}$ and the absolute mass is at most $|B(x,s)|Mf(x)$.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): the factors $s^\alpha$ for $s=2^{-k}r$ sum to $r^\alpha/(1-2^{-\alpha})$.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.2, “Representation formulas and Riesz potentials”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=132), Department of Mathematics, Aalto University, 2026, Lemma 5.16, printed p. 129; the maximal operator is Definition 5.1, p. 121.
- For the ball volume used in summing the annuli, see [volume of a Euclidean ball](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L308 "EuclideanSpace.volume_ball").

## Related topics

- [Dyadic maximal function](../dyadic-maximal-function/dyadic-maximal-function.md): dyadic intervals on the line are not the centered Euclidean balls in the statement.
