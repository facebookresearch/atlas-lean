# Interior $L^p$ bound for Sobolev difference quotients

Let $\Omega\subseteq\mathbb R^n$ be open, $1\le p<\infty$, and $u\in W^{1,p}(\Omega)$ be real. There is $C(n,p)<\infty$ such that for every open $V$ with closure compactly contained in $\Omega$,

$$
\|D^hu\|_{L^p(V;\mathbb R^n)}\le C(n,p)\,\|\nabla u\|_{L^p(\Omega;\mathbb R^n)}
$$

for all $0<|h|<\operatorname{dist}(V,\partial\Omega)$. If $\Omega=\mathbb R^n$, any nonzero step is allowed. Both vector norms integrate the $p$th power of the Euclidean length; $\nabla u$ is the weak gradient.

## Depends on

- [Coordinate difference quotients on an open set](coordinate-difference-quotients-on-an-open-set.md): the vector is formed from one quotient for each coordinate, with denominator $h$.
- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): first-order Sobolev membership is imposed on the larger domain.
- [Weak derivative of order `m` on a set](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): the gradient components are the weak first partial derivatives.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use Lebesgue measure and the Euclidean length in the vector-valued norm.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): for smooth $u$, integrate $\partial_j u(x+t e_j)$ along the segment from $0$ to $h$, with the orientation reversed for negative $h$.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the absolute segment average to the power $p$ is bounded by the average of the $p$th powers; at $p=1$ use the integral triangle inequality.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): interchange the spatial and segment integrals.
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md): translated copies of $V$ stay in $\Omega$ for the allowed steps, and translation preserves Lebesgue measure. Summing the coordinate estimates bounds the Euclidean vector norm up to a constant depending only on $n,p$.
- [Meyers–Serrin theorem (H = W)](../sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): approximate $u$ in $W^{1,p}(\Omega)$ by smooth functions on $\Omega$.
- [First Borel–Cantelli lemma for outer measures](../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md): take a subsequence with summably small measures of the sets where the approximation errors exceed successive thresholds. Outside one null set the approximants converge; for fixed $h$, the finitely many translated exceptional sets are still null.
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): apply the integral lower bound to the $p$th powers of the vector quotient lengths for this fixed step.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §2.5, “Difference quotients”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=54), Department of Mathematics, Aalto University, 2026, Theorem 2.32(1), printed p. 51; smooth-segment estimate and approximation proof, pp. 52–53.

## Related topics

- [Interior $H^2$ regularity](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/interior-h2-regularity.md): this is a general estimate for a Sobolev function, rather than a regularity gain for a solution of an elliptic equation.
