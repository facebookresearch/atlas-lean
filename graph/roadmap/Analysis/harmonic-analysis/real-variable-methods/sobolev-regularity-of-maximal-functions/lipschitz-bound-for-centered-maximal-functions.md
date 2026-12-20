# Lipschitz bound for centered maximal functions

Let $u:\mathbb R^n\to\mathbb R$ satisfy $|u(x)-u(y)|\le L|x-y|$ for all $x,y$, with $L\ge0$. Let $M$ take the supremum of centered ball averages of the absolute value. If $Mu$ is finite at some point, then it is finite everywhere and

$$
|Mu(x)-Mu(y)|\le L|x-y|\qquad(x,y\in\mathbb R^n).
$$

## Depends on

- [Centered maximal function on Euclidean space](centered-maximal-function-on-euclidean-space.md): the supremum is over open balls centered at the evaluation point.
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md): the Lipschitz bound uses Euclidean distance.

## Proof depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): Lebesgue measure is additive Haar measure on $\mathbb R^n$; translating a ball and its integrand preserves its average.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): for each fixed radius the difference of two averages of $|u|$ is bounded by the average of the absolute difference of the translates.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): the Lipschitz bound makes that last average at most $L|x-y|$ at every radius, giving both one-sided inequalities for the suprema.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.1, “Maximal operator on Sobolev spaces”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=125), Department of Mathematics, Aalto University, 2026, translation estimate following Theorem 5.3 and its Lipschitz conclusion, printed pp. 122–123.
