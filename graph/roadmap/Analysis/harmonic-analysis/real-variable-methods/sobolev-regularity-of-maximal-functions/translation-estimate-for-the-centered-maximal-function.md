# Translation estimate for the centered maximal function

Let $n\ge 1$ and let $f$ be a real locally Lebesgue-integrable function on $\mathbb R^n$. Write $Mf$ for the supremum of the averages of $|f|$ over open balls centered at the point of evaluation. For $a\in\mathbb R^n$ set $f_a(y)=f(y+a)$. Then

$$
M(f_a)(x)=Mf(x+a)\qquad (x\in\mathbb R^n)
$$

as an equality in $[0,\infty]$. At every $x$ where $Mf(x)$ and $Mf(x+a)$ are both finite,

$$
|Mf(x+a)-Mf(x)|\le M(f_a-f)(x).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md): the translation vector and the Euclidean distance.
- [Centered maximal function on Euclidean space](centered-maximal-function-on-euclidean-space.md): the extended-valued maximal operator on locally integrable functions.

## Proof depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): translation invariance of Lebesgue volume on the additive group $\mathbb R^n$.
- [Invariance of the lower Lebesgue integral under $x \mapsto x - g$](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-right-eq-self.md): invariance of nonnegative integrals under translation.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): comparison of integrals of nonnegative functions.
- [Additivity of the integral when one function is measurable](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md): additivity for nonnegative measurable summands.

## Expansion

- Subadditivity of the centered maximal operator on locally integrable functions.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.1, “Maximal operator on Sobolev spaces”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=126), Department of Mathematics, Aalto University, 2026, Theorem 5.4, inequality (5.5) and its difference-quotient proof, printed p. 123; Theorem 5.3(2), p. 122, and §2.5, Theorem 2.32, pp. 51–54.
