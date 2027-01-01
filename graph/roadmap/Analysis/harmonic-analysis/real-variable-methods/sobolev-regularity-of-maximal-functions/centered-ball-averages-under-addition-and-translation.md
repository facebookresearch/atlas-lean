# Centered ball averages under addition and translation

Let $n\ge 1$ and let $f,g:\mathbb R^n\to\mathbb R$ be locally Lebesgue-integrable. For $x\in\mathbb R^n$ and $r>0$, write $B(x,r)$ for the open Euclidean ball of radius $r$ centered at $x$, and $|B(x,r)|$ for its Lebesgue measure. For a real locally integrable function $u$, set

$$
A_r u(x)=\frac{1}{|B(x,r)|}\int_{B(x,r)}|u(y)|\,dy,
\qquad Mu(x)=\sup_{r>0} A_r u(x).
$$

For $a\in\mathbb R^n$ define $f_a(y)=f(y+a)$. The centered maximal operator is subadditive and commutes with translation: for every $x,a\in\mathbb R^n$,

$$
M(f+g)(x)\le Mf(x)+Mg(x),\qquad M(f_a)(x)=Mf(x+a).
$$

Both statements hold in $[0,\infty]$, including when a supremum is infinite.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Centered maximal function on Euclidean space](centered-maximal-function-on-euclidean-space.md)

## Proof depends on

- [Positive volume of Euclidean open balls](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/densities-of-euclidean-sets/positive-volume-of-euclidean-open-balls.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): Lebesgue measure is translation invariant and finite on compact sets.
- [Invariance of the lower Lebesgue integral under $x\mapsto x-g$](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-right-eq-self.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Additivity of the integral when one function is measurable](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.1, “Maximal operator on Sobolev spaces”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=126), Department of Mathematics, Aalto University, 2026, Theorem 5.4, inequality (5.5) and its difference-quotient proof, printed p. 123; Theorem 5.3(2), p. 122, and §2.5, Theorem 2.32, pp. 51–54 (not read; unverified).
