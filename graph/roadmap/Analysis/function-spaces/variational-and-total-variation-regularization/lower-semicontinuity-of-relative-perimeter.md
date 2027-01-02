# Lower semicontinuity of relative perimeter

Let $d\ge 1$ and let $\Omega\subseteq\mathbb R^d$ be nonempty and open. Suppose $E,E_1,E_2,\ldots$ are Lebesgue measurable subsets of $\Omega$ whose indicators satisfy $\mathbf 1_{E_k}\to\mathbf 1_E$ in $L^1_{\mathrm{loc}}(\Omega)$, meaning that for every compact $K\subseteq\Omega$,

$$
\lim_{k\to\infty}\int_K |\mathbf 1_{E_k}-\mathbf 1_E|\,dx=0.
$$

Then the distributional perimeters in $\Omega$ satisfy

$$
\operatorname{Per}(E;\Omega)\le\liminf_{k\to\infty}\operatorname{Per}(E_k;\Omega).
$$

## Depends on

- [Distributional perimeter relative to an open set](relative-perimeter.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Distributional perimeter relative to an open set](relative-perimeter.md)

## Sources

- Connor Mooney, [*Minimal Surfaces*](https://webapps.math.uci.edu/~mooneycr/MinimalSurfaces_Notes.pdf), lecture notes, PDF dated 19 August 2015, §2.1, Proposition 1 and proof, p. 4.
- Eleonora Ficola, [*Existence and duality results for BV solutions to linear-growth variational problems with measure data*](https://ediss.sub.uni-hamburg.de/bitstream/ediss/12068/1/Dissertation_Ficola.pdf), doctoral dissertation, University of Hamburg, 2025, §2.3, Proposition 2.32, p. 28.
