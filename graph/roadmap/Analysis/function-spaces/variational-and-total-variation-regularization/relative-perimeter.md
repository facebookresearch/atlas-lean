# Distributional perimeter relative to an open set

Let $d\ge 1$, let $\Omega\subseteq\mathbb R^d$ be nonempty and open, and let $E\subseteq\Omega$ be Lebesgue measurable. Its **perimeter in $\Omega$** is

$$
\operatorname{Per}(E;\Omega)=\sup_{\varphi}\int_E\operatorname{div}\varphi(x)\,dx\in[0,\infty].
$$

The supremum runs over continuously differentiable vector fields $\varphi:\Omega\to\mathbb R^d$ with compact support in $\Omega$ and Euclidean norm $|\varphi(x)|\le 1$ at every point. Here $\operatorname{div}\varphi=\sum_{i=1}^d\partial_i\varphi_i$. This is the variation test applied to the indicator $\mathbf 1_E$, with no requirement that $E$ have finite volume. The set has **finite perimeter in $\Omega$** when this supremum is finite.

## Depends on

- [Distributional total variation and the space $\mathrm{BV}(\Omega)$](multidimensional-total-variation-and-bv-space.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

None.

## Sources

- Connor Mooney, [*Minimal Surfaces*](https://webapps.math.uci.edu/~mooneycr/MinimalSurfaces_Notes.pdf), lecture notes, PDF dated 19 August 2015, §2.1, Definition 2 and the proof of Proposition 1, p. 4.
- Eleonora Ficola, [*Existence and duality results for BV solutions to linear-growth variational problems with measure data*](https://ediss.sub.uni-hamburg.de/bitstream/ediss/12068/1/Dissertation_Ficola.pdf), doctoral dissertation, University of Hamburg, 2025, §2.3, Definition 2.31 and the following paragraph, p. 28.
