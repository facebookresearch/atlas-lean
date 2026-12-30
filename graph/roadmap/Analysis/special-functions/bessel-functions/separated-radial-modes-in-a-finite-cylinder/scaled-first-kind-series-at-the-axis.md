# The scaled first-kind series at the axis

For $\beta>0$ and an integer $\ell\ge0$, put $F(r)=I_\ell(\sqrt\beta\,r)$, where $I_\ell$ is the modified Bessel function of the first kind. Its defining series

$$
F(r)=\sum_{k=0}^\infty \frac{(\sqrt\beta\,r/2)^{2k+\ell}}{k!\,(k+\ell)!}
$$

converges absolutely for every real $r$ and can be differentiated twice term by term. The sum is $C^2$ on $\mathbb R$, is positive for $r>0$ and satisfies

$$
r^2 F''(r)+rF'(r)-(\beta r^2+\ell^2)F(r)=0\qquad(r>0).
$$

Its normalization at the axis is

$$
\lim_{r\downarrow0}\frac{F(r)}{r^\ell}=\frac{(\sqrt\beta/2)^\ell}{\ell!}.
$$

In particular $F(0)=1$ for $\ell=0$ and $F(0)=0$ for $\ell>0$.

## Depends on

- [Modified Bessel function of the first kind](../../elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i.md)
- [Terms of the modified Bessel series](../../elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i-term.md)
- [Convergence of a series in order](../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [A derivative vector at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [Power series of the exponential function](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md), for the summability of $\sum_k x^k/k!$ at $x=\beta r^2/4$.
- [Real power series differentiated term by term](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/differentiable-at-and-has-sum-real-deriv.md), for differentiability of a real power series represented on the whole line, with its termwise derivative.
- [Termwise higher derivatives on a real interval](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/has-sum-iterated-real-deriv-of-power-ser.md), for $F'$ and $F''$ as the sums of the once and twice differentiated series.
- [Unchanged radius after any number of real differentiations](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/radius-iterated-real-deriv-series.md), for the infinite radius of the differentiated series.
- [Norm of a term of a scalar power series](../../../sequences-and-series/power-series/norm-of-scalar-series-term.md) and [The radius from uniform coefficient bounds](../../../calculus-in-normed-spaces/analytic-maps/radius-of-convergence-of-multilinear-power-serie/the-radius-from-uniform-coefficient-bounds.md), for an infinite radius: the coefficient norms are $|c_n|$, and $|c_n|R^n$ is bounded for every $R>0$.
- [A function with a derivative at a point is continuous there](../../../calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md), for continuity of $F''$ and of the even series $G$.
- [The recursive factorial function](../../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md), for $k!=k\,(k-1)!$ and $(k+\ell)!=(k+\ell)\,(k+\ell-1)!$.
- [Equality with a real square root](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt-eq-iff-eq-sq.md), for $(\sqrt\beta)^2=\beta$.
- The comparison test for nonnegative series (plain text; Mathlib, `Summable.of_nonneg_of_le`), a power series representing its sum on its ball of convergence (plain text; Mathlib, `FormalMultilinearSeries.hasFPowerSeriesOnBall`), sums of convergent real series (plain text; Mathlib, `Summable.tsum_add`, `tsum_mul_left`), the passage from the sparse index $n=2k+\ell$ to $k$ and the removal of a zero first term before shifting $k\mapsto k-1$ (plain text; Mathlib, `Function.Injective.tsum_eq` with `Function.Injective.summable_iff` to transfer summability of the zero-padded coefficient sequences, and `Summable.tsum_eq_zero_add`), and a nonnegative summable series dominating each of its terms (plain text; Mathlib, `Summable.le_tsum`).

## Expansion

- Formalize the statement.

## Sources

The series properties and normalization at the axis are derived here from the linked definition of $I_\ell$. For the choice of argument $\sqrt\beta\,r$ in the radial equation:

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=286), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.2.3, cap and lateral data (8.2.11)–(8.2.12), the homogeneous separated Laplace equation, (8.2.13), and its regular radial solution, p. 276; §4.1.2, Proposition 4.1.1, p. 129. See §6.3.1, (6.3.3), p. 219, for the polar Laplacian and Example 4.2.4, p. 133, for the periodic angular factor.
