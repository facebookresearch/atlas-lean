# A branch point fixes the Taylor radius

For $M,\delta>0$ and $m>1$ suppose that $p_m=m/(m-1)$ is not an integer. Let $a_m=(m\,2^{1/m}/(m-1))\,\delta/M$. The Taylor series at zero of the solution germ $w_m$ has radius exactly $a_m$: the germ extends holomorphically throughout $|z|<a_m$, and $-a_m$ is a branch point for the powered factor in the separated solution. In particular the germ has no single-valued holomorphic extension across that point from this disc.

Here $w_m$ solves $w_m'(z)=M((1+w_m(z)/\delta)/2)^{1/m}$ with $w_m(0)=0$. The powered factor is $(1+z/a_m)^{p_m}$. Both powers use the principal logarithm near $z=0$.

## Depends on

- [A root field on the state disc](a-root-field-on-the-state-disc.md)
- [Holomorphic Germs](../several-complex-variables/rings-of-convergent-power-series/holomorphic-germs.md)
- [Taylor Series](../several-complex-variables/rings-of-convergent-power-series/taylor-series.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Values of a multivalued complex power](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/branches-of-complex-powers-and-exponentials/values-of-a-multivalued-complex-power.md)
- [Analytic continuation along a curve](../analytic-function-spaces/analytic-continuation-and-monodromy/analytic-continuation-along-a-curve.md)

## Proof depends on

- [Separated solution of the root equation](solution-germ-by-separation-at-the-origin.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Monodromy of the logarithm around zero](monodromy-of-the-logarithm-around-zero.md)
- [Values of a nonintegral power differ by a fixed factor](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/branches-of-complex-powers-and-exponentials/values-of-a-nonintegral-power-differ-by-a-fixed-factor.md): the multiplier between consecutive values is $e^{2\pi i p_m}\ne 1$.
- [Uniqueness of analytic continuation along a fixed curve](../analytic-function-spaces/analytic-continuation-and-monodromy/uniqueness-along-a-fixed-curve.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [The continuation radius of a holomorphic function at 0 is its Taylor radius](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/rational-and-meromorphic-asymptotics/poles-and-periodicity/continuation-radius-taylor-radius.md)
- [Identity principle for analytic functions on a connected set](../analytic-function-spaces/analytic-continuation-and-monodromy/identity-principle-for-analytic-functions.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=124), AMS Graduate Studies in Mathematics 140, §4.1, printed p. 113, the branch-point and convergence-radius sentence following the explicit solution on p. 113, here restricted to a nonintegral exponent in that formula.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=15), v1.10, §1.2.1, Proposition 1.2.1, p. 15, states the exponential addition law used to compare adjacent power values.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, ed. 1.6, §3.4, Proposition 3.4.2(a), p. 48. (not read; unverified)
- J. C. Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*, “The Complex Power Function”](https://complex-analysis.com/content/power_function.html), English web edition (2024), opening definition and integer-indexed branch formula; chapter 2, “The Logarithmic Function,” Example 2, for the logarithms of $1$. Teschl, §4.1, p. 113, gives the ODE solution and states its branch-point obstruction, not the multiplier calculation.
