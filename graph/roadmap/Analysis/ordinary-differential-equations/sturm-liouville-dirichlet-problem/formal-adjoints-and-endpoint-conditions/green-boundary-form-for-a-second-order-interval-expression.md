# Green boundary form for a second-order expression on an interval

Let $Au=au''+bu'+cu$ on $[0,1]$, with $a\in C^2$, $b\in C^1$ and $c\in C$; the functions acted upon are complex-valued. Use $\langle v,u\rangle=\int_0^1\overline{v(x)}u(x)\,dx$, where the bar denotes complex conjugation. Let $A^\sharp v=(\overline a\,v)''-(\overline b\,v)'+\overline c\,v$. For all $u,v\in C^2([0,1];\mathbb C)$,

$$
 \langle v,Au\rangle-\langle A^\sharp v,u\rangle
 =\left[a(\overline v\,u'-\overline{v'}\,u)+(b-a')\overline v\,u\right]_0^1.
$$

The bracket is the value at one minus the value at zero; derivatives at those endpoints are taken from inside the interval.

## Depends on

- [Formal adjoint of a second-order expression on an interval](formal-adjoint-of-a-second-order-interval-expression.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Right derivative of the pressure](../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/pressure-right-deriv.md): take the right-hand derivative at zero.
- [Left derivative of the pressure](../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/pressure-left-deriv.md): take the left-hand derivative at one.

## Proof depends on

- [Product rule in integral form](../../linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md): apply the product rule to both varying factors, or separately to their real and imaginary parts.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate twice for the leading term and once for the first-order term; the displayed difference retains all endpoint terms.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=7), §10.2, Proposition 10.8, (10.5)–(10.6) and proof, printed pp. 250–251.
- For integration by parts with complex-valued factors and interval derivatives, see [the interval formula in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L122).
