# The power series ring is the Laurent series valuation ring

Let $k$ be a field of characteristic different from two, let $t$ be an indeterminate, and let $k[[t]]$ be the ring of formal power series over $k$ in $t$. Write $k((t))$ for the fraction field of $k[[t]]$. The ring $k[[t]]$ is a valuation ring of $k((t))$: for every nonzero $x\in k((t))$, at least one of $x$ and $x^{-1}$ belongs to $k[[t]]$.

## Depends on

- [Field](../field.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../domain.md)
- [Fraction classes of an integral domain form a field](../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)

## Proof depends on

- [Every element of the fraction field is a quotient of embedded elements](../integral-domains-and-fields-of-fractions/quotients-of-embedded-domain-elements.md)

## Remarks

A nonzero power series whose first nonzero coefficient is at exponent $j$ is $t^j$ times a unit: the remaining factor has nonzero constant coefficient, so the coefficients of its inverse can be determined successively. Taking a quotient of two nonzero power series thus writes $x=t^m u$ for an integer $m$ and a unit $u\in k[[t]]$. If $m\ge 0$, then $x$ belongs to $k[[t]]$; if $m<0$, then $x^{-1}=t^{-m}u^{-1}$ does.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, see the fraction-field notation on p. 3, the application of (2.2)(4) in (2.2)(5), p. 4, and the description of the one-variable $t$-adic valuation just before Theorem 5.1, p. 13.
