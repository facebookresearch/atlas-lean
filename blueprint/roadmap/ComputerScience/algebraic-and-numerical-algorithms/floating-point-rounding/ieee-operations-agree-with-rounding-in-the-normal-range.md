# IEEE operations agree with rounding in the normal range

In the total IEEE-style semantics of a binary format with precision $p$ and last-place exponents in $[q_{\min}, q_{\max}]$, let $x$ and
$y$ be finite and let $\circ$ be one of $+$, $-$, $\times$, $\div$ with $y \ne 0$ for division. If the exact result $x \circ y$ lies in the
normal range of the format (its absolute value is at least the smallest normal number $2^{q_{\min} + p - 1}$ and at most the largest finite
number $(2^p - 1) \cdot 2^{q_{\max}}$), then, when rounding to nearest with ties to even, the value the operation returns is the finite
number $\mathrm{fl}(x \circ y)$, so it agrees with the rounding model of floating-point arithmetic. The statement concerns this value,
not the flags the operation also returns. Since the largest finite number is itself representable, an exact result of absolute value at most that number rounds to a finite number in every rounding mode, so no overflow occurs under this hypothesis; exact results beyond it are outside the statement, and IEEE 754 then decides overflow from the result rounded with an unbounded exponent range.

## Expansion

Statement prerequisites:

- [Total IEEE-style operation semantics with special values and exceptions](total-ieee-style-operation-semantics-with-special-values-and.md)
- [Binary floating-point format](binary-format.md)
- [IEEE values of a binary format](value.md)
- [Basic operations](operation.md)
- [Rounding modes](rounding-mode.md)
- [Floating-point numbers of a bounded format](is-float-in.md)
- [Round to nearest, ties to even](fl.md)
- [Largest finite number](max-finite.md)

Proof prerequisites:

- [Rounding an exact result](round-result.md)
- [Rounding in a bounded format](round.md)
- [Exponent of the last place](ulp-exp.md)
- [In the normal range, rounding stays in the format](is-float-in-fl.md)

## Sources

- D. Goldberg, *What every computer scientist should know about floating-point arithmetic*, ACM Computing Surveys 23(1) (1991), Section 2 (the IEEE standard requires the result of each basic operation to be the exactly rounded result). <https://www.cs.tufts.edu/comp/40/docs/WhatEveryComputerScientistShouldKnowAboutFloatingPointArithmetic.pdf>
