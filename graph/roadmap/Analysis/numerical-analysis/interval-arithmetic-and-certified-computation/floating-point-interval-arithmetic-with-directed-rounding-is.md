# Floating-point interval arithmetic with directed rounding is sound

This node collects interval arithmetic with directed rounding in a binary floating-point format and its enclosure
soundness.

## Expansion

1. **Directed rounding.** The interval family supplies the ordered endpoint set. For a bounded binary format with subnormals and both infinities, define $\mathrm{RD}(x)$ as the greatest endpoint at most $x$ and $\mathrm{RU}(x)$ as the least endpoint at least $x$. If $\Omega$ is the largest finite value, establish $\mathrm{RD}(x)=\Omega$ and $\mathrm{RU}(x)=+\infty$ for real $x>\Omega$, and $\mathrm{RD}(x)=-\infty$ and $\mathrm{RU}(x)=-\Omega$ for real $x<-\Omega$.
2. **Endpoint operations.** For finite endpoints, specify addition as $[\mathrm{RD}(a+c),\mathrm{RU}(b+d)]$, subtraction as $[\mathrm{RD}(a-d),\mathrm{RU}(b-c)]$, and multiplication as $[\min_{u\in P}\mathrm{RD}(u),\max_{u\in P}\mathrm{RU}(u)]$ with $P=\{ac,ad,bc,bd\}$. Specify division only for divisor intervals that exclude zero. State the conventions for infinite endpoints and show that valid operations never produce NaN.
3. **Soundness.** The interval-extension definition states the enclosure property but does not prove it for the rounded operations. Prove that each operation encloses its exact real result set, including the permitted unbounded cases. Then prove by structural induction that interval evaluation encloses the range of an expression on each input box where the operations are valid, distinguishing this rounded result from the exact-arithmetic enclosure theorem.

## Depends on

- [Floating-point numbers of a bounded format](../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/floating-point-rounding/is-float-in.md)
- [Floating-point intervals](../floating-point-intervals.md)
- [Floating-point interval extension](../floating-point-interval-extension.md)

## Proof depends on

- [Interval evaluation encloses the range](interval-arithmetic/interval-evaluation-encloses-the-range.md)

## Related topics

- [Round to nearest, ties to even](../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/floating-point-rounding/fl.md)

## Sources

- delta-Complete Decision Procedures for Satisfiability over the Reals — S. Gao, J. Avigad, E. M. Clarke, LNAI 7364, 2012, Definitions 4.1 and 4.2 and Example 4.1 (floating-point intervals with infinite endpoints, hulls, interval extensions). <http://www.cs.cmu.edu/~sicung/papers/cade2012.pdf>
