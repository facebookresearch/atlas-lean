# Algebraic effects in Boolean PCF

The operations here take and return base values. Kobayashi distinguishes this restriction from allowing functions as operands, which would allow exceptions to be encoded directly (§3.2, footnote 6).

A counter is represented by a function whose first operation distinguishes zero from a successor. A shallow handler can use the resumption as the predecessor. The deep translation uses primed operations to expose just the first operation to the test.

- [Boolean PCF with algebraic operations and handlers](language.md)
- [Reduction with shallow or deep handlers](reduction.md)
- [Failure reachability with algebraic effects](reachability.md)
- [Encoding two counters by algebraic operations](counter-translation.md)
- [The algebraic effect encoding reaches failure exactly on halting](halting-iff-failure.md)
- [Reachability for Boolean PCF with algebraic effects is undecidable](undecidability.md)

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §3.2, p. 6, including footnote 6 (base-type restriction), §§3.2.1–3.2.2 and Remark 3.3, pp. 7–8 (counter encodings), §5, p. 24 and reference 21, p. 26 (attribution). The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
- Kobayashi credits the earlier undecidability argument via PCF with natural numbers and the simulation of shallow handling by deep handling to Ugo Dal Lago and Alexis Ghyselen, POPL 2024 (not read; unverified).
