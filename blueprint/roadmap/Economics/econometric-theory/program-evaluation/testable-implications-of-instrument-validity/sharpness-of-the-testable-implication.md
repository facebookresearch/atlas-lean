# The testable implication of instrument validity is sharp and cannot confirm validity

**Theorem.** In the setting of the [local average treatment effect model](instrument-validity-in-the-late-model.md), let $P$ and $Q$ be probability measures on $\mathcal{Y} \times \{0, 1\}$, candidate distributions of $(Y, D)$ given $Z = 1$ and given $Z = 0$, and write $P(B, d) = P(B \times \{d\})$ and $Q(B, d) = Q(B \times \{d\})$. Suppose that for each $d \in \{0, 1\}$ the measures $P(\cdot, d)$ and $Q(\cdot, d)$ on $\mathcal{Y}$ have a common dominating measure $\mu$. A joint law of $(Y(1, 1), Y(0, 1), Y(1, 0), Y(0, 0), D(1), D(0), Z)$ with $0 < \Pr(Z = 1) < 1$ *induces* $P$ and $Q$ if the conditional distributions of $(Y(Z, D(Z)), D(Z))$ given $Z = 1$ and given $Z = 0$ are $P$ and $Q$.

1. If the distributions of observables $P$ and $Q$ satisfy the inequalities (1.1) of the [testable implication](testable-implication-of-instrument-validity.md) for every Borel $B \subseteq \mathcal{Y}$, then there is a joint probability law of $(Y(1, 1), Y(0, 1), Y(1, 0), Y(0, 0), D(1), D(0), Z)$ that satisfies IV validity and induces $P$ and $Q$.
2. For any $P$ and $Q$ satisfying the inequalities (1.1), there is a joint probability law of $(Y(1, 1), Y(0, 1), Y(1, 0), Y(0, 0), D(1), D(0), Z)$ that violates IV validity and induces $P$ and $Q$.

The source's Proposition 1.1(ii) states only that the constructed law violates IV validity; that it also induces the given $P$ and $Q$ is this page's reading of the source's discussion after the proposition (Section 1, p. 2048: accepting (1.1) never confirms IV validity, however large the sample). So no feature of the distribution of the observables beyond (1.1) can screen out invalid instruments, and no distribution of the observables confirms IV validity: IV validity is refutable but not verifiable. The source states this as its Proposition 1.1 and gives the proof in its Supplemental Material, Appendix A.

## Depends on

- [Instrument validity in the local average treatment effect model](instrument-validity-in-the-late-model.md)
- [The testable implication of instrument validity](testable-implication-of-instrument-validity.md)

## Proof depends on

- [Radon–Nikodym theorem for finite signed measures](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md)

## Sources

- T. Kitagawa, "A test for instrument validity", *Econometrica* 83(5):2043–2063, 2015, <https://doi.org/10.3982/ECTA11974>: Section 1, Proposition 1.1 and the discussion following it (proof in the Supplemental Material, Appendix A, not read).
