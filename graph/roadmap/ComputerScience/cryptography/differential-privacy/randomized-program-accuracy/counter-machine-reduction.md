# The two-counter reduction for accuracy

Appendix B of Barthe et al. proposes a [reduction](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) from nonhalting of a [two-counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) started with both counters zero. For a machine $M$, the program $P$ is independent of $\epsilon$. Its input and output sets are $\{0,1\}$, its deterministic ideal is the identity, and the input and input-indexed output distances are discrete, with distance $1$ between $0$ and $1$. The accuracy triple is $(0,0,0)$.

The construction uses input and output variables, two counters and a control state. Initially the output and counters are zero and the control state is initial. On input $1$ the program sets the output to $1$ and terminates. On input $0$, a final control state makes it set the output to $1$ and terminate. At a nonfinal state the printed construction sets the control state to final with probability $1/2$ and simulates a step of $M$ with probability $1/2$.

## Expansion

The proof needs an effective construction whose [output at termination](termination-output.md) satisfies the claimed equivalence: $P$ is [$(0,0,0)$-accurate at $0$](pointwise-accuracy.md) if and only if $M$ does not halt from the zero counters. Appendix B states that equivalence, but its random jump enters the same final state that writes $1$. Supply a settling source or a checked proof of the output behavior for a specified encoding. For the all-inputs question the construction must also account for the behavior at $1$. The reduction obligation does not assert a modified transition rule.

## Depends on

- [Mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Two-counter machines started from zero](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Output at successful termination](termination-output.md)
- [Accuracy at an input for a fixed tolerance triple](pointwise-accuracy.md)

## Proof depends on

## Sources

- G. Barthe, R. Chadha, P. Krogmeier, A. P. Sistla and M. Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), POPL 2021, Appendix B, proof of Theorem 8, pp. 8:31–8:32 in [arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1).
