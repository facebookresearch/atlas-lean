# Accuracy of randomized programs

An accuracy specification compares the output of a randomized program with the value of a deterministic function. It asks for a probability bound only at inputs sufficiently far from a change in the deterministic answer. Barthe, Chadha, Krogmeier, Sistla and Viswanathan state that checking such a specification is undecidable for general randomized programs, whether the input is given or universally quantified. Section 6 treats restricted program classes separately, with both unconditional results and results conditional on Schanuel's conjecture.

## Accuracy specifications

- [Output law of a randomized program](output-law.md)
- [Distance to disagreement](distance-to-disagreement.md)
- [Accuracy at an input for a fixed tolerance triple](pointwise-accuracy.md)
- [Accuracy over an admissible region](parameterized-accuracy.md)

## Undecidability

- [Undecidability of accuracy at a given input](undecidable-at-an-input.md)
- [Undecidability of accuracy at all inputs](undecidable-at-all-inputs.md)

## The reduction

- [Output at successful termination](termination-output.md)
- [The two-counter reduction for accuracy](counter-machine-reduction.md)

Appendix B uses two inputs and two outputs. Its simulated machine starts with both counters zero. The construction is intended to distinguish halting from nonhalting by the output on input $0$, while the output on input $1$ is always $1$. The [earlier graph page](https://github.com/facebookresearch/atlas-lean/blob/b0456edc809f225a8ec078449350a2d83d03dae5/graph/roadmap/ComputerScience/cryptography/differential-privacy/accuracy-of-randomized-programs-is-undecidable.md#expansion) also records an explicit counter-program grammar and a different stopping branch. These are not the syntax or proof printed in Appendix B.

## Sources

- Gilles Barthe, Rohit Chadha, Paul Krogmeier, A. Prasad Sistla and Mahesh Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), *Proceedings of the ACM on Programming Languages* 5 (POPL), article 8, 2021. Sections 2, 4 and 6 and Appendix B of the [authors' version, arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1).
