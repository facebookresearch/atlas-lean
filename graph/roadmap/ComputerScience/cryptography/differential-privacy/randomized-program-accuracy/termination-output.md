# Output at successful termination

The reduction in Appendix B takes the value of $\mathit{out}$ at termination as the output. For a [fully probabilistic program](../../../program-logics-and-verification/expected-run-time-calculus/probabilistic-programs-with-a-run-time-model.md) $C$ started in the store $\sigma_u$ for input $u$, the corresponding event in its [operational Markov decision process](../../../program-logics-and-verification/expected-run-time-calculus/operational-markov-decision-process-of-a-probabilistic-program.md) is reaching a configuration in

$$
T_v=\{\langle\downarrow,\sigma\rangle:\sigma(\mathit{out})=v\}.
$$

Here $\downarrow$ denotes successful termination of the whole program. Aborting directly to the sink is not a visit to $T_v$, nor is a run that never terminates. For a nonempty target, the [reachability probability](../../../program-logics-and-verification/expected-run-time-calculus/expected-reward-of-reaching-a-target-in-a-markov-decision-process.md) from $\langle C,\sigma_u\rangle$ is the sum over finite paths ending at their first visit to the target, each weighted by the product of its transition probabilities. There is no scheduler choice in the fully probabilistic fragment.

## Expansion

To identify these terminal-event probabilities with the [output law](output-law.md) in the accuracy problem, specify the program encoding and initial stores for Appendix B and justify that they give that law, without conditioning on termination. The exit-state definition for the language *Simple* in Barthe et al. (2020) concerns that language's own transition kernel; it is not an equivalence between the two languages.

## Depends on

- [Fully probabilistic programs](../../../program-logics-and-verification/expected-run-time-calculus/probabilistic-programs-with-a-run-time-model.md)
- [Operational Markov decision process of a probabilistic program](../../../program-logics-and-verification/expected-run-time-calculus/operational-markov-decision-process-of-a-probabilistic-program.md)
- [Probabilities of paths and of reaching a target](../../../program-logics-and-verification/expected-run-time-calculus/expected-reward-of-reaching-a-target-in-a-markov-decision-process.md)
- [Output law of a randomized program](output-law.md)

## Proof depends on

## Sources

- G. Barthe, R. Chadha, P. Krogmeier, A. P. Sistla and M. Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), POPL 2021, §2 and Appendix B, output at termination ([arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1)).
- B. L. Kaminski, J.-P. Katoen, C. Matheja and F. Olmedo, [“Weakest Precondition Reasoning for Expected Run-Times of Probabilistic Programs”](https://doi.org/10.1007/978-3-662-49498-1_15), ESOP 2016, §§2 and 4, first-hit paths and their probabilities, Definition 2 and Figure 2 ([arXiv:1601.01001v2](https://arxiv.org/abs/1601.01001v2)).
- G. Barthe, R. Chadha, V. Jagannath, A. P. Sistla and M. Viswanathan, [“Deciding Differential Privacy for Programs with Finite Inputs and Outputs”](https://doi.org/10.1145/3373718.3394796), LICS 2020, §5.2 and Appendix A, natural semantics of *Simple* ([arXiv:1910.04137v2](https://arxiv.org/abs/1910.04137v2)).
