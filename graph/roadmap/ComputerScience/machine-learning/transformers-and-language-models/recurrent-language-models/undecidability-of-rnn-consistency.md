# Undecidability of consistency for recurrent neural networks

The input is a rational single-layer ReLU network $R$ given by its finite tables over a finite alphabet $\Sigma$. No algorithm decides for every such input whether $R$ is consistent, that is, whether $\sum_{s\in\Sigma^*}R(s)=1$.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)
- [Consistency of a recurrent neural network](rnn-consistency.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Empty-input halting in the recurrent network reductions](empty-input-halting-in-rnn-reductions.md)
- [A pair of ReLU neurons signals the halting time](relu-rnn-halting-signal.md)
- [A unary recurrent network with a termination signal](unary-rnn-with-a-termination-signal.md)
- [Finite-word mass of the unary network without a signal](unary-rnn-mass-without-a-signal.md)
- [Consistency of the unary network with one pulse](unary-rnn-mass-with-one-pulse.md)

## Expansion

Account for the initialization in Example 3 when attaching the simulator: Corollary 5 specifies the signal only from time $0$, whereas the recurrence in Example 3 also reads the state at $-1$.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Example 3 and Theorem 6, pp. 2264–2266, and Appendix, Lemmas 15 and 16, p. 2271.
