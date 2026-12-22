# Undecidability of equivalence for recurrent neural networks

Given the finite tables of two rational single-layer ReLU networks $R$ and $S$ over the same finite alphabet $\Sigma$, it is undecidable whether

$$
R(s)=S(s)\qquad\text{for every }s\in\Sigma^*.
$$

The equality is of real word weights, including the weight of the empty word. The networks need not have the same number of neurons.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Empty-input halting in the recurrent network reductions](empty-input-halting-in-rnn-reductions.md)
- [A pair of ReLU neurons signals the halting time](relu-rnn-halting-signal.md)

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §5, equivalence problem and Theorem 12, p. 2269.
