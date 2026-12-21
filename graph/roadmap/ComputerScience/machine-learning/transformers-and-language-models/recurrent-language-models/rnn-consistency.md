# Consistency of a recurrent neural network

A rational single-layer ReLU network $R$ over $\Sigma$ is **consistent** when its weighted language has total mass one on finite words, including the empty word:

$$
\sum_{s\in\Sigma^*} R(s)=1.
$$

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)

## Proof depends on

None.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, pp. 2263–2264.
