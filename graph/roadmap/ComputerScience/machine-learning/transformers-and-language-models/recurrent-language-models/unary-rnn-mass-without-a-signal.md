# Finite-word mass of the unary network without a signal

Let $R$ be a unary ReLU network with a termination signal as in Example 3 of Chen et al., with alphabet $\{a\}$ and signal neurons $i,j$. Suppose that $h_{s,t}(i)=h_{s,t}(j)$ for every word $s\in\{a\}^*$ and every $0\le t\le |s|$. The total mass of its weighted language is

$$
\sum_{m=0}^{\infty}R(a^m)=1-\frac{2}{(-1;e^{-2})_\infty}<1,
$$

where $(-1;q)_\infty$ is the infinite $q$-Pochhammer symbol at $-1$.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)
- [A unary recurrent network with a termination signal](unary-rnn-with-a-termination-signal.md)
- [Infinite $q$-Pochhammer symbol](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/q-pochhammer-symbol/q-pochhammer-inf.md)

## Proof depends on

- [A product of unary continuation probabilities](product-of-unary-continuation-probabilities.md)

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Example 3, Case 1, p. 2264, and Appendix, Lemma 15, p. 2271.
