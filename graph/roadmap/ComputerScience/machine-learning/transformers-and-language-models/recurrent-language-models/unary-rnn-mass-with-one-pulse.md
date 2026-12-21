# Consistency of the unary network with one pulse

Let $R$ be a unary ReLU network with a termination signal as in Example 3 of Chen et al., with alphabet $\{a\}$ and signal neurons $i,j$. Suppose there is a single integer $T\ge 0$ such that, for every $s\in\{a\}^*$ and every $0\le t\le |s|$,

$$
h_{s,t}(i)-h_{s,t}(j)=
\begin{cases}
1 & t=T,\\
0 & t\ne T.
\end{cases}
$$

Then $R$ is consistent: $\sum_{m=0}^{\infty}R(a^m)=1$.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)
- [A unary recurrent network with a termination signal](unary-rnn-with-a-termination-signal.md)
- [Consistency of a recurrent neural network](rnn-consistency.md)

## Proof depends on

None.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Example 3, Case 2, pp. 2264–2265, and Appendix, Lemma 16, p. 2271.
