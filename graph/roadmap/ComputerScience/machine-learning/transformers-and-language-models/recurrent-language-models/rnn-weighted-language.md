# The weighted language of a recurrent neural network

Let $R$ be a rational single-layer ReLU network over $\Sigma$, with boundary symbol $\dashv$, extended alphabet $A=\Sigma\cup\{\dashv\}$ and output parameters $E,d$. For each finite word $s=s_1\cdots s_m$, put $s_0=s_{m+1}=\dashv$. From the hidden state $h_{s,t}$ at time $0\le t\le m$ form the scores $z_{s,t}=E h_{s,t}+d$. The next-symbol distribution is the real softmax over all of $A$:

$$
p_{s,t}(a)=\frac{\exp(z_{s,t}(a))}{\sum_{u\in A}\exp(z_{s,t}(u))}\qquad(a\in A).
$$

The weighted language is the function $R:\Sigma^*\to\mathbb R$ given by

$$
R(s)=\prod_{t=0}^{m}p_{s,t}(s_{t+1}).
$$

The product includes the prediction of the final marker. For the empty word $\varepsilon$ its only factor is $p_{\varepsilon,0}(\dashv)$.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)

## Proof depends on

None.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §2, Definition 2 and the formula for the word weight, pp. 2262–2263.
