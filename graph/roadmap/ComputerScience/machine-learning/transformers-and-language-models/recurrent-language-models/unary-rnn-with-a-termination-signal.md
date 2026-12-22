# A unary recurrent network with a termination signal

Consider a rational single-layer ReLU network on $\{a\}$ with five distinct neurons $1,2,3,i,j$, all initially zero. Other neurons are allowed. For each input word $s$ and $0\le t\le |s|$, write $h_t=h_{s,t}$ and $\rho(x)=\max(0,x)$. The three updates driven by the difference of the signal neurons $i,j$ are

$$
\begin{aligned}
h_t(1)&=\rho(h_{t-1}(1)+h_{t-1}(i)-h_{t-1}(j)),\\
h_t(2)&=\rho(h_{t-1}(2)+1),\\
h_t(3)&=\rho(h_{t-1}(3)+3h_{t-1}(1)).
\end{aligned}
$$

The two scores before softmax are $z_{s,t}(a)=h_t(2)$ and $z_{s,t}(\dashv)=h_t(3)-h_t(2)$, where $\dashv$ denotes the boundary marker. A network with these neurons, initial values, updates and scores is a *unary network with a termination signal* $i,j$.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)
- [Rectified linear unit](../../neural-networks/iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)

## Proof depends on

None.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Example 3, p. 2264.
