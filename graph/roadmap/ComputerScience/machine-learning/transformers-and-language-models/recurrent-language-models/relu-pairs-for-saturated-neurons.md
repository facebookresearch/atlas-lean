# Two ReLU neurons simulate a saturated neuron

Let a rational single-layer network with saturated linear activation have neurons $N$, transition matrix $W$, biases $b_a$ and initial state $h_{-1}$. Consider a ReLU network over the same alphabet whose neuron set consists of exactly two copies $i_1,i_2$ of each $i\in N$, with initial values $h_{-1}(i),0$ respectively, and transition matrix $V$ and biases $c_a$ satisfying

$$
\begin{aligned}
V(i_k,j_1)&=W(i,j), & V(i_k,j_2)&=-W(i,j) && (k=1,2),\\
c_a(i_1)&=b_a(i), & c_a(i_2)&=b_a(i)-1.
\end{aligned}
$$

These prescriptions apply to all $i,j\in N$ and all symbols $a$, including the boundary marker. If $h$ and $g$ denote the saturated and ReLU hidden states respectively, then for every input word $s$, every $0\le t\le |s|$ and every $i\in N$,

$$
h_{s,t}(i)=g_{s,t}(i_1)-g_{s,t}(i_2).
$$

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [Rectified linear unit](../../neural-networks/iterated-tent-map-as-a-feedforward-relu-network/relu.md)

## Proof depends on

None.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, construction between Theorem 4 and Corollary 5, p. 2265, and Appendix, Lemma 17, p. 2271.
