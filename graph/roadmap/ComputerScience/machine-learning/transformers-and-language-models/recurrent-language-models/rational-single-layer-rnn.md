# Rational single-layer recurrent neural networks

A single-layer recurrent neural network (RNN) has a finite input alphabet $\Sigma$ and a finite set $N$ of hidden neurons. Write $A=\Sigma\cup\{\dashv\}$, where $\dashv$ is a new boundary symbol. The network description lists these sets and the following rational data:

- an initial state $h_{-1}\in\mathbb Q^N$;
- a transition matrix $W\in\mathbb Q^{N\times N}$ and one bias $b_a\in\mathbb Q^N$ for each $a\in A$;
- an output matrix $E\in\mathbb Q^{A\times N}$ and a bias $d\in\mathbb Q^A$.

The finite tables give the parameters as exact rationals (integer numerators and positive denominators) in binary. Both $\Sigma$ and $N$ may be empty. Write $\Sigma^*$ for the set of finite words over $\Sigma$, including the empty word.

For a word $s=s_1\cdots s_m\in\Sigma^*$, put $s_0=s_{m+1}=\dashv$. The hidden states start at $h_{s,-1}=h_{-1}$ and satisfy

$$
h_{s,t}=\rho(W h_{s,t-1}+b_{s_t})\qquad (0\le t\le m).
$$

The activation acts on each coordinate. In a ReLU network it is $\rho(x)=\max(0,x)$; in the saturated linear variant it is $\rho(x)=\min(1,\max(0,x))$.

## Depends on

- [Rectified linear unit](../../neural-networks/iterated-tent-map-as-a-feedforward-relu-network/relu.md)

## Proof depends on

None.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §2, opening conventions and Definitions 1 and 2, p. 2262 (data and recurrence); §3, p. 2265 (saturation); §4, before Theorem 10, p. 2267 (binary storage); §6, proof of Theorem 13, p. 2269 (zero neurons).
- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://arxiv.org/pdf/1711.05408v2), arXiv:1711.05408v2, 2018, §2, Definitions 1 and 2 (same data and recurrence).
