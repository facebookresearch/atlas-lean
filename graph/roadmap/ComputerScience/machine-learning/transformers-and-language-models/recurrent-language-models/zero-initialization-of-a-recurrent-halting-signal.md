# Zero initialization of a recurrent halting signal

Let $i,j$ be two neurons of a rational single-layer ReLU network over $\{a\}$. For a word $s=a^m$, write $h_t=h_{s,t}$ for the hidden state at time $t$. The initial values $h_{-1}(i)$ and $h_{-1}(j)$ may be arbitrary rationals.

From the tables and $i,j$ one can compute an extension of the same layer by a clock and two neurons $u,v$, all initially zero. The old neurons keep their activations. On every word the new pair satisfies

$$
(u_0,v_0)=(0,0),\qquad
(u_t,v_t)=(h_{t-1}(i),h_{t-1}(j))\quad(1\le t\le m),
$$

where $u_t,v_t$ are the activations of $u,v$ and time $0$ processes the leading boundary symbol.

In particular, suppose $h_t(i)-h_t(j)$ is $1$ if a fixed machine first halts on empty input at step $t$ and $0$ otherwise, for $0\le t\le m$ on every word. If the first halt is at step $T\ge 0$, then $u_t-v_t$ is $1$ exactly at $t=T+1$ and $0$ elsewhere in this range. The difference stays zero throughout any word with $m<T+1$, and throughout every word if the machine never halts.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [A pair of ReLU neurons signals the halting time](relu-rnn-halting-signal.md)

## Proof depends on

None.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Example 3, pp. 2264–2266 (not read; unverified). This credit is for the initialization convention only. The delayed copy construction is derived here.
