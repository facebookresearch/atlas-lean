# A saturated recurrent network signals the halting time

For every deterministic Turing machine $M$ there exists a rational single-layer network over $\{a\}$ with saturated linear activation and a distinguished neuron $i$ with the following behaviour. For every $s\in\{a\}^*$ and $0\le t\le |s|$,

$$
h_{s,t}(i)=
\begin{cases}
1 & \text{if }M\text{ first halts on empty input after }t\text{ steps},\\
0 & \text{otherwise}.
\end{cases}
$$

In particular, the signal is zero throughout each run if the machine never halts on empty input.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

None.

## Expansion

Give the simulation for the machine's empty input, including the initial state, the update on the boundary symbol at time zero and the single nonzero time of the signal. The reductions need an effective construction from a finite machine description, not just existence for each machine. Separate this requirement from the displayed assertion of Theorem 4.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Theorem 4 and the definition immediately after it, p. 2265; §7, p. 2269 (attribution).
- Hava T. Siegelmann and Eduardo D. Sontag, [*On the computational power of neural nets*](https://doi.org/10.1006/jcss.1995.1013), Journal of Computer and System Sciences 50(1), 1995, pp. 132–150, Theorem 2 (not read; unverified). The attribution is from Chen et al., Theorem 4.
