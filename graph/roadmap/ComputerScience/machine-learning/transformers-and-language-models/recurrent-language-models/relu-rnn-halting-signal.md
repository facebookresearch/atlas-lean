# A pair of ReLU neurons signals the halting time

For any deterministic Turing machine $M$ there is a rational single-layer ReLU network over $\{a\}$ with two distinguished neurons $i,j$. For every word $s\in\{a\}^*$ and every time $0\le t\le |s|$, the difference $h_{s,t}(i)-h_{s,t}(j)$ is $1$ if $M$ first halts on empty input after exactly $t$ steps and $0$ otherwise. If $M$ never halts on empty input the difference is always zero in this time range.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [A saturated recurrent network signals the halting time](saturated-rnn-halting-signal.md)
- [Two ReLU neurons simulate a saturated neuron](relu-pairs-for-saturated-neurons.md)

## Expansion

For the reductions, give an algorithm that takes a finite machine description and returns the rational network tables and the indices $i,j$. Require $h_{-1}(i)=h_{-1}(j)=0$ for Example 3. Verify that on every unary word the difference stays zero if the machine never halts on empty input. Otherwise require one finite time $T\ge 0$, independent of the word, with difference $1$ at $T$ and $0$ elsewhere, restricted to the times reached by the word. This construction need not place the pulse at the original halting step, unlike the existence statement above.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Corollary 5, p. 2265 (existence); Example 3, p. 2264 (initial values), and the reduction before Theorem 6, p. 2266 (use of the simulation).
