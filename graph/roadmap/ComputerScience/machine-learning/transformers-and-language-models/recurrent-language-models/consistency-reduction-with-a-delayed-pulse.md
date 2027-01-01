# Consistency reduction with a delayed pulse

No algorithm decides, from the finite tables of a rational single-layer ReLU network $R$ over a finite alphabet $\Sigma$, whether $R$ is consistent:

$$
\sum_{s\in\Sigma^*} R(s)=1.
$$

This holds even for $\Sigma=\{a\}$. On $s=a^m$ the network reads the leading boundary symbol at time $0$. Its weight for $s$ includes the predictions of $a$ at times $0\le t<m$ and the prediction of the final boundary symbol at $t=m$. For the empty word only the latter factor occurs.

The reduction from empty-input halting requires one algorithm that, given the finite transition table, start state and blank symbol of a deterministic single-tape machine $M$, computes the exact rational tables of a unary single-layer ReLU simulator and two neuron indices $i,j$. Write $D_{s,t}=h_{s,t}(i)-h_{s,t}(j)$ for the simulator's signal.

- If $M$ never halts on empty input, $D_{s,t}=0$ for every $s=a^m$ and $0\le t\le m$.
- If $M$ halts on empty input, there is a single integer $T\ge 0$ such that for every $s=a^m$ and $0\le t\le m$, $D_{s,t}=1$ for $t=T$ and $D_{s,t}=0$ otherwise. The pulse time $T$ need not equal the halting step.

From the simulator tables and indices the reduction must compute a unary network $R_M$ that delays this signal by one step and is consistent if and only if $M$ halts on empty input.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)
- [Consistency of a recurrent neural network](rnn-consistency.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [Empty-input halting in the recurrent network reductions](empty-input-halting-in-rnn-reductions.md)
- [A pair of ReLU neurons signals the halting time](relu-rnn-halting-signal.md)
- [Zero initialization of a recurrent halting signal](zero-initialization-of-a-recurrent-halting-signal.md)
- [A unary recurrent network with a termination signal](unary-rnn-with-a-termination-signal.md)
- [Finite-word mass of the unary network without a signal](unary-rnn-mass-without-a-signal.md)
- [Consistency of the unary network with one pulse](unary-rnn-mass-with-one-pulse.md)

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Example 3 and Theorem 6, pp. 2264–2266, and Appendix, Lemmas 15 and 16, p. 2271 (not read; unverified). Theorem 6 is credited only for the undecidability conclusion, not for the initial-state correction.
