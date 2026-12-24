# Undecidability of minimizing recurrent neural networks

The input consists of the finite tables of a rational single-layer ReLU network $R$ over a finite alphabet $\Sigma$ and a nonnegative integer $k$. It is undecidable whether there exists a rational single-layer ReLU network $S$ over $\Sigma$ whose set $N_S$ of hidden neurons satisfies

$$
|N_S|\le k\qquad\text{and}\qquad R(s)=S(s)\quad\text{for all }s\in\Sigma^*.
$$

The bound $k=0$ is allowed. The comparison concerns the weighted languages, not the networks' internal states.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Empty-input halting in the recurrent network reductions](empty-input-halting-in-rnn-reductions.md)
- [A pair of ReLU neurons signals the halting time](relu-rnn-halting-signal.md)

## Expansion

For the unary construction in Theorem 12, recover the conditional probability of termination at each step from the finite-word weights. Use this to exclude every constant termination probability in the one-pulse case. A network with no hidden neurons still has an output bias, so the comparison must allow constants other than $1/2$. Include a pulse at time zero.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §2, Definitions 1 and 2, p. 2262 (output bias and softmax); §6, minimization problem and Theorem 13, p. 2269; §5, construction in the proof of Theorem 12 on the same page.
