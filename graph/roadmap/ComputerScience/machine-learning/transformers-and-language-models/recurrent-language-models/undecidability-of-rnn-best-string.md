# Undecidability of the best-string problem for recurrent neural networks

The inputs are a rational single-layer ReLU network $R$ given by its finite tables over a finite alphabet $\Sigma$ and a rational threshold $c$ with $0<c<1$, given by its numerator and positive denominator. There is no consistency promise or length bound. It is undecidable whether

$$
\exists s\in\Sigma^*\quad R(s)>c.
$$

The empty word is eligible. Equality with the threshold does not suffice.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)
- [Consistency of a recurrent neural network](rnn-consistency.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Empty-input halting in the recurrent network reductions](empty-input-halting-in-rnn-reductions.md)
- [A pair of ReLU neurons signals the halting time](relu-rnn-halting-signal.md)
- [A unary recurrent network with a termination signal](unary-rnn-with-a-termination-signal.md)
- [A product of unary continuation probabilities](product-of-unary-continuation-probabilities.md)

## Expansion

Check the zero initial values of the two signal neurons in Example 3. For the strict threshold $c=3/25$, prove that without a pulse every word has weight strictly below $c$, and that a pulse at any time $T\ge 0$ gives $R(a^{3T+5})>c$, including $T=0$. Check the witness against Example 3 rather than using the length $3T-5$ printed in the proof of Theorem 8.

For the consistency-promised variant, separate exact comparison of weights with a rational threshold from any running-time bound. For the bounded variant, check the witness length as a function of the whole input, including the polynomial, and check the times selected by the gate on p. 2268. The complexity classification below is an attribution, not a bound established here for an input-supplied polynomial.

## Remarks

The source's claims beyond the statement above. For a network promised consistent, Chen et al. report decidability of the unbounded threshold question (Theorem 9) but no computable upper bound in terms of binary network size on the length of a shortest maximizer (Theorem 10). With the same consistency promise, their third problem also takes a polynomial $P$ with $P(x)\ge x$ on positive integers and asks for a word of weight strictly above $c$ and length at most $P(|R|)$, with $|R|$ the binary storage size (§4, problem 3, p. 2266). They report NP-completeness for this restricted problem (Theorem 11, with a reduction from 3-SAT).

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Example 3, pp. 2264–2265; §4, problems 1–3, p. 2266, and Theorem 8 with its threshold $0.12$, p. 2267; Theorems 9–11, pp. 2267–2268 (remarks); Appendix, Lemma 14, pp. 2270–2271.
