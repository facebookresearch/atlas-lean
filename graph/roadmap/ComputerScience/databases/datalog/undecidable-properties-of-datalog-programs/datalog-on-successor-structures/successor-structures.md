# Successor structures

A **successor structure** is a relational structure $\mathcal B=(B,S^{\mathcal B},N^{\mathcal B})$ on a binary symbol $S$ and a unary symbol $N$. Its universe admits an enumeration without repetitions, either $b_0,\ldots,b_{n-1}$ for some $n\geq 1$, or $b_0,b_1,\ldots$ indexed by all natural numbers. The interpretations are

$$
S^{\mathcal B}=\{(b_i,b_{i+1}): i\text{ and }i+1\text{ are indices of the enumeration}\},
\qquad N^{\mathcal B}=\{b_0\}.
$$

In particular the first element is named by a unary relation, not by a constant symbol. An **infinite successor structure** is the countably infinite case of this definition.

## Depends on

- [Relational language](../../../../machine-learning/markov-properties-and-structure-learning/statistical-relational-learning-and-lifted-inference/relational-language.md)

## Proof depends on

None (definition).

## Sources

- Martin Grohe and Goetz Schwandtner, [“The Complexity of Datalog on Linear Orders”](https://arxiv.org/pdf/0902.1179v2), *Logical Methods in Computer Science* 5(1:4), 2009, §4, p. 6 (definition of a successor structure before Lemma 4.1).
