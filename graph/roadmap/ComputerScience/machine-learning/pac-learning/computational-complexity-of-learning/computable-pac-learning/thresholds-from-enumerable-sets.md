# Threshold classes indexed by computably enumerable sets

Fix a standard numbering $(\varphi_j)_{j\in\mathbb N}$ of the partial computable functions on $\mathbb N=\{0,1,\ldots\}$, and write $W_j$ for the set of inputs on which $\varphi_j$ halts. For $i,x\in\mathbb N$ put

$$
h_i(x)=\begin{cases}1&x<i,\\0&x\ge i,\end{cases}
\qquad h_\omega(x)=1.
$$

The **threshold family** is the sequence of classes

$$
\mathcal T_j=\{h_i:i\in W_j\}\cup\{h_\omega\},\qquad j\in\mathbb N.
$$

The constant one hypothesis is included even when $W_j$ is empty.

## Depends on

- [Halting of a code on an input](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/halts.md)

## Proof depends on

None.

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.2, numbering of partial computable functions; §4.1, enumeration of computably enumerable sets; §4.2, proof of Proposition 16, PDF p. 12.
