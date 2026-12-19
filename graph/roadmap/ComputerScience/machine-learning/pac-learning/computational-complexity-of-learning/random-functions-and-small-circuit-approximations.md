# How well small circuits approximate a uniformly random function

Fix a typical circuit class $C$, a size bound $s:\mathbb N\to\mathbb N$ with $s(n)\ge n$, and $\gamma(n)\in[0,1/2]$. Let $G$ be a uniformly random Boolean function on $n$ bits: its law is the uniform distribution on the finite set of all $2^{2^n}$ functions $\{0,1\}^n\to\{0,1\}$. For all sufficiently large $n$, the probability that some $h\in C_n[s(n)]$ agrees with $G$ on at least a $1/2+\gamma(n)$ fraction of the $2^n$ inputs is at most

$$
\exp\!\left(-\gamma(n)^2 2^{n-1}+50s(n)\log_2 s(n)\right).
$$

## Depends on

- [Circuit classes with a wire bound for learning](wire-bounded-circuit-classes.md)
- [Learning from uniform random examples](../../../../TheoryOfComputation/circuit-complexity/learning-under-the-uniform-distribution/learning-from-uniform-random-examples.md)
- [Uniform distribution on a finite type](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

- [Counting Boolean functions by circuit wire count](counting-functions-by-wire-size.md)
- [Hoeffding's inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-ge-le.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- I. C. Oliveira and R. Santhanam, [*Conspiracies Between Learning Algorithms, Circuit Lower Bounds, and Pseudorandomness*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.18/LIPIcs.CCC.2017.18.pdf), CCC 2017, LIPIcs 79, article 18, §2.1, p. 18:14 (agreement), and §3.1, Lemma 21 and proof, p. 18:19 (approximation bound).
- S. Shalev-Shwartz and S. Ben-David, [*Understanding Machine Learning: From Theory to Algorithms*](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf), Cambridge University Press, 2014, authors’ copy, §B.4, proof of Lemma B.6, pp. 425–426 (upper tail for independent fair bits).
