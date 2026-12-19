# Weak learners give complexity distinguishers

Let $C$ be a typical circuit class, let $s:\mathbb N\to\mathbb N$ be a target wire bound, and let $T:\mathbb N\to\mathbb N$ satisfy $T(n)=2^n/n^{\omega(1)}$: for every fixed $a>0$, eventually $T(n)\le 2^n/n^a$.

Assume the cost model in which a circuit with a description of length $L$, as output by the learner, is evaluated on one $n$-bit input in time $L\,\mathrm{poly}(n)$. If $C[s]$ has a weak learner in time $T$ using membership queries under the uniform distribution, then it has a complexity distinguisher running in time $T(n)\,\mathrm{poly}(n)$. For all sufficiently large $n$ the distinguisher outputs $1$ with probability at most $1/3$ for each target in $C_n[s(n)]$ and at least $2/3$ for a uniformly random Boolean function on $n$ bits.

## Depends on

- [Circuit classes with a wire bound for learning](wire-bounded-circuit-classes.md)
- [Weak learning of circuits with membership queries under the uniform distribution](weak-learning-with-membership-queries.md)
- [Complexity distinguisher for a circuit class](complexity-distinguisher.md)

## Proof depends on

- [How well small circuits approximate a uniformly random function](random-functions-and-small-circuit-approximations.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Evaluation of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)

## Sources

- I. C. Oliveira and R. Santhanam, [*Conspiracies Between Learning Algorithms, Circuit Lower Bounds, and Pseudorandomness*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.18/LIPIcs.CCC.2017.18.pdf), CCC 2017, LIPIcs 79, article 18, §2.2, Definition 7 and the weak learner convention, pp. 18:15–16, §2.4, Definition 17, p. 18:18, and §3.1, Lemma 22 and proof, p. 18:19 (reduction and running time).
- S. Shalev-Shwartz and S. Ben-David, [*Understanding Machine Learning: From Theory to Algorithms*](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf), Cambridge University Press, 2014, authors’ copy, §B.4, Lemma B.6 and proof, pp. 425–426 (agreement estimates on fresh independent samples).
