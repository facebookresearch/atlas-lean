# Las Vegas and Monte Carlo algorithms

A *randomized algorithm* is an algorithm, for example a Turing machine or a random-access machine, that may also flip independent fair coins. On a fixed input, its output and its running time are random variables.
- A *Las Vegas* algorithm always outputs a correct answer. Its running time is random, with finite expectation on every input.
- A *Monte Carlo* algorithm has a bounded running time, but may output a wrong answer. For a decision problem, the error is classified as follows.
    - *One-sided error:* on no-instances the algorithm always answers no, and on yes-instances it answers yes with probability at least a constant $p > 0$, or the same with yes and no exchanged. Polynomial-time algorithms of the first kind define the class RP, and those of the second kind define coRP.
    - *Two-sided error:* on every input it answers correctly with probability at least $1/2 + \varepsilon$ for a constant $\varepsilon > 0$. Polynomial-time algorithms of this kind define the class BPP.

## Background

- [Error amplification by independent repetition](error-amplification-by-independent-repetition.md)

## Related topics

- [Las Vegas computation at a fixed input](las-vegas-and-monte-carlo-algorithms.md)
- [Monte Carlo computation at a fixed input](monte-carlo-computation-at-a-fixed-input.md)
- [Las Vegas to monte Carlo](../part-03/las-vegas-to-monte-carlo.md)
- [Verified restart](../part-03/verified-restart.md)
- [All Miss le exp](../part-02/all-miss-le-exp.md)
- [Majority failure le](../part-02/majority-failure-le.md)

## Sources

- G. Valiant and M. Wootters, *CS265/CME309: Randomized Algorithms and Probabilistic Analysis*, Lecture 1 "Computational models, and the Schwartz–Zippel randomized polynomial identity test", Stanford University, <https://web.stanford.edu/class/archive/cs/cs265/cs265.1224/Lectures/Lecture1/l1.pdf>, Section 2: Definition 2.1 (randomized algorithms as machines with random bits), the Las Vegas and Monte Carlo classes (Las Vegas: always correct with finite expected running time; Monte Carlo: bounded running time with one-sided error $p > 0$ or two-sided error $1/2 + \varepsilon$; the classes RP and BPP), amplification with $(1 - p)^t \le e^{-pt}$, Lemma 2.2 (the majority of $t$ runs is correct with probability at least $1 - e^{-2\varepsilon^2 t}$), and Question 1 on converting between the two classes.
