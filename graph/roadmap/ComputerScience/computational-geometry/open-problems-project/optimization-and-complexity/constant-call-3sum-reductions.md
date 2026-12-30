# Constant-call 3SUM reductions on the real RAM

A reduction from problem $P$ to problem $Q$ in Demaine’s 3SUM sense is an algorithm for $P$ that can call a solver for $Q$. For every input of size $n$ to $P$:

- it makes $O(1)$ calls, each on an instance of size $O(n)$;
- its work outside those calls takes $O(n^{2-\eta})$ time for some fixed $\eta>0$.

The direction for 3SUM-hardness is **from** 3SUM **to** the geometric problem. A fixed power saving for the geometric solver then gives a fixed power saving for 3SUM. The definition does not require the two exponents to agree.

For the triangle-area reduction, the inputs to [three-set 3SUM](three-set-integer-3sum.md) are integers treated as exact real numbers. The model here is the basic real RAM described by Chan, Vassilevska Williams and Xu: in addition to a word RAM with $O(\log n)$-bit words, it gives unit cost to real comparisons, addition, subtraction, multiplication, division and conversion of a word integer to a real. There is no conversion of reals to integers. Random draws, if used, are of word integers, not real numbers.

## Depends on

- [Three-set integer 3SUM](three-set-integer-3sum.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

This defines the reduction and cost convention. It assumes no lower bound for 3SUM.

## Sources

- Erik D. Demaine, [*6.890 Algorithmic Lower Bounds, Lecture 21*](https://courses.csail.mit.edu/6.890/fall14/lectures/L21.pdf), MIT, 18 November 2014, p. 2 (3SUM-hardness, reduction budget and three-set variant).
- Timothy M. Chan, Virginia Vassilevska Williams and Yinzhan Xu, [*Hardness for Triangle Problems under Even More Believable Hypotheses: Reductions from Real APSP, Real 3SUM, and OV*](https://arxiv.org/abs/2203.08356v2), STOC 2022, arXiv version, §1, p. 2 (model) and p. 3, footnote 2 (integer inputs on a real RAM in Gajentaan and Overmars).
