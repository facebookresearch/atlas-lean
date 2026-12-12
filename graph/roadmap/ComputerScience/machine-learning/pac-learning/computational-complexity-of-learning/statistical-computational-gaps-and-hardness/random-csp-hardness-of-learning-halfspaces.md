# Hardness of agnostically learning halfspaces from random K-XOR refutation

Assuming that random $K$-XOR formulas with suitably many constraints cannot be efficiently distinguished from nearly satisfiable ones, no efficient algorithm learns halfspaces on the Boolean cube with error below $1/2 - n^{-c}$, even when some halfspace errs on at most an $\eta$ fraction.

A $K$-tuple is a map $C : \{\pm1\}^n \to \{\pm1\}^K$ whose coordinates are literals on $K$ distinct variables; a $K$-formula is a collection of $m$ such tuples, and its XOR value is the maximum over assignments of the fraction of tuples whose literals have product $1$. For $m = m(n)$, $K = K(n)$ and $\eta \in (0, 1/2)$, the problem $\mathrm{CSP}^{\mathrm{rand},1-\eta}_m(\mathrm{XOR}_K)$ is easy if a randomized polynomial-time algorithm outputs "non-random" with probability at least $3/4$ on every formula of value at least $1 - \eta$, and, with probability $1 - o_n(1)$ over a random formula (tuples chosen uniformly and independently), outputs "random" with probability at least $3/4$; otherwise it is hard. Assumption 1.1: there are constants $c > 0$ and $\eta \in (0, 1/2)$ such that for every $K$ and $m = n^{c\log(K)\sqrt K}$ the problem is hard. Assumption 1.2: there are constants $c > 0$ and $\eta \in (0, 1/2)$ such that for every $s$, $K = \log^{s}(n)$ and $m = n^{cK}$ the problem is hard. A distribution $D$ on $\{\pm1\}^n \times \{\pm1\}$ is $\eta$-almost realizable if some halfspace has error at most $\eta$; an algorithm has non-trivial performance on a family if for some $c > 0$ its output has error at most $\frac12 - n^{-c}$ on every distribution in the family.

**Theorem (Daniely).** (i) Under Assumption 1.1, for every $\eta > 0$ there is no polynomial-time algorithm with non-trivial performance on $\eta$-almost-realizable distributions on $\{\pm1\}^n \times \{\pm1\}$; in particular no efficient algorithm has a constant approximation ratio. (ii) Under Assumption 1.2, for every $\nu > 0$ there is no polynomial-time algorithm with non-trivial performance on $2^{-\log^{1-\nu}(n)}$-almost-realizable distributions. Both statements allow arbitrary (improper) hypotheses.

## Expansion

The reduction maps a random $K$-XOR formula to a labeled sample on the Boolean cube: an almost satisfiable formula yields a distribution that some halfspace classifies with error at most $\eta$, while a random formula yields labels essentially independent of the examples. A learner beating error $1/2 - n^{-c}$ on the former but necessarily failing on the latter, checked on held-out examples, would refute random formulas. A good expansion adds pages for random XOR refutation and for the formula-to-sample reduction.

## Depends on

- [Learners and agnostic PAC learnability](../../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)
- [VC dimension of halfspaces](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)

## Proof depends on

- [VC dimension of halfspaces](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)

## Sources

- Amit Daniely, *Complexity theoretic limitations on learning halfspaces*, Proceedings of the 48th ACM Symposium on Theory of Computing (STOC 2016) (2016), Theorems 1.2 and 1.3 (hardness under the random K-XOR refutation hypothesis). <https://doi.org/10.1145/2897518.2897520>
