# Finite-stage normal form for PAC learnability

Let $(\mathcal H_j)_{j\in\mathbb N}$ be a computable family of nonempty classes of total computable binary hypotheses on $\mathbb N=\{0,1,\ldots\}$. PAC learnability here means proper agnostic learnability for $0$–$1$ loss, with no computability requirement on the learner or the sample-complexity bound.

There is a total computable predicate $B(j,d,s)$ on triples of natural numbers, obtainable uniformly from the family enumeration and decoding algorithms, such that for every $j\in\mathbb N$,

$$
\mathcal H_j\text{ is PAC learnable}
\quad\Longleftrightarrow\quad
\exists d\ge 1\;\forall s\in\mathbb N\;\neg B(j,d,s).
$$

## Depends on

- [Computable family of binary hypothesis classes](computable-family-of-binary-hypothesis-classes.md)
- [Agnostic PAC learnability with one learner for all sample sizes](../../agnostic-pac-learning-and-uniform-convergence/agnostic-pac-sample-complexity.md)

## Proof depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Expansion

For $d\ge 1$, test whether there are $d$ distinct inputs in $\{0,\ldots,s\}$ such that every binary labeling of those inputs is realized by some code listed for $\mathcal H_j$ in the first $s$ steps. Count a code as a witness only if decoding it and evaluating its hypothesis on the chosen inputs finishes within $s$ steps and gives the specified labels. Take $B(j,d,s)$ to be the result of this finite test and set $B(j,0,s)$ to false.

If $B(j,d,s)$ holds, the exhibited set is shattered: every labeling is the restriction of a member of $\mathcal H_j$. Conversely, a shattered set of size $d$ has finitely many labelings; choose one listed code realizing each labeling. Some stage is large enough to include all its inputs, all these codes, and the required computations. Thus $\forall s\,\neg B(j,d,s)$ holds exactly when there is no shattered set of size $d$. Since a subset of a shattered set is shattered, some such $d\ge 1$ exists exactly when the VC dimension is finite, including dimension zero. The fundamental theorem gives the claimed equivalence on the countable discrete domain.

## Sources

- Tom F. Sterkenburg, *On characterizations of learnability with computable learners*, COLT 2022, Proceedings of Machine Learning Research 178 (2022), pp. 3365–3379. [arXiv v2](https://arxiv.org/pdf/2202.05041v2), §2.1, Definitions 1 and 3 and Theorem 1 (arXiv pp. 3–4), and §4.2, Eq. (3) and Fact 3 (arXiv p. 11). The stage predicate makes the bounded computation in the upper-bound argument explicit.
