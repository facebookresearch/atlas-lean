# Finite c.e. sets encode PAC learnability

Let $\mathbb N=\{0,1,\ldots\}$, and let $(W_j)_{j\in\mathbb N}$ be the standard enumeration of computably enumerable subsets of $\mathbb N$. Fix a computable list $(h_i)_{i\in\mathbb N}$ of all eventually constant functions $\mathbb N\to\{0,1\}$. Such a list is obtained by coding a finite binary string followed by a constant binary tail. Define

$$
\mathcal H_j=\{h_i:i\in\mathbb N,\ i\le |W_j|\},
$$

where $i\le |W_j|$ means that $W_j$ contains at least $i$ distinct elements, and hence holds for all $i$ when $W_j$ is infinite. Then $(\mathcal H_j)_{j\in\mathbb N}$ is a computable family of nonempty classes, and for every $j$, the class $\mathcal H_j$ is proper agnostic PAC learnable for $0$–$1$ loss if and only if $W_j$ is finite. No computability condition is imposed on the learner or its sample-complexity bound.

## Depends on

- [Computable family of binary hypothesis classes](computable-family-of-binary-hypothesis-classes.md)
- [Agnostic PAC learnability with one learner for all sample sizes](../../agnostic-pac-learning-and-uniform-convergence/agnostic-pac-sample-complexity.md)

## Proof depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Expansion

At stage $s$, let $W_{j,s}$ be the finite set of distinct elements seen in the enumeration of $W_j$ so far. List all codes $i$ with $0\le i\le |W_{j,s}|$. Every eligible code eventually appears, and no ineligible code is listed. In particular, $h_0$ is always listed, even when $W_j$ is empty.

If $W_j$ has $k$ elements, $\mathcal H_j$ contains at most $k+1$ distinct hypotheses. A shattered set of size $d$ would require at least $2^d$ distinct hypotheses, one per binary labeling, so the VC dimension is finite. If $W_j$ is infinite, $\mathcal H_j$ contains every eventually constant hypothesis. Every labeling of any finite set of inputs extends to one of these hypotheses by setting the function to zero off that set. Thus the VC dimension is infinite. The fundamental theorem on the countable discrete domain $\mathbb N$ translates these two cases into PAC learnability and nonlearnability, respectively.

## Sources

- Tom F. Sterkenburg, *On characterizations of learnability with computable learners*, COLT 2022, Proceedings of Machine Learning Research 178 (2022), pp. 3365–3379. [arXiv v2](https://arxiv.org/pdf/2202.05041v2), §2.3, Example 2 (the eventually constant base class, arXiv p. 5), §4.2, proof of Proposition 4 (the initial-segment construction, arXiv p. 11), and §2.1, Theorem 1 (arXiv p. 4).
