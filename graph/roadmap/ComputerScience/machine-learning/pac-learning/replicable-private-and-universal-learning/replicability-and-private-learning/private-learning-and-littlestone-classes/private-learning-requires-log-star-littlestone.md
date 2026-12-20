# Private learning requires log-star of the Littlestone dimension samples

Every $(1/16, 1/16)$-accurate $(0.1, O(1/(n^2 \log n)))$-differentially private learner for a class $H$ of Littlestone dimension $d$, proper or improper, uses $n = \Omega(\log^* d)$ examples. In particular, the class of thresholds over $\mathbb{N}$ (VC dimension one, infinite Littlestone dimension) has no such learner at any sample size $n$, and every class that is privately learnable, in the sense of a family of learners with privacy $\varepsilon(n) = o(1)$ and negligible $\delta(n) = n^{-\omega(1)}$ at their own sample size $n$, has finite Littlestone dimension: for all large $n$ these learners are $(1/16, 1/16)$-accurate and $(0.1, 1/(n^2 \log n))$-differentially private, so the bound applies with $n$ fixed and gives $\log^* d = O(n)$. A $\delta$ that merely tends to zero is not enough for this conclusion, as explained on [Finite Littlestone dimension implies private learnability](littlestone-classes-are-privately-learnable.md).

## Proof sketch

By the threshold lemma it suffices to show that privately learning thresholds on an ordered domain of size $N$ needs $\Omega(\log^* N)$ samples. Given a private learner on $n$ examples, color each increasing $n$-tuple of domain points by the (discretized) behavior of the learner on the corresponding threshold samples; Ramsey's theorem for hypergraphs yields a large homogeneous set when $N$ exceeds a tower of height about $n$. On an $n$-homogeneous set of size $k$ the learner's predictions depend, up to small error, only on the position of a point relative to the sample, and privacy together with accuracy then forces $k \le 2^{O(n^2 \log^2 n)}$; combined with the Erdős–Rado bound this makes $N$ at most a tower of height $O(n)$.

## Depends on

- [Private PACLearner Model](private-paclearner-model.md)
- [Is Proper](is-proper.md)
- [Is Privately Learnable](is-privately-learnable.md)
- [The Littlestone dimension is the optimal mistake bound](../../../../online-learning-and-boosting/online-classification-mistake-bounds-littlestone-dimension/the-littlestone-dimension-is-the-optimal-mistake-bound.md)

## Proof depends on

- [Large Littlestone dimension forces large threshold subclasses](littlestone-dimension-contains-thresholds.md)

## Sources

- N. Alon, R. Livni, M. Malliaris, S. Moran, "Private PAC Learning Implies Finite Littlestone Dimension", STOC (2019), arXiv:1806.00949, Section 3 (definition of private learnability), Theorem 1, Corollary 2, Lemmas 9 and 10.
