# Query by committee for selective sampling

Freund, Seung, Shamir and Tishby proved that the query-by-committee algorithm learns homogeneous linear separators with a number of label queries logarithmic in one over epsilon whenever the expected information gain per query is bounded below.

**Theorem (Freund–Seung–Shamir–Tishby, 1997).** Let $C$ be a concept class with a prior distribution $\mathcal{P}$ over concepts, let unlabeled points arrive i.i.d. from a distribution $D$, and let the target be drawn from $\mathcal{P}$. The query-by-committee algorithm, on each point $x$, samples two concepts independently from the posterior (the prior restricted to the current version space) and requests the label of $x$ if they disagree. Say the pair $(\mathcal{P}, D)$ has expected information gain at least $g > 0$ if, for every version space reachable by the algorithm, the expected information (in bits) about the target revealed by the label of a queried point is at least $g$. If $C$ has VC dimension $d$ and $(\mathcal{P}, D)$ has expected information gain at least $g$, then with probability at least $1 - \delta$ the algorithm, after using $m = O\bigl(\frac{d}{g\varepsilon}\log\frac{1}{\varepsilon\delta}\bigr)$ unlabeled examples and $O\bigl(\frac{d}{g}\log\frac{m}{\delta}\bigr)$ label queries, has a version space in which a random concept has error at most $\varepsilon$ (Gibbs prediction). In particular, homogeneous linear separators in $\mathbb{R}^d$ with the uniform prior on the sphere and the uniform distribution on the sphere have expected information gain bounded below by an absolute constant, so the bound above applies to them with $g$ an absolute constant.

## Expansion

If the algorithm keeps receiving unlabeled points on which two random version-space members agree, the probability of disagreement, which upper bounds the expected Gibbs error, must be small; so long stretches without queries certify accuracy. Each query reveals expected information at least $g$ bits about the target, while the total information about the target that can be revealed by labels of $m$ points is at most $\log_2$ of the number of labelings, $O(d\log m)$ by Sauer's lemma. Hence the number of queries is $O(d\log(m)/g)$. For linear separators with uniform prior and distribution, a geometric argument on the version space (a convex cone) shows that the information gain of a random disagreeing query is bounded below.

Key unstated prerequisites needed before this node is ready for formalization:

- Gibbs prediction and the query-by-committee rule.
- Expected information gain of label queries and the information bound via Sauer's lemma.
- Information gain for homogeneous linear separators under uniform prior and distribution.

## Depends on

- [The perceptron converges](../../../online-learning-and-boosting/perceptron/train-converges.md)

## Proof depends on

- [The perceptron converges](../../../online-learning-and-boosting/perceptron/train-converges.md)
- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)

## Sources

- Y. Freund, H. S. Seung, E. Shamir and N. Tishby, "Selective sampling using the query by committee algorithm", Machine Learning 28(2–3) (1997), 133–168, [doi:10.1023/A:1007330508534](https://doi.org/10.1023/A:1007330508534) (main theorem on the query by committee algorithm and its application to perceptrons).
