# Uniform convergence implies ERM is an agnostic PAC learner

Let $H$ be a set of hypotheses with a loss $\ell(h, z) \in \mathbb{R}$ on examples $z$, and $C \subseteq H$ a class on which the loss is nonnegative. Suppose that $N(\varepsilon, \delta)$ is a [uniform convergence](uniform-convergence-property-and-eps-representative-samples.md) bound for the loss on $C$, and let $A$ be a learner on samples of size $m \ge 1$ that is an [empirical risk minimizer](../empirical-risk-minimization/is-erm.md) over $C$ on every sample. Then for every $\varepsilon, \delta \in (0, 1)$ with $m \ge N(\varepsilon/2, \delta)$, $A$ is an $(\varepsilon, \delta)$-correct [agnostic PAC learner](learners-and-agnostic-pac-learnability.md) for $C$ with $m$ samples, over all distributions.

## Related topics

- [Empirical risk minimization under a uniform deviation bound](../../generalization-bounds-and-concentration/risk-le-add-two-mul-of-forall-abs-sub-le.md): if $\hat f$ minimizes $\hat R$ over a class and $|\hat R(f) - R(f)| \le s$ for every $f$ of the class, then $R(\hat f) \le R(f) + 2s$ for every $f$ of the class.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Lemma 4.2 and Corollary 4.4; the book's losses are nonnegative. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
