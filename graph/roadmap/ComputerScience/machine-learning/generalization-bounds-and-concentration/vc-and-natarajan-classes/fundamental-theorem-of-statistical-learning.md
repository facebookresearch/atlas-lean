# Fundamental theorem of statistical learning (binary, 0-1 loss)

Let $H$ be a class of functions from $X$ to $\{0,1\}$ with 0-1 loss, satisfying the measurability conditions needed for
the uniform-convergence argument. The following are equivalent: (1) $H$ has the uniform convergence property;
(2) every ERM rule is an agnostic PAC learner for $H$; (3) $H$ is agnostic PAC learnable; (4) $H$ is PAC learnable;
(5) every ERM rule is a PAC learner for $H$; (6) $\mathrm{VCdim}(H) < \infty$.

## Expansion

- Define the VC dimension of a class $H$ of functions from $X$ to $\{0,1\}$ as the maximal size of a set $C\subseteq X$ shattered by $H$, infinite if arbitrarily large sets are shattered (Shalev-Shwartz and Ben-David, 2014, §6.2, Definition 6.5, p. 70).
- Define an ERM rule for $H$ as a learner that outputs a hypothesis in $H$ minimizing the empirical risk on the training sample (Shalev-Shwartz and Ben-David, 2014, §2.2–2.3, p. 35).
- Prove that if $\operatorname{VCdim}(H)\le d<\infty$, then the growth function satisfies $\tau_H(m)\le\sum_{i=0}^d\binom mi$ for all $m$, and $\tau_H(m)\le(em/d)^d$ for $m>d+1$ (Shalev-Shwartz and Ben-David, 2014, §6.5.1, Lemma 6.10 (Sauer–Shelah–Perles) and its proof, pp. 74–75).
- Prove that for every distribution $D$ and $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$, every $h\in H$ has $|L_D(h)-L_S(h)|\le(4+\sqrt{\log\tau_H(2m)})/(\delta\sqrt{2m})$ (Shalev-Shwartz and Ben-David, 2014, §6.5.2, Theorem 6.11 and its proof, pp. 75–77).

## Depends on

- [Uniform convergence property and eps-representative samples](../../pac-learning/agnostic-pac-learning-and-uniform-convergence/uniform-convergence-property-and-eps-representative-samples.md)
- [Agnostic PAC learnability with one learner for all sample sizes](../../pac-learning/agnostic-pac-learning-and-uniform-convergence/agnostic-pac-sample-complexity.md)
- [The realizable distribution family](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/realizable-family.md)

## Proof depends on

- [VC classes have uniform convergence (upper half of the quantitative fundamental theorem)](vc-classes-have-uniform-convergence.md)
- [Shattering lower bound for PAC learning](../shattering-lower-bound-for-pac-learning.md)
- [Uniform convergence implies ERM is an agnostic PAC learner](../../pac-learning/agnostic-pac-learning-and-uniform-convergence/uniform-convergence-implies-erm-is-an-agnostic-pac-learner.md)

## Related topics

- [The fundamental theorem of PAC learning](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/is-paclearnable-realizable-family-iff-ha.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Theorem 6.7, proved in Section 6.5. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
