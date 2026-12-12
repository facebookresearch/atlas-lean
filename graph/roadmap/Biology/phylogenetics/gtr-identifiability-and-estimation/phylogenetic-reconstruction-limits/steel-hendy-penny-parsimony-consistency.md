# Steel-Hendy-Penny conditions for consistency of maximum parsimony

Maximum parsimony is not always misled: for four taxa under the two-state symmetric model, the topology it selects in the limit is the one maximizing an explicit score built from edge parameters, so consistency is decided by two strict inequalities that hold for all molecular-clock quartets.

Let $T$ be the unrooted quartet tree $12|34$ with pendant edges $1,2,3,4$ and internal edge $0$, under the two-state symmetric (Cavender–Farris–Neyman) model with uniform root and edge flip probabilities $p_e\in(0,\tfrac12)$; put $\theta_e=1-2p_e\in(0,1)$. From $N$ i.i.d. sites, maximum parsimony on four taxa selects the quartet topology whose informative pattern class ($xxyy$ for $12|34$, $xyxy$ for $13|24$, $xyyx$ for $14|23$, with $x\ne y$) is most frequent.

**Theorem (Steel–Hendy–Penny, 1993).** Under the hypotheses above, put $S_{12|34}=\theta_1\theta_2+\theta_3\theta_4$, $S_{13|24}=\theta_0(\theta_1\theta_3+\theta_2\theta_4)$ and $S_{14|23}=\theta_0(\theta_1\theta_4+\theta_2\theta_3)$. If one topology $\tau$ has strictly the largest score, maximum parsimony returns $\tau$ with probability tending to $1$ as $N\to\infty$; if the largest score is attained by two or more topologies, it returns any fixed one of them with probability bounded away from $1$. In particular it is consistent if and only if

$$
\theta_1\theta_2+\theta_3\theta_4\ >\ \theta_0\,\max\{\theta_1\theta_3+\theta_2\theta_4,\ \theta_1\theta_4+\theta_2\theta_3\}.
$$

By Hadamard conjugation the probability of the informative class of $\tau$ equals $\tfrac18\big(1+\theta_1\theta_2\theta_3\theta_4-S_{12|34}-S_{13|24}-S_{14|23}\big)+\tfrac14S_\tau$, with the same first term for all three classes, so differences of class probabilities equal $\tfrac14$ times differences of scores; for example $\mathbb P(xyxy)-\mathbb P(xyyx)=\tfrac14\theta_0(\theta_1-\theta_2)(\theta_3-\theta_4)$. A wrong topology wins only if it beats both others: for $(\theta_1,\theta_2,\theta_3,\theta_4,\theta_0)=(0.9,0.1,0.7,0.3,0.95)$ the scores are $0.300$, $0.627$ and $0.323$, so $13|24$ is the limit. For molecular-clock quartets with a positive internal edge the inequality holds: for the balanced shape $\theta_1=\theta_2=a$, $\theta_3=\theta_4=c$ it reads $a^2+c^2>2ac\,\theta_0$; for the caterpillar $(((1,2),3),4)$ one has $\theta_1=\theta_2=a$ and $\theta_3=a\theta_0$, and the difference of the two sides is $a^2(1-\theta_0^2)>0$. The Felsenstein zone $p^2>q(1-q)$ is the special case with two long non-sister edges.

## Depends on

- [Symmetric two-state model on a branch](../../distance-methods/pulley-principle-logdet-distances-and-felsenstei/two-state.md)

## Proof depends on

- [Hadamard conjugation for group-based models](../../phylogenetic-invariants/hadamard-conjugation-for-group-based-models.md)
- [Probability of a site pattern on a quartet](../../distance-methods/pulley-principle-logdet-distances-and-felsenstei/pattern-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Informative pattern classes on a quartet and the four-taxon parsimony rule.
2. Hadamard computation of pattern-class probabilities in terms of theta_e = 1-2p_e.
3. Consistency criterion, the Felsenstein-zone special case and molecular-clock quartets.

## Sources

- [M. A. Steel, M. D. Hendy and D. Penny, *Parsimony Can Be Consistent!*, Systematic Biology (1993)](https://doi.org/10.1093/sysbio/42.4.581)
