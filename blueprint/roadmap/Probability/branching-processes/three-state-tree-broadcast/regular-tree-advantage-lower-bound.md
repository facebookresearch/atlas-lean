# A depth-uniform lower bound for the regular-tree advantage

Fix an integer $b\ge 2$ and $-1/2\le\lambda\le 1$ with $b\lambda^2>1$. On the regular $b$-ary tree, let $a_n$ be the expected total variation between the posterior of the uniform root spin given the depth-$n$ multiset observation and its prior. Use the uniform posterior when the observation has zero mass. Set

$$
C=2+\frac{2(b^2-b)\lambda^2}{(b\lambda)^2-b}.
$$

At every depth $n\ge 0$ the advantage satisfies $a_n\ge 1/(3C)$. The bound is positive and independent of $n$.

## Depends on

- [Three-state broadcast law and multiset observations](three-state-multiset-observation.md)

## Proof depends on

- [A score inequality for three-state reconstruction advantage](score-inequality-for-advantage.md)

## Proof outline

Give color $0$ score $2$ and each other color score $-1$. Sum these scores over the observed boundary, counting multiplicities. Conditional on root color $i$, the sum has mean $(b\lambda)^n$ times the score of $i$. Its mean under the uniform root is zero, and its second moment is at most $C(b\lambda)^{2n}$. The score inequality bounds the squared difference between the color-$0$ mean and the marginal mean by $12a_n$ times this second moment.

## Sources

- [OpenAI, boundary score and its conditional moments](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Supercritical.lean#L60-L101) and [marginal moments and second-moment bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Supercritical.lean#L151-L168).
- [Score inequality and `supercritical_advantage_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Supercritical.lean#L284-L325); [choice of $C$ and regular specialization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Supercritical.lean#L329-L362).
