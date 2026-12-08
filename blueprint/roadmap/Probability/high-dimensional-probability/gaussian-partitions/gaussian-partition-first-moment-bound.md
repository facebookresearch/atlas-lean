# The sharp bound for Gaussian partition first moments

For positive integers $d$ and $k$, let $\gamma_d=N(0,I_d)$ on Euclidean $\mathbb R^d$. Suppose that $(A_i)_{i<k}$ are measurable sets and that $\gamma_d$-almost every point belongs to exactly one of them. Empty cells and unequal cell masses are allowed. Write $b_i=\int_{A_i}x\,d\gamma_d(x)$, without dividing by the measure of the cell. Then

$$\sum_{i<k}\|b_i\|_2^2\le\frac9{8\pi}.$$

The explicit attaining partition, for $d\ge2$ and $k\ge3$, is the separate [planar propeller construction](gaussian-propeller-attains-bound.md).

## Depends on

- [First moments of Gaussian partitions](gaussian-partition-moment.md).

## Expansion

Separate the reduction to partitions determined by finitely many linear scores from the sharp estimate on the resulting moment optimization. Track the measurable partition condition through the reduction, including empty cells and ties, and preserve the unnormalized moments when comparing dimensions and numbers of cells. The planar construction gives the matching value, not the upper bound.

## Sources

- OpenAI Math, the upper-bound conjunct of the pinned [`AllPartitions` statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianPropeller.lean#L34-L40), and its [proof in `all_partitions`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianPropeller/Main.lean#L78-L82).
- OpenAI Math, [*The Gaussian propeller bound in every dimension*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026/main.pdf), accompanying manuscript, and the [scope of its Lean formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/096.md).
