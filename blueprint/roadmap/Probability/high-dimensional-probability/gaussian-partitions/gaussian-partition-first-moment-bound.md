# The Gaussian propeller bound for partition first moments

The statement that, for all positive integers $d$ and $k$, all measurable sets $(A_i)_{i<k}$ such that $\gamma_d$-almost every point belongs to exactly one of them satisfy the inequality below, where $\gamma_d=N(0,I_d)$ on Euclidean $\mathbb R^d$ and $b_i=\int_{A_i}x\,d\gamma_d(x)$, without dividing by the measure of the cell. Empty cells and unequal cell masses are allowed.

$$\sum_{i<k}\|b_i\|_2^2\le\frac9{8\pi}.$$

The separate [planar propeller statement](gaussian-propeller-attains-bound.md) concerns equality for $d\ge2$ and $k\ge3$.

## Depends on

- [First moments of Gaussian partitions](gaussian-partition-moment.md).

## Expansion

Separate the reduction to partitions determined by finitely many linear scores from the estimate on the resulting moment optimization. Track the measurable partition condition through the reduction, including empty cells and ties, and preserve the unnormalized moments when comparing dimensions and numbers of cells. The planar construction concerns the matching value, not the upper bound.

## Remarks

The source's claims beyond the statement above. OpenAI, [*The Gaussian propeller bound in every dimension*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026/main.pdf) (24 September 2026), abstract: “We prove the Gaussian propeller conjecture: for every finite measurable partition of a Euclidean space, the sum of the squared lengths of its Gaussian first moments is at most 9/(8π).” The source is an unrefereed preprint.

## Sources

- OpenAI Math, [*The Gaussian propeller bound in every dimension*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026/main.pdf), accompanying manuscript.
