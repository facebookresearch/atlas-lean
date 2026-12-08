# The planar propeller attains the Gaussian first-moment bound

For integers $d\ge2$ and $k\ge3$, take the [three closed planar propeller sectors](gaussian-planar-propeller-partition.md), extended in the remaining coordinates, and use empty cells for the remaining labels. With $b_i=\int_{A_i}x\,d\gamma_d(x)$ the unnormalized first moments under the standard Gaussian law,

$$\sum_{i<k}\|b_i\|_2^2=\frac9{8\pi}.$$

The statement is about this construction, not uniqueness of an optimizer. It makes no claim of attainment when $d<2$ or $k<3$.

## Depends on

- [First moments of Gaussian partitions](gaussian-partition-moment.md).
- [The three closed propeller sectors form a Gaussian partition](gaussian-planar-propeller-partition.md).

## Proof

The coordinate functions are integrable under the Gaussian law. For the sector centered around the positive $u$-axis, polar coordinates have $r\ge0$ and $-\pi/3\le\theta\le\pi/3$. Reflection in that axis gives zero $v$-component. The $u$-component is

$$\frac{1}{2\pi}\int_0^\infty r^2e^{-r^2/2}\,dr\int_{-\pi/3}^{\pi/3}\cos\theta\,d\theta=\sqrt{\frac{3}{8\pi}},$$

using integration by parts and the Gaussian integral for the radial factor $\sqrt{\pi/2}$, and $2\sin(\pi/3)=\sqrt3$ for the angular factor. The remaining coordinates have zero contribution by independence and centering. Rotation gives the same moment norm for each of the other two sectors. Each empty part contributes zero, so adding the three squared norms gives the stated value.

## Sources

- OpenAI Math, the attainment conjunct of [`all_partitions`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianPropeller/Main.lean#L78-L82), with the [exact construction and statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianPropeller.lean#L27-L40) and the [attainment proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianPropeller/Attainment.lean#L266-L327).
- The [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianPropeller.json) names the theorem `OAI.GaussianPropeller.all_partitions` and allows only `propext`, `Quot.sound`, and `Classical.choice`. The [cert-machine verification record, `GaussianPropeller` entry](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) and the [successful comparator job](https://github.com/carlostoledo1891/cert-machine/actions/runs/38019899278/job/114118559857) document acceptance by both Lean’s kernel and nanoda at the pinned commit.
- [*The Gaussian propeller bound in every dimension*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026/main.pdf), accompanying manuscript, §1.1 (“The attaining propeller”), for the polar-integral calculation on this page. The Lean implementation cited above establishes the same value by a different calculation.
