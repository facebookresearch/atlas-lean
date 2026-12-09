# Reflection bounds angular success below a linear sample budget

Let $d>0$ and let an admissible seeded learner observe at most $T$ exact Gaussian row–label pairs in dimension $d$. If $4T\le d$ and $\varepsilon\le1/10$, its angular success under the uniform sphere prior is at most $21/32$, irrespective of how many states it has. Since $21/32<2/3$, this estimate supplies a linear lower bound on the horizon even at constant accuracy.

## Depends on

- [Seeded finite-state noiseless Gaussian learner](seeded-noiseless-gaussian-learner.md)
- [Uniform Success](uniform-success-2.md)

## Proof depends on

## Proof sketch

Reflect the signal in the span of the pre-generated rows. Reflection preserves the sphere prior and every observed label, so the learner returns the same estimate for the original and reflected signals at a fixed seed. If both estimates succeed, the two signals have chord distance at most $2\varepsilon$. Spherical isotropy controls the mass of such nearly fixed signals via the dimension of the row span, which is at most $T$.

## Sources

- [Spherical projection second moment and reflection estimate](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Sphere.lean#L306-L323); [`sphere_reflection_success_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Sphere.lean#L381-L400).
- [The learner estimate `linear_success_bound`, including the constant $21/32$](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Rotational.lean#L86-L130).
- [*Memory and precision in noiseless Gaussian regression*, Lemma 6.1, pp. 18–19 (full-data reflection argument)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=18).
