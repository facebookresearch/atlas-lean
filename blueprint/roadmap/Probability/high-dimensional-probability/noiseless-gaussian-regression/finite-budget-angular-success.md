# Uniform angular success at a finite sample budget

For $d\ge3$, let an admissible seeded learner retain $M$ bits and have horizon $T\ge0$. Write $P_{\rm av}(\varepsilon)$ for its angular success under the uniform sphere prior, including its independent seed and Gaussian rows. For every $\varepsilon>0$ and natural $a,q$ with $q\ge2$, $2q\le a$ and $2a\le d-1$,

$$
P_{\rm av}(\varepsilon)\le (T+1)\,3\cdot4^d\varepsilon^a
\left(32768^d\,2^{M/q}\right)^{\lfloor T/q\rfloor+1}.
$$

The exponent $M/q$ in the state factor is a real quotient. In contrast, the number of factors uses integer division and is **not** $\lceil T/q\rceil$. The multiplicative $T+1$ accounts for possible output times, not additional persistent states.

## Depends on

- [Seeded finite-state noiseless Gaussian learner](seeded-noiseless-gaussian-learner.md)
- [Uniform Success](uniform-success-2.md)

## Proof depends on

- [A stopped output is witnessed by a fixed-budget prefix](stopped-output-prefix-witness.md)
- [Local spherical mass of a terminal accuracy cap](terminal-accuracy-cap-mass.md)
- [Backward propagation of local mass through a finite-state stream](backward-block-mass-budget.md)

## Proof sketch

Fix a seed for which the transition state maps have measurable versions. In dimension at least three the true sphere-prior row–label law is absolutely continuous with respect to Gaussian row times Lebesgue label. The versions therefore agree on the visited pairs almost surely under that prior; this step does not assert agreement for every fixed signal. Bound the cap mass for each forced prefix, sum over its possible length, then integrate the bound over the original seed law.

## Sources

- [Prefix laws and the bound for a measurable route](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Transfer.lean#L27-L81).
- [Fixed-seed estimate and `streaming_success_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Success.lean#L23-L100); [the finite real factor at success two thirds](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Precision.lean#L22-L43).
