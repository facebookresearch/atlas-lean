# Orr's distribution of factors fixed during adaptive evolution

In Fisher's geometric model, a population far from its optimum that adapts by fixing one mutation at a time fixes factors whose sizes are approximately exponentially distributed overall, with successive steps shrinking roughly geometrically; Orr established this distribution of factors fixed during adaptation.

Let phenotypes lie in $\mathbb{R}^n$ with $n$ large, let fitness decrease with distance $z$ to an optimum, let mutations be random vectors of size $r$ with directions uniform on the sphere and sizes drawn from a fixed distribution, and let each favourable mutation be fixed with probability proportional to its selective advantage (Kimura's correction), one at a time (strong selection, weak mutation).

**Theorem (Orr, 1998).** Under the hypotheses above, in the adaptive walk starting at distance $z_0$, the expected phenotypic size of the $k$-th fixed factor decreases approximately geometrically in $k$, and the overall distribution of sizes of fixed factors (pooled over the walk) is approximately exponential:

$$
\mathbb{P}(\text{fixed factor size} > x) \approx e^{-x/\bar x}, \qquad x \ge 0,
$$

with mean $\bar x$ proportional to the initial distance $z_0$ for fixed mutational parameters; the result is robust to the precise mutational size distribution within broad families.

## Depends on

- [Probability that a random mutation is beneficial](../../fisher-s-geometric-model-of-adaptation/beneficial-prob.md)
- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)

## Proof depends on

- [Probability that a random mutation is beneficial](../../fisher-s-geometric-model-of-adaptation/beneficial-prob.md)
- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fisher's geometric model and Kimura's correction for fixation.
2. Adaptive walk to the optimum.
3. Distribution of sizes of fixed factors.

## Sources

- [H. A. Orr, *The population genetics of adaptation: the distribution of factors fixed during adaptive evolution*, Evolution 52 (1998), 935–949](https://doi.org/10.1111/j.1558-5646.1998.tb01823.x)
