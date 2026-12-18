# Parker–Baker–Smith theory of the evolution of anisogamy

If zygote fitness rises steeply with zygote size and gamete number trades off against gamete size, disruptive selection in an isogamous population produces a stable anisogamous state with many small gametes and few large ones; Parker, Baker and Smith derived when anisogamy evolves.

Let each individual have a fixed reproductive budget $M$ and produce $n = M/m$ gametes of size $m > 0$, let gametes fuse at random, and let a zygote formed from gametes of sizes $m_1, m_2$ have fitness $f(m_1 + m_2)$ with $f$ increasing, twice differentiable and $f(0) = 0$.

**Theorem (Parker, Baker and Smith, 1972).** Under the hypotheses above, the fitness of a rare gamete size $m$ in a population producing gametes of size $m_0$ is proportional to $f(m + m_0)/m$, so an isogamous population at $m_0$ is evolutionarily stable only if $m_0$ maximises this locally, and it is unstable to divergence of gamete sizes (disruptive selection) when

$$
\frac{d^{2}}{dm^{2}}\Big[\frac{f(m + m_0)}{m}\Big]_{m = m_0} > 0 \quad\text{at a singular point } m_0,
$$

which holds when $f$ is sufficiently convex (zygote fitness accelerating with size); the resulting stable state has one gamete class small and numerous (male) and the other large (female).

## Depends on

None.

## Proof depends on

- [Convergence stability](../../../population-dynamics/classification-of-adaptive-dynamics-singular-str/convergence-stable-iff-and-gradient.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Gamete size–number trade-off and zygote fitness.
2. Disruptive selection on isogamous gamete size.
3. Stability conditions for anisogamy.

## Sources

- [G. A. Parker, R. R. Baker and V. G. F. Smith, *The origin and evolution of gamete dimorphism and the male-female phenomenon*, J. Theor. Biol. 36 (1972), 529–553](https://doi.org/10.1016/0022-5193%2872%2990007-0)
