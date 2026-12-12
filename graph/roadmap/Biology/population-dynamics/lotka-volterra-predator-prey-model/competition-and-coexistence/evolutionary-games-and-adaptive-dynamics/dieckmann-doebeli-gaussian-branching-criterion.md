# Dieckmann-Doebeli branching criterion for Gaussian competition and carrying-capacity kernels

For logistic competition with Gaussian carrying capacity and Gaussian competition kernel, the optimal trait is convergence stable and is an evolutionary branching point exactly when competition is narrower than the carrying-capacity curve.

Let an asexual population with trait $x \in \mathbb{R}$ follow logistic competition with carrying capacity $K(x) = K_0\exp\bigl(-x^2/(2\sigma_K^2)\bigr)$ and competition kernel $\alpha(x - y) = \exp\bigl(-(x - y)^2/(2\sigma_\alpha^2)\bigr)$, $K_0, \sigma_K, \sigma_\alpha > 0$, so the invasion fitness of a rare mutant $y$ in a monomorphic resident $x$ at equilibrium is $s_x(y) = r\bigl(1 - \alpha(y - x)K(x)/K(y)\bigr)$ with $r > 0$.

**Theorem (Dieckmann and Doebeli, 1999).** The trait $x^* = 0$ is the unique singular strategy and is always convergence stable; it is an evolutionary branching point (invadable by nearby mutants, leading to a stable dimorphism) if and only if

$$
\sigma_\alpha < \sigma_K,
$$

and an evolutionarily stable strategy if $\sigma_\alpha > \sigma_K$. With assortative mating on an ecological or marker trait, branching leads to sympatric speciation in sexual populations.

## Depends on

None.

## Proof depends on

- [Evolutionary branching point](../../../../../Biology/population-dynamics/classification-of-adaptive-dynamics-singular-str/branching-point.md)
- [Convergence stability](../../../../../Biology/population-dynamics/classification-of-adaptive-dynamics-singular-str/convergence-stable-iff-and-gradient.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lotka–Volterra competition with Gaussian kernels and invasion fitness.
2. Selection gradient, convergence stability and evolutionary stability of the singular strategy via second derivatives.
3. Branching criterion and extension to sexual populations with assortative mating.

## Sources

- [U. Dieckmann and M. Doebeli, *On the origin of species by sympatric speciation*, Nature 400 (1999), 354-357](https://doi.org/10.1038/22521)
- [S. A. H. Geritz, E. Kisdi, G. Meszena and J. A. J. Metz, *Evolutionarily singular strategies and the adaptive growth and branching of the evolutionary tree*, Evol. Ecol. 12 (1998), 35-57](https://doi.org/10.1023/A:1006554906681)
