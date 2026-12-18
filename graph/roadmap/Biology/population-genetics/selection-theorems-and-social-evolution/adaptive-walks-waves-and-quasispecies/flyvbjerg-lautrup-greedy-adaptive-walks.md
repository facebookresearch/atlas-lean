# Flyvbjerg–Lautrup length of greedy adaptive walks on rugged landscapes

For greedy adaptive walks on uncorrelated rugged landscapes, which always move to the fittest neighbour, Flyvbjerg and Lautrup showed that the mean walk length stays bounded as the neighbourhood grows, tending to $e - 1$.

Let every genotype have $D$ one-mutant neighbours with fitnesses independent uniform on $[0,1]$, assume as a modelling approximation that the neighbours of each newly reached genotype other than the one just left are fresh independent draws, start at a uniformly random genotype, and at each step move to the fittest neighbour if it is fitter than the current genotype, otherwise stop.

**Theorem (Flyvbjerg and Lautrup, 1992).** Under the hypotheses above, in the limit $D \to \infty$ the walk, having taken $k \ge 1$ steps, takes another step with probability tending to $1/(k+1)$ (the current fitness is close to the maximum of about $kD$ uniforms), so $\mathbb{P}(T \ge k) \to 1/k!$ and

$$
\lim_{D \to \infty}\mathbb{E}[T_{\mathrm{greedy}}] = \sum_{k \ge 1}\frac{1}{k!} = e - 1.
$$

For finite $D$ the first comparison includes the starting genotype and later batches have $D - 1$ fresh neighbours, so the step probabilities are only asymptotically $1/(k+1)$; the authors give exact generating functions. The random fitter-neighbour walk instead has mean length growing like $\log D$.

## Depends on

None.

## Proof depends on

- [Probability integral transform](../../../../Probability/distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)
- [Order statistics of uniform variables have beta laws](../../../../Probability/distributions/continuous/has-law-order-statistic-beta-measure.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Greedy walk on an uncorrelated landscape with fresh neighbourhoods.
2. Order statistics of uniforms and the limiting step probabilities $1/(k+1)$.
3. Limit of the mean walk length and finite-$D$ corrections.

## Sources

- [H. Flyvbjerg and B. Lautrup, *Evolution in a rugged fitness landscape*, Phys. Rev. A 46 (1992), 6714–6723](https://doi.org/10.1103/PhysRevA.46.6714)
