# Taylor–Frank direct fitness method for kin selection

For a continuous social trait the selection gradient can be computed by differentiating an individual's fitness with respect to the phenotypes of all interactants, each weighted by relatedness; Taylor and Frank showed that this direct-fitness method yields the same equilibria as inclusive fitness.

Let the fitness of a focal individual be a differentiable function $w(y_\bullet, y_1, \dots, y_k)$ of its own phenotype $y_\bullet$ and the phenotypes of interactants, let phenotypes be $y = z + \epsilon g$ for small genetic deviations $g$, and let $r_i$ be the regression relatedness of interactant $i$ to the focal individual; evaluate derivatives at the monomorphic resident $z$.

**Theorem (Taylor and Frank, 1996).** Under the hypotheses above, the direction of selection on the mean phenotype is the sign of

$$
\frac{dw}{dg} = \frac{\partial w}{\partial y_\bullet} + \sum_{i=1}^{k} r_i\,\frac{\partial w}{\partial y_i},
$$

so candidate evolutionarily stable phenotypes solve $dw/dg = 0$; the same expression equals the inclusive-fitness effect, and class structure is handled by weighting classes by reproductive values.

## Depends on

- [Regression relatedness](../hamilton-s-rule/relatedness.md)

## Proof depends on

- [Regression relatedness](../hamilton-s-rule/relatedness.md)
- [Hamilton's rule for an increase of the mean trait](../hamilton-s-rule/hamilton-rule.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fitness as a function of actor and partner phenotypes.
2. Relatedness-weighted derivative (direct fitness).
3. Equivalence with inclusive fitness and class structure.

## Sources

- [P. D. Taylor and S. A. Frank, *How to make a kin selection model*, J. Theor. Biol. 180 (1996), 27–37](https://doi.org/10.1006/jtbi.1996.0075)
