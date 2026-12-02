# Implementable social choice functions are evidence-monotonic

In an environment with evidence, if a mechanism $(M,g)$ implements the social choice function $f$ in pure-strategy Nash equilibrium, with only least-cost evidence submitted in equilibrium, then $f$ is evidence-monotonic. In particular, with evidence available Maskin monotonicity is no longer necessary, but evidence monotonicity is.

## Proof sketch

For each $\theta$ pick an equilibrium $(m(\theta),e(\theta))$ with outcome $f(\theta)$ and put $e^*(\theta) = e(\theta)$, which is least-cost evidence by the implementation notion. If the hypothesis of evidence monotonicity holds for $\theta$ and $\theta'$, every deviation that was unprofitable in state $\theta$ stays unprofitable in state $\theta'$, so $(m(\theta),e^*(\theta))$ is also an equilibrium in state $\theta'$, and implementation gives $f(\theta') = f(\theta)$.

## Depends on

- [Evidence monotonicity](evidence-monotonicity.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 3, Theorem 1 and its proof; Example 1 (Maskin monotonicity is not necessary).
