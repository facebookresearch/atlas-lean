# Inalienable and alienable evidence implement the same social choice functions

In an economic [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md) with at least three players, a social choice function is implementable (with inalienable evidence) if and only if some [costless extension](extended-outcome-spaces-and-costless-extensions.md) of it is implementable with alienable evidence on the extended outcome space. So making evidence alienable would not help the planner.

## Proof sketch

*Only if*: an implementing mechanism gives an implementable costless extension. *If*: suppose a mechanism implements a costless extension $\hat f$ with alienable evidence. Then $\hat f$ is Maskin-monotonic on the extended outcome space: if $(a, e) \in \hat f(\theta)$ is the outcome of an equilibrium at $\theta$ and no player's ranking of $(a, e_i)$ falls from $\theta$ to $\theta'$, every profitable deviation at $\theta'$ would have been profitable at $\theta$, so the profile is an equilibrium at $\theta'$ and $(a, e) \in \hat f(\theta')$. By the characterization by costless extensions $f$ is evidence-monotonic, so it is implementable in an economic environment with at least three players. The source argues instead through Maskin's theorem on the extended outcome space, using that every extension satisfies standard no veto power in an economic environment.

## Depends on

- [Mechanisms with evidence and Nash implementation](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)
- [Extended outcome spaces and costless extensions](extended-outcome-spaces-and-costless-extensions.md)

## Proof depends on

- [An implementable social choice function has an implementable costless extension](an-implementable-social-choice-function-has-an-implementable-costless-extension.md)
- [Evidence monotonicity is Maskin monotonicity of a costless extension](evidence-monotonicity-is-maskin-monotonicity-of-a-costless-extension.md)
- [Evidence monotonicity suffices in economic environments](../implementation-with-evidence/evidence-monotonicity-suffices-in-economic-environments.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 4, Corollary 2 (p. 340).
