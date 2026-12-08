# An implementable social choice function has an implementable costless extension

In the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md), if a mechanism $(M, g)$ implements $f$, then the mechanism with $\hat M_i = M_i \times E_i$ and $\hat g(m, e) = (g(m, e), e)$ [implements with alienable evidence](extended-outcome-spaces-and-costless-extensions.md) the costless extension $\hat f = (f, \hat e)$ with $\hat e(\theta)$ $= \{e : (m, e) \in \mathrm{NE}(M, g, \theta) \text{ for some } m\}$. No assumption on the number of players or on the environment is needed.

## Proof sketch

Each player's payoff from a profile $(m, e)$ is $U_i(g(m, e), e_i, \theta)$ in both mechanisms and the strategy sets coincide, so the Nash equilibria coincide. The equilibrium outcomes of $(\hat M, \hat g)$ at $\theta$ are therefore the pairs $(g(m, e), e) = (f(\theta), e)$ with $e \in \hat e(\theta)$, and $\hat e(\theta) \subseteq E^\ell(\theta, f(\theta))$ by the second part of implementation; $\hat e(\theta)$ is nonempty because $f(\theta)$ is an equilibrium outcome.

## Depends on

- [Mechanisms with evidence and Nash implementation](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)
- [Extended outcome spaces and costless extensions](extended-outcome-spaces-and-costless-extensions.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 4, the paragraph after Corollary 2 (p. 340).
