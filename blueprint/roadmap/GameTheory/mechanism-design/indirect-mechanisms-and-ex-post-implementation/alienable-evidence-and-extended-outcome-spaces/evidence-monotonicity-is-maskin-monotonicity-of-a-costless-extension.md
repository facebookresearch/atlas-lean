# Evidence monotonicity is Maskin monotonicity of a costless extension

In the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md), a social choice function is [evidence-monotonic](../implementation-with-evidence/evidence-monotonicity.md) if and only if it has a [costless extension](extended-outcome-spaces-and-costless-extensions.md) that is Maskin-monotonic on the extended outcome space.

## Proof sketch

If $f$ is evidence-monotonic, take $e^{**}$ from the correspondence characterization and $\hat f = (f, e^{**})$, a costless extension by (1). If $(a, e) \in \hat f(\theta)$ and no player's ranking of $(a, e_i)$ falls from $\theta$ to $\theta'$, then since $a = f(\theta)$ property (2) gives $f(\theta') = f(\theta)$ and $e \in e^{**}(\theta')$, so $(a, e) \in \hat f(\theta')$. Conversely, if $\hat f = (f, e^{**})$ is a costless extension that is Maskin-monotonic, then $e^{**}$ satisfies (1) by costlessness and (2) by Maskin monotonicity applied to $(f(\theta), e)$, so $f$ is evidence-monotonic by the characterization.

## Depends on

- [Evidence monotonicity](../implementation-with-evidence/evidence-monotonicity.md)
- [Extended outcome spaces and costless extensions](extended-outcome-spaces-and-costless-extensions.md)

## Proof depends on

- [Evidence monotonicity with a correspondence of evidence profiles](evidence-monotonicity-with-a-correspondence-of-evidence-profiles.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 4, Theorem 4 (p. 339), and its proof in the Appendix (p. 351).
