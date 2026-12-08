# Evidence monotonicity and no veto power suffice with hard evidence

In a setting of hard evidence (the [environment with evidence](mechanisms-with-evidence-and-nash-implementation.md)) with at least three players, every [evidence-monotonic](evidence-monotonicity.md) social choice function that satisfies [no veto power](no-veto-power-with-evidence.md) is implementable. Since the environment without evidence is a hard-evidence setting in which all evidence is costless, this generalizes Maskin's sufficiency theorem.

## Proof sketch

Use the canonical mechanism from the sufficiency result for economic environments. The economic-environment assumption is used there only to rule out equilibria under its second and third rules. Suppose $(m, e)$ is such an equilibrium at the true state $\theta'$. Every player except possibly one must top-rank $(g(m, e), e_j)$ at $\theta'$, since otherwise he could move into the third rule and obtain a strictly better outcome; so no veto power gives $g(m, e) = f(\theta')$. With hard evidence, submitting evidence that is costly at $\theta'$ is strictly dominated, so $e \in E^\ell(\theta')$. Hence every equilibrium yields $f(\theta')$ with costless evidence.

## Depends on

- [Mechanisms with evidence and Nash implementation](mechanisms-with-evidence-and-nash-implementation.md)
- [Evidence monotonicity](evidence-monotonicity.md)
- [No veto power with evidence](no-veto-power-with-evidence.md)

## Proof depends on

- [Evidence monotonicity suffices in economic environments](evidence-monotonicity-suffices-in-economic-environments.md)

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 3, Theorem 3 and its proof (pp. 338–339).
