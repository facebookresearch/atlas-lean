# Identification under restricted violations of parallel trends

When the difference in trends $\delta$ of an [event-study decomposition](event-study-decomposition.md) is only known to lie in a set $\Delta$, the identified set of a linear combination $\theta = l^{\top}\tau_{\mathrm{post}}$ of post-treatment effects is the set of values $l^{\top}\beta_{\mathrm{post}} - l^{\top}\delta_{\mathrm{post}}$ over admissible $\delta \in \Delta$ whose pre-treatment block equals the identified $\beta_{\mathrm{pre}}$; for closed convex $\Delta$ it is the interval between $l^{\top}\beta_{\mathrm{post}}$ minus the largest and the smallest admissible post-treatment bias, the optima of two linear programs, when these optima exist; and for a finite union of restrictions it is the union of the identified sets.

## Idea

Difference-in-differences replaces the untestable assumption of exactly parallel trends by a researcher-chosen class of possible trend violations, often calibrated by the observed pre-trends: post-treatment changes at most $\bar M$ times the largest pre-treatment change, or a differential trend whose slope changes by at most $M$ per period. Because the pre-treatment coefficients identify $\delta_{\mathrm{pre}}$, the restriction pins down how large the post-treatment bias can be, and the treatment effect is bounded by subtracting the worst cases. Reporting the bounds for growing $\bar M$ or $M$ is a sensitivity analysis in the partial-identification tradition: it shows how much must be assumed about trends to reach a conclusion.

## Statements

- [Identified set under restricted violations of parallel trends](identified-set-under-trend-restrictions.md)
- [Event-study causal decomposition and its identified set](event-study-decomposition.md): the model, target and identified set
- [Relative-magnitude, smoothness and sign restrictions on differential trends](trend-restriction-classes.md): the standard choices of $\Delta$
- [Polyhedral trend restrictions](polyhedral-trend-restrictions.md): restrictions given by finitely many linear inequalities, and the combined classes
- [Smoothness and sign restrictions are polyhedra, and relative-magnitude restrictions are finite unions of polyhedra](polyhedral-representation-of-trend-restrictions.md)
- [Identified set under a polyhedral restriction as the values of a linear program](identified-set-as-linear-program.md)

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>, Sections 2 and 3.5.1.
