# The propensity score is a balancing score that preserves strong ignorability

**Setting.** Each unit has covariates `$X$` taking values in a space `$\mathcal X$`, a binary treatment `$Z \in \{0, 1\}$` and potential
responses `$(r_1, r_0)$`. Work on a probability space whose underlying measurable space is standard Borel. The covariate space and the codomain of each balancing score are also standard Borel spaces. The covariates, treatment and potential responses are measurable, and both potential responses are real-valued and integrable.

The **propensity score** is a measurable version of `$e(x) = \Pr(Z = 1 \mid X = x)$`; this defining equality holds almost everywhere for the law of `$X$`. A measurable function `$b(X)$` is a **balancing score** if

$$X \perp Z \mid b(X),$$

i.e. the conditional law of `$X$` given `$b(X)$` is the same for treated and control units. Treatment assignment is **strongly ignorable
given** `$X$` if

$$(r_1, r_0) \perp Z \mid X \qquad \text{and} \qquad 0 < e(x) < 1 \ \text{ for all } x .$$

Conditional probabilities are represented by regular conditional distributions. For a score `$S=b(X)$`, the treatment-group conditional mean `$E\{r\mid S=s,Z=z\}$` is the conditional moment `$E\{r\,1_{\{Z=z\}}\mid S=s\}$`, obtained from the joint conditional distribution of `$(r,Z)$`, divided by `$\Pr(Z=z\mid S=s)$`. Division by zero and nonintegrable conditional moments use the value zero. The conclusions concerning these versions hold almost everywhere for the law of the conditioning score.

**Theorem.**
1. `$e(X)$` is a balancing score, and the finest balancing score `$b(X) = X$` is also one.
2. A measurable function `$b(X)$` is a balancing score if and only if `$b$` is finer than `$e$`, i.e. `$e(X) = f(b(X))$` almost surely for some measurable real-valued function `$f$`.
3. If treatment assignment is strongly ignorable given `$X$`, it is strongly ignorable given any measurable balancing score `$b(X)$`:
`$(r_1,r_0) \perp Z \mid b(X)$` and `$0 < \Pr(Z=1 \mid b(X)) < 1$` almost everywhere for the law of `$b(X)$`.
4. Consequently, under strong ignorability given `$X$`, for any measurable balancing score `$b$`,

$$E\{r_1 \mid b(X), Z = 1\} - E\{r_0 \mid b(X), Z = 0\} = E\{r_1 - r_0 \mid b(X)\},$$

almost everywhere for the law of `$b(X)$`. The difference on the left is integrable for that law, and averaging over the law of `$b(X)$` gives the average treatment effect `$E(r_1 - r_0)$`.

## Sources

- P. R. Rosenbaum and D. B. Rubin, "The Central Role of the Propensity Score in Observational Studies for Causal Effects", Biometrika (1983), <https://doi.org/10.1093/biomet/70.1.41>.
