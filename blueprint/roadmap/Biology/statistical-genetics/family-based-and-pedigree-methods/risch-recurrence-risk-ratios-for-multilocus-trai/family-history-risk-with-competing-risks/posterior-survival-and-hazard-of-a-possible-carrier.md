# Posterior survival and hazard of a possible carrier

Model the family of $n$ individuals with genotypes $X=(X_1,\dots,X_n)$ and onset ages $T=(T_1,\dots,T_n)$ as the Bayesian network

$$\mathbb P(X,T)=\prod_{j\in\mathcal F}\mathbb P(X_j)\prod_{j\notin\mathcal F}\mathbb P(X_j\mid X_{\mathrm{pat}(j)},X_{\mathrm{mat}(j)})\prod_{j=1}^n\mathbb P(T_j\mid X_j),$$

with $\mathcal F$ the founders: genotypes follow Mendelian transmission, and the onset ages are conditionally independent given the genotypes, each $T_j$ depending on the family only through $X_j$ (no frailty, polygenic or shared-environment effect). Let the age at disease onset $T_i$ of the individual $i$ of interest have survival function $S_1$ and hazard $\lambda_1$ if the individual is a carrier ($X_i\ne 00$, with the same law for every carrier genotype), and $S_0$, $\lambda_0$ otherwise. Suppose the individual is disease-free at age $\tau$, and let $\pi$ be the posterior probability that the individual is a carrier given the family history (which includes being disease-free at $\tau$). The family history records, for each member, an exact genotype or none, and, for each relative, no phenotype, being disease-free at a given age, or diagnosis at a given age, with likelihood the value at that age of a density of the finite part of the relative's onset law (onset laws are on $[0,\infty]$, so a mass at infinite age, never developing the disease, is allowed). Assume $\tau \ge 0$, $S_0(\tau) > 0$, $S_1(\tau) > 0$, that the family history together with being disease-free at $\tau$ has finite positive likelihood, and that each $\lambda_g \ge 0$ satisfies $S_g(\tau) - S_g(t) = \int_\tau^t S_g(u)\,\lambda_g(u)\,du$ for $t \ge \tau$; the posterior hazard $\lambda$ below is a hazard of $S$ in the same sense, and where $S(t) = 0$ its formula is read with $1/0 = 0$. Then for all $t \ge \tau$ the posterior survival and hazard are

$$S(t) = \pi\,\frac{S_1(t)}{S_1(\tau)} + (1 - \pi)\,\frac{S_0(t)}{S_0(\tau)},$$

$$\lambda(t) = \frac{1}{S(t)}\Bigl(\pi\,\frac{S_1(t)}{S_1(\tau)}\,\lambda_1(t) + (1 - \pi)\,\frac{S_0(t)}{S_0(\tau)}\,\lambda_0(t)\Bigr).$$

Where $S(t) > 0$, the posterior hazard is the mixture $\lambda(t) = w(t)\,\lambda_1(t) + (1 - w(t))\,\lambda_0(t)$, where $w(t) = \pi\,\frac{S_1(t)}{S_1(\tau)}\big/S(t)$ is the posterior probability that the individual is a carrier given the family history and being disease-free at age $t$; if $\lambda_0(t) \le \lambda_1(t)$ for all $t \ge \tau$, then $w$ is nonincreasing on the ages $t \ge \tau$ with $S(t) > 0$.

## Remarks

The source's claims beyond the statement above. Nuel, Lefebvre and Bouaziz (2017), Section 2.2, after Theorem 1: "Using Theorem 1, it is therefore possible to obtain $\mathbb P(\mathrm{FH})$ and *all* $\mathbb P(X_i\mid\mathrm{FH})$ by just recursively computing once all forward and backward quantities."

## Expansion

Condition on the genotype: by the factorization, $T_i$ is conditionally independent of the rest of the family history given $X_i$, so given carrier status and the family history the residual survival from $\tau$ is $S_1(t)/S_1(\tau)$ (or $S_0(t)/S_0(\tau)$), and the law of total probability with weights $\pi, 1 - \pi$ gives $S(t)$. The hazard is $-S'(t)/S(t)$, and $-\frac{d}{dt}S_g(t) = \lambda_g(t)S_g(t)$ gives the mixture form.

## Sources

- G. Nuel, A. Lefebvre and O. Bouaziz, "Computing individual risks based on family history in genetic disease in the presence of competing risks", Computational and Mathematical Methods in Medicine 2017 (2017) 9193630, <https://doi.org/10.1155/2017/9193630>, PMCID PMC5700554. Section 2.1, Equation (1) (conditional independence of the $T_i$ given the genotypes); Section 2.2, Theorem 1 (posterior genotype distribution by forward–backward recursions); Section 2.3, Theorem 2 (Equations (9)–(10)).
