# Proximal mediation formula for the natural direct and indirect effects

**Setting.** Observed data are $(X, Z, A, M, W, Y)$: baseline covariates $X$, a binary exposure $A \in \{0,1\}$, a mediator $M$
with values in a nonempty countable set $\mathcal S$, a real outcome $Y$, and two proxies $Z$ (exposure-inducing) and $W$ (outcome-inducing) of an unmeasured
confounder $U$, all defined on one probability space, with $X, U, Z, W$ in standard Borel spaces. Write $M(a)$ and $Y(a,m)$ for potential outcomes, $(m, \omega) \mapsto Y(a,m)(\omega)$ being jointly measurable for each $a$. The target is the cross-world mean $\psi = E[Y\{1, M(0)\}]$,
from which the natural direct effect $E[Y\{1,M(0)\}] - E[Y\{0,M(0)\}]$ and the natural indirect effect
$E[Y\{1,M(1)\}] - E[Y\{1,M(0)\}]$ follow.

**Assumptions.**
1. *Consistency:* $M(a) = M$ when $A = a$, and $Y(a,m) = Y$ when $A = a, M = m$.
2. *Positivity:* $\Pr(M = m \mid A,U,X) > 0$ for all $m \in \mathcal S$, and $0 < \Pr(A = 1 \mid U, X) < 1$, almost surely.
3. *Latent exchangeability:* $Y(a,m) \perp A \mid U,X$; $Y(a,m) \perp M(a) \mid A = a, U, X$; $M(a) \perp A \mid U, X$.
4. *Latent cross-world independence:* $Y(a,m) \perp M(a^*) \mid U, X$ for all $a, a^*$ and $m$.
5. *Proxies:* $Z \perp M(a) \mid A,U,X$; $Z \perp Y(a,m) \mid A, M(a), U, X$; $W \perp (A, Z) \mid M(a), U, X$; $W \perp M(a) \mid U, X$.
6. *Completeness within strata:* in the arm $A = 1$, for almost every fixed value of $(M, X)$, every measurable $g$ with $g(U)$ square-integrable in that stratum and $E\{g(U) \mid Z\} = 0$ there has $g(U) = 0$ there, almost surely; and the same holds in the arm $A = 0$ within the strata of $X$.
7. *Integrability:* $h_1$ and $h_0$ below are measurable; $Y$ is square-integrable given $A = 1$, $h_1(W, M, X)$ given either value of $A$, and $h_0(W, X)$ given $A = 0$; $h_0(W, X)$ and every $Y\{a, M(a')\}$ are integrable.

**Theorem.** Suppose there are measurable *outcome confounding bridge functions* $h_1(w, m, x)$ and $h_0(w, x)$ solving the integral equations

$$E(Y \mid Z, A=1, M, X) = \int h_1(w, M, X)\, dF(w \mid Z, A=1, M, X),$$

$$E\{h_1(W, M, X) \mid Z, A=0, X\} = \int h_0(w, X)\, dF(w \mid Z, A=0, X).$$

Then under Assumptions 1–7 the same equations hold with $Z$ replaced by $U$, and

$$\psi = E[Y\{1, M(0)\}] = \iint h_0(w, x)\, dF(w \mid x)\, dF(x),$$

so that the natural direct effect is $\psi - E[Y\{0,M(0)\}]$ and the natural indirect effect is $E[Y\{1,M(1)\}] - \psi$. Neither bridge function is assumed unique.

## Related topics

- [Complete Within Strata](complete-within-strata.md): within almost every fixed stratum, the conditional expectation operator given $Z$ is injective on square-integrable measurable functions of $U$.
- [Bridge Mean](bridge-mean.md): for each $x$, integrate $h_0(w, x)$ against the conditional law of $W$ given $X = x$, then integrate the result against the law of $X$.

## Sources

- O. Dukes, I. Shpitser, and E. J. Tchetgen Tchetgen, "Proximal mediation analysis", Biometrika (2023), <https://doi.org/10.1093/biomet/asad015>; accepted version in the journal's format <https://par.nsf.gov/servlets/purl/10428415>. Numbering of the published edition: Assumptions 1–6, Theorem 1 and Equations 2–6. The arXiv preprint (2109.11904) numbers these differently. The source states completeness pooled over strata; the Supplementary Material of the arXiv preprint, "Completeness", gives the stratum-wise form used above. The countable mediator space and Assumption 7 are this page's.
