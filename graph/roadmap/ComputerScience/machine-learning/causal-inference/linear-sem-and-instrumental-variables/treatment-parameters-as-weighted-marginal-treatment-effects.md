# Heckman-Vytlacil: treatment parameters are weighted averages of the marginal treatment effect

In the latent index selection model, the average treatment effect, the effects on the treated and untreated, and local average effects are weighted averages of the marginal treatment effect, and linear instrumental variable estimands are weighted integrals of it whose weights can be negative.

**Theorem (Heckman–Vytlacil weights).** Fix a covariate value $x$ and work conditionally on $X=x$. Let $Y=DY(1)+(1-D)Y(0)$ with $D=\mathbf 1\{U_D\le P(Z)\}$, where $U_D$ is uniform on $[0,1]$, $Z$ is independent of $(U_D,Y(0),Y(1))$ given $X=x$, and $P(z)=P(D=1\mid Z=z,X=x)$. Assume $\mathbb E[|Y(0)|+|Y(1)|\mid X=x]<\infty$ and define $\mathrm{MTE}(x,u)=\mathbb E[Y(1)-Y(0)\mid X=x,U_D=u]$. Then

$$
\mathrm{ATE}(x)=\int_0^1\mathrm{MTE}(x,u)\,du,
$$

and, if $0<\mathbb E[P(Z)\mid X=x]<1$,

$$
\mathrm{TT}(x)=\int_0^1\mathrm{MTE}(x,u)\frac{P(P(Z)>u\mid X=x)}{\mathbb E[P(Z)\mid X=x]}du,\qquad \mathrm{TUT}(x)=\int_0^1\mathrm{MTE}(x,u)\frac{P(P(Z)\le u\mid X=x)}{1-\mathbb E[P(Z)\mid X=x]}du .
$$

For propensity values $p'<p$ in the support, the local average treatment effect between them is $\frac1{p-p'}\int_{p'}^{p}\mathrm{MTE}(x,u)\,du$. For a function $J$ of $Z$ with $\mathbb E[J(Z)^2\mid X=x]<\infty$, $\mathbb E[|J(Z)Y|\mid X=x]<\infty$ and $\operatorname{Cov}(J(Z),D\mid X=x)\neq0$, the IV estimand $\operatorname{Cov}(J(Z),Y\mid X=x)/\operatorname{Cov}(J(Z),D\mid X=x)$ equals $\int_0^1\mathrm{MTE}(x,u)\,\omega_J(x,u)\,du$ with

$$
\omega_J(x,u)=\frac{\mathbb E\big[(J(Z)-\mathbb E[J(Z)\mid X=x])\,\mathbf 1\{P(Z)>u\}\mid X=x\big]}{\operatorname{Cov}(J(Z),D\mid X=x)},\qquad \int_0^1\omega_J(x,u)\,du=1 .
$$

## Expansion

Each treatment parameter is an expectation of $Y(1)-Y(0)$ over a set of units described by $U_D$, so conditioning on $U_D=u$ and integrating gives the weights; IV estimands need not be the mean effect of any subgroup, since $\omega_J$ can change sign; for them, iterated expectations over $P(Z)$ and $D=\mathbf 1\{U_D\le P(Z)\}$ give $\omega_J$, and integrating $\mathbf 1\{P(Z)>u\}$ over $u$ returns $P(Z)$, so the weights integrate to one. A good expansion adds pages for the marginal treatment effect, the local instrumental variable identification $\mathrm{MTE}=\partial_p\,\mathbb E[Y\mid P(Z)=p,X=x]$ for almost every $p$ in an interval contained in the support of $P(Z)$, and each weight formula.

## Depends on

- [Compliers in a potential-outcomes model](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/compliers.md)
- [Reduced form: outcome difference is the complier-weighted effect](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/arm-mean-outcome-sub.md)
- [The propensity score is a balancing score](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete-propensity.md)

## Proof depends on

- [Compliers in a potential-outcomes model](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/compliers.md)
- [Reduced form: outcome difference is the complier-weighted effect](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/arm-mean-outcome-sub.md)
- [Vytlacil equivalence: LATE independence and monotonicity are equivalent to a latent index selection model](late-monotonicity-is-a-latent-index-model.md)

## Sources

- J. J. Heckman, E. Vytlacil, *Structural equations, treatment effects, and econometric policy evaluation*, Econometrica 73(3):669-738, 2005. Sections 3-4 (MTE and the weights for treatment parameters and IV estimands). <https://doi.org/10.1111/j.1468-0262.2005.00594.x>
