# Efron's empirical null for large-scale inference

In the two-groups model, if the non-null density vanishes on an interval around the null centre, the log mixture density is exactly quadratic there, so central matching identifies an empirical normal null that replaces the theoretical one.

Let $z_1,\dots,z_m$ follow $f=\pi_0f_0+(1-\pi_0)f_1$ with empirical null $f_0=N(\delta_0,\sigma_0^2)$, $\sigma_0>0$, $\pi_0\in(0,1]$, and the zero assumption that $f_1=0$ on an interval $\mathcal{A}$ of positive length containing $\delta_0$.

**Theorem (Efron, 2004).** Under the hypotheses above

$$
\log f(z)=\log\frac{\pi_0}{\sqrt{2\pi}\,\sigma_0}-\frac{(z-\delta_0)^2}{2\sigma_0^2}\quad(z\in\mathcal{A}),
$$

so $(\delta_0,\sigma_0,\pi_0)$ are determined by $f$ on $\mathcal{A}$, and fitting a quadratic to a consistent estimate of $\log f$ on $\mathcal{A}$ (central matching) estimates them consistently. If $f_1$ is merely small on $\mathcal{A}$, central matching is an approximation with bias governed by the non-null mass there.

## Depends on

None.

## Proof depends on

- [Two-groups model](../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/two-groups-model.md)
- [Local fdr is the posterior null probability](../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/cond-exp-null-eq-local-fdr.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-groups model with a non-theoretical null.
2. Central matching and the zero assumption.
3. Consistency and effect on local fdr.

## Sources

- [B. Efron, *Large-scale simultaneous hypothesis testing: the choice of a null hypothesis*, Journal of the American Statistical Association 99 (2004), 96-104](https://doi.org/10.1198/016214504000000089)
- [B. Efron, Large-Scale Inference, Cambridge University Press (2010)](https://doi.org/10.1017/CBO9780511761362)
