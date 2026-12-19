# Vytlacil equivalence: LATE independence and monotonicity are equivalent to a latent index selection model

The local average treatment effect assumptions of instrument independence and monotonicity are observationally equivalent to a nonparametric latent index model of treatment selection.

**Theorem (Vytlacil equivalence).** Let $Z$ be an instrument with values in a measurable space $\mathcal Z$, $\{D(z)\}_{z\in\mathcal Z}$ potential treatments in $\{0,1\}$ jointly measurable in $(z,\omega)$, and $Y(0),Y(1)$ potential outcomes, with observed $D=D(Z)$ and $Y=Y(D)$. The following two models generate the same set of joint laws of the observables $(Y,D,Z)$:

1. (Imbens–Angrist) $Z$ is independent of $(Y(0),Y(1),\{D(z)\}_{z\in\mathcal Z})$, and for all $z,z'\in\mathcal Z$ either $D(z)\ge D(z')$ almost surely or $D(z)\le D(z')$ almost surely;
2. (latent index) $D(z)=\mathbf 1\{\mu(z)\ge U\}$ for a measurable $\mu$ and a random variable $U$ such that $Z$ is independent of $(U,Y(0),Y(1))$.

Under either model, for instrument values $z,z'$ with $P(Z=z)>0$, $P(Z=z')>0$, $\mathbb E|Y|<\infty$ and $p(z)=P(D=1\mid Z=z)>p(z')$, the Wald ratio

$$
\frac{\mathbb E[Y\mid Z=z]-\mathbb E[Y\mid Z=z']}{p(z)-p(z')}
$$

equals $\mathbb E[Y(1)-Y(0)\mid D(z)=1,D(z')=0]$, the average effect for units induced into treatment by moving the instrument from $z'$ to $z$, which in the latent index model is the set $\{\mu(z')<U\le\mu(z)\}$.

## Expansion

From the latent index model, monotonicity holds because $D(z)$ is a threshold in $\mu(z)$. Conversely, monotonicity orders the instrument values by the propensity $p(z)$, so one can construct $U$ as the position of a unit in the induced ordering of compliance types, with a uniform tie-break, and take $\mu(z)=p(z)$. The Wald identity, already on the graph as the LATE result for a binary instrument, then holds for each pair of supported instrument values. A good expansion adds pages for compliance types with multiple instrument values, the construction of $U$, and the pairwise Wald identity.

## Depends on

- [Compliers in a potential-outcomes model](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/compliers.md)
- [Exclusion restriction for an instrument](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/exclusion.md)
- [Reduced form: outcome difference is the complier-weighted effect](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/arm-mean-outcome-sub.md)
- [First stage: treatment-rate difference equals complier share](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/arm-mean-treated-sub.md)

## Proof depends on

- [Compliers in a potential-outcomes model](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/compliers.md)
- [Exclusion restriction for an instrument](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/exclusion.md)
- [Reduced form: outcome difference is the complier-weighted effect](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/arm-mean-outcome-sub.md)
- [First stage: treatment-rate difference equals complier share](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/arm-mean-treated-sub.md)

## Sources

- E. Vytlacil, *Independence, monotonicity, and latent index models: an equivalence result*, Econometrica 70(1):331-341, 2002. Main theorem (Section 2). <https://doi.org/10.1111/1468-0262.00277>
