# Endemic equilibrium of the two-dose SVEIR measles model

**Setting.** Consider the two-dose SVEIR measles model with parameters $N, \mu, \eta, \rho, \sigma, \omega, \beta, \alpha, \gamma > 0$ and $\delta \ge 0$,

$$
\begin{aligned}
S' &= \mu N - \beta S I - (\eta + \mu) S + \rho V_1, &
V_1' &= \eta S - (\rho + \sigma + \mu) V_1, \\
V_2' &= \sigma V_1 - (\omega + \mu) V_2, &
E' &= \beta S I - (\alpha + \mu) E, \\
I' &= \alpha E - (\gamma + \delta + \mu) I, & &
\end{aligned}
$$

with $D = (\eta + \mu)(\rho + \sigma + \mu) - \rho\eta > 0$ and basic reproduction number $\mathcal R_0 = \alpha\beta S^0/\big((\alpha + \mu)(\gamma + \delta + \mu)\big)$, where $S^0 = \mu N (\rho + \sigma + \mu)/D$.

**Proposition (existence and form).** An equilibrium with $I > 0$ exists if and only if $\mathcal R_0 > 1$, and it is then unique:

$$
S^* = \frac{(\alpha + \mu)(\gamma + \delta + \mu)}{\alpha \beta} = \frac{S^0}{\mathcal R_0}, \qquad
V_1^* = \frac{\eta S^*}{\rho + \sigma + \mu}, \qquad
V_2^* = \frac{\sigma \eta S^*}{(\omega + \mu)(\rho + \sigma + \mu)},
$$

$$
I^* = \frac{(\mathcal R_0 - 1)\, D}{\beta\, (\rho + \sigma + \mu)}, \qquad
E^* = \frac{(\gamma + \delta + \mu)\, I^*}{\alpha} .
$$

For $\mathcal R_0 > 1$ this equilibrium has $I^* > 0$ and lies in the closed [feasible region](feasible.md) $\{(S, V_1, V_2, E, I) : \text{every coordinate} \ge 0,\ S + V_1 + V_2 + E + I \le N\}$.

These values correct the source's Eq. (15), which prints $V_1^* = \eta S^*/(\rho + \delta + \mu)$ and $V_2^* = \sigma\eta S^*/\big((\omega + \mu)(\rho + \delta + \mu)\big)$, with $\delta$ in place of $\sigma$, and $I^*$ and $E^*$ without the factor $1/\beta$ (its $I^*$ reduces to $(\mathcal R_0 - 1)D/(\rho + \sigma + \mu)$).

**Characteristic polynomial.** At this equilibrium the Jacobian has the eigenvalue $-(\omega + \mu)$, and the remaining four eigenvalues are the roots of $\lambda^4 + a_3 \lambda^3 + a_2 \lambda^2 + a_1 \lambda + a_0$, where every $a_i$ is positive whenever $I^* > 0$, and in particular

$$
a_0 = \beta\, (\alpha + \mu)(\gamma + \delta + \mu)(\rho + \sigma + \mu)\, I^* , \qquad a_3 = \beta I^* + (\eta + \mu) + (\rho + \sigma + \mu) + (\alpha + \mu) + (\gamma + \delta + \mu).
$$

## Remarks

The source's claims beyond the statement above. Kuddus, Mohiuddin and Rahman (2021), Results, after Eq. (15): "if $\mathrm{R}_0>1$ then the endemic equilibrium $\mathrm{X}^*$ ... $\in \mathrm{D}$", with $\mathrm{D}$ of their Eq. (14) defined by $S + V_1 + V_2 + E + I = N$; Lemma 2: "*The endemic equilibrium* $\mathrm{X}^*$ *is locally asymptotically stable if* $\mathrm{R}_0>1$."; proof of Lemma 2: "$\mathrm{a}_3>0, \, \mathrm{a}_2>0, \, \mathrm{a}_1>0$ and $\mathrm{a}_0>0$ if $\mathrm{I}^*>0$ ... Hence, by the Routh–Hurwitz stability criterion, the endemic equilibrium point $\mathrm{X}^*$ is locally asymptotically stable for $\mathrm{R}_0>1$."

## Expansion

Statement prerequisites:

- [Reproduction number and disease-free threshold of the two-dose SVEIR measles model](reproduction-number-and-disease-free-threshold-of-the-two-dose-sveir-measles-model.md)

## Sources

- M. A. Kuddus, M. Mohiuddin, A. Rahman, "Mathematical analysis of a measles transmission dynamics model in Bangladesh with double dose vaccination", Scientific Reports 11 (2021), 16571; endemic equilibrium Eq. (15), Lemma 2 and the characteristic polynomial Eqs. (16) and (17). <https://doi.org/10.1038/s41598-021-95913-8> (PMCID: PMC8368032).
