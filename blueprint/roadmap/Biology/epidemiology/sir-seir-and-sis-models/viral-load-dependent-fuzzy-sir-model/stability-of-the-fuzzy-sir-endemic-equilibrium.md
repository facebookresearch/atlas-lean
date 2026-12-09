# Stability of the fuzzy SIR endemic equilibrium

This page asks whether the equilibrium with persisting infection in the fuzzy SIR model for COVID-19 with vaccination, protocol adherence and treatment attracts nearby states. The question is posed at each fixed viral load of an infective.

**Model.** Let $S, I, R \ge 0$ be population proportions and let $\Omega \ge 0$ denote the viral load of an infective. Fix a birth/death rate $\mu > 0$, vaccine effectiveness $\tau \in [0,1)$, adherence to health protocols $\pi \in [0,1)$ and treatment effectiveness $\theta \in [0,1]$, and put $c = (1-\tau)(1-\pi) > 0$. Transmission $\beta(\Omega) \ge 0$, recovery $\gamma(\Omega) \ge 0$ and disease-induced death $\mu_C(\Omega) \ge 0$ are functions of $\Omega$ (fuzzy membership functions), and

$$\begin{aligned}
\dot S &= \mu - c\,\beta(\Omega) S I - (\mu+\tau+\pi) S,\\
\dot I &= c\,\beta(\Omega) S I - \big(\mu + \mu_C(\Omega) + \theta + \gamma(\Omega)\big) I,\\
\dot R &= \big(\theta + \gamma(\Omega)\big) I + (\pi+\tau) S - \mu R.
\end{aligned}$$

Write $K(\Omega) = \theta + \mu_C(\Omega) + \gamma(\Omega) + \mu$, and write $\mathfrak{R}_0(\Omega) = \frac{c\,\beta(\Omega)\,\mu}{(\pi+\tau+\mu)\,K(\Omega)}$ for the next-generation reproduction number. The endemic equilibrium is the point $(S^*, I^*, R^*)$ with $S^* = \frac{K(\Omega)}{c\,\beta(\Omega)}$, $I^* = \frac{(\pi+\tau+\mu)\big(\mathfrak{R}_0(\Omega) - 1\big)}{c\,\beta(\Omega)}$ and $R^* = \frac{(\theta+\gamma(\Omega)) I^* + (\pi+\tau) S^*}{\mu}$.

**Theorem.** Fix $\Omega$ with $\mathfrak{R}_0(\Omega) > 1$. The endemic equilibrium $(S^*, I^*, R^*)$ is a rest point of the system, and it is locally asymptotically stable.

## Depends on

- [Basic reproduction number of the fuzzy SIR model](basic-reproduction-number-of-the-fuzzy-sir-model.md)
- [Endemic equilibrium of the fuzzy SIR model](endemic-equilibrium-of-the-fuzzy-sir-model.md)

## Proof depends on

- [Endemic equilibrium of the fuzzy SIR model](endemic-equilibrium-of-the-fuzzy-sir-model.md)

## Expansion

At the endemic point $c\beta S^* = K$, so the $(I,I)$ entry of the Jacobian vanishes and the $(S,I)$ block has trace $-(\pi+\tau+\mu)\mathfrak{R}_0$ and determinant $(\pi+\tau+\mu) K (\mathfrak{R}_0 - 1)$; by Routh–Hurwitz both eigenvalues have negative real part when $\mathfrak{R}_0 > 1$, and the third eigenvalue is $-\mu$.

## Sources

- Muhammad Abdy, Syafruddin Side, Suwardi Annas, Wahyuddin Nur, Wahidah Sanusi, "An SIR epidemic model for COVID-19 spread with fuzzy parameter: the case of Indonesia", *Advances in Difference Equations* (2021), Section "Stability analysis", Theorem 2. <https://doi.org/10.1186/s13662-021-03263-6>. PMCID: PMC7877290.
