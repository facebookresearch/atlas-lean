# Endemic equilibrium of the fuzzy SIR model

This page locates the equilibrium with persisting infection in the fuzzy SIR model for COVID-19 with vaccination, protocol adherence and treatment. The equilibrium is found at each fixed viral load of an infective.

**Model.** Let $S, I, R \ge 0$ be population proportions and let $\Omega \ge 0$ denote the viral load of an infective. Fix a birth/death rate $\mu > 0$, vaccine effectiveness $\tau \in [0,1)$, adherence to health protocols $\pi \in [0,1)$ and treatment effectiveness $\theta \in [0,1]$, and put $c = (1-\tau)(1-\pi) > 0$. Transmission $\beta(\Omega) \ge 0$, recovery $\gamma(\Omega) \ge 0$ and disease-induced death $\mu_C(\Omega) \ge 0$ are functions of $\Omega$ (fuzzy membership functions), and

$$\begin{aligned}
\dot S &= \mu - c\,\beta(\Omega) S I - (\mu+\tau+\pi) S,\\
\dot I &= c\,\beta(\Omega) S I - \big(\mu + \mu_C(\Omega) + \theta + \gamma(\Omega)\big) I,\\
\dot R &= \big(\theta + \gamma(\Omega)\big) I + (\pi+\tau) S - \mu R.
\end{aligned}$$

Write $K(\Omega) = \theta + \mu_C(\Omega) + \gamma(\Omega) + \mu$, and write $\mathfrak{R}_0(\Omega) = \frac{c\,\beta(\Omega)\,\mu}{(\pi+\tau+\mu)\,K(\Omega)}$ for the next-generation reproduction number. An endemic equilibrium is an equilibrium $(S^*, I^*, R^*)$ of the system with infection present, $I^* \neq 0$; its recovered coordinate $R^*$ may be $0$.

**Lemma.** Fix $\Omega$. If $\mathfrak{R}_0(\Omega) > 1$ there is a unique endemic equilibrium with
$$S^* = \frac{K(\Omega)}{c\,\beta(\Omega)}, \qquad I^* = \frac{(\pi+\tau+\mu)\big(\mathfrak{R}_0(\Omega) - 1\big)}{c\,\beta(\Omega)}, \qquad R^* = \frac{(\theta+\gamma(\Omega)) I^* + (\pi+\tau) S^*}{\mu}.$$

## Depends on

- [Basic reproduction number of the fuzzy SIR model](basic-reproduction-number-of-the-fuzzy-sir-model.md)

## Proof depends on

- [Basic reproduction number of the fuzzy SIR model](basic-reproduction-number-of-the-fuzzy-sir-model.md)

## Sources

- Muhammad Abdy, Syafruddin Side, Suwardi Annas, Wahyuddin Nur, Wahidah Sanusi, "An SIR epidemic model for COVID-19 spread with fuzzy parameter: the case of Indonesia", *Advances in Difference Equations* (2021), Section "The endemic equilibrium point for the SIR fuzzy model", Equations (16)–(19). <https://doi.org/10.1186/s13662-021-03263-6>. PMCID: PMC7877290.
