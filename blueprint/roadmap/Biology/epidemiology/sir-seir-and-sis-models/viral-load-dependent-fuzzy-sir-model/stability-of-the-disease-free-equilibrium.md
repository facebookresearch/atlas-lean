# Stability of the disease-free equilibrium

This page asks when the infection-free state of the fuzzy SIR model for COVID-19 with vaccination, protocol adherence and treatment is locally asymptotically stable. The answer is given at each fixed viral load of an infective.

**Model.** Let $S, I, R \ge 0$ be population proportions and let $\Omega \ge 0$ denote the viral load of an infective. Fix a birth/death rate $\mu > 0$, vaccine effectiveness $\tau \in [0,1)$, adherence to health protocols $\pi \in [0,1)$ and treatment effectiveness $\theta \in [0,1]$, and put $c = (1-\tau)(1-\pi) > 0$. Transmission $\beta(\Omega) \ge 0$, recovery $\gamma(\Omega) \ge 0$ and disease-induced death $\mu_C(\Omega) \ge 0$ are functions of $\Omega$ (fuzzy membership functions), and

$$\begin{aligned}
\dot S &= \mu - c\,\beta(\Omega) S I - (\mu+\tau+\pi) S,\\
\dot I &= c\,\beta(\Omega) S I - \big(\mu + \mu_C(\Omega) + \theta + \gamma(\Omega)\big) I,\\
\dot R &= \big(\theta + \gamma(\Omega)\big) I + (\pi+\tau) S - \mu R.
\end{aligned}$$

Write $K(\Omega) = \theta + \mu_C(\Omega) + \gamma(\Omega) + \mu$. Write $E_0 = \left(\frac{\mu}{\pi+\tau+\mu},\, 0,\, \frac{\pi+\tau}{\pi+\tau+\mu}\right)$ for the disease-free equilibrium and $\mathfrak{R}_0(\Omega) = \frac{c\,\beta(\Omega)\,\mu}{(\pi+\tau+\mu)\,K(\Omega)}$ for the next-generation reproduction number.

**Theorem.** Fix $\Omega$. $E_0$ is locally asymptotically stable if $\mathfrak{R}_0(\Omega) < 1$ and unstable if $\mathfrak{R}_0(\Omega) > 1$.

## Depends on

- [Disease-free equilibrium of the fuzzy SIR model](disease-free-equilibrium-of-the-fuzzy-sir-model.md)
- [Basic reproduction number of the fuzzy SIR model](basic-reproduction-number-of-the-fuzzy-sir-model.md)

## Proof depends on

- [Disease-free equilibrium of the fuzzy SIR model](disease-free-equilibrium-of-the-fuzzy-sir-model.md)
- [Basic reproduction number of the fuzzy SIR model](basic-reproduction-number-of-the-fuzzy-sir-model.md)

## Expansion

At $E_0$ the Jacobian is block triangular with eigenvalues $-(\pi+\tau+\mu)$, $-\mu$ and $\lambda_3 = K(\Omega)\big(\mathfrak{R}_0(\Omega) - 1\big)$, which gives the theorem.

## Sources

- Muhammad Abdy, Syafruddin Side, Suwardi Annas, Wahyuddin Nur, Wahidah Sanusi, "An SIR epidemic model for COVID-19 spread with fuzzy parameter: the case of Indonesia", *Advances in Difference Equations* (2021), Section "Stability analysis", Theorem 1. <https://doi.org/10.1186/s13662-021-03263-6>. PMCID: PMC7877290.
