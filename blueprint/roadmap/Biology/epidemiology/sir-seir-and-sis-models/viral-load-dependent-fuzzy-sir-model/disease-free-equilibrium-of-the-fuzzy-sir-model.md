# Disease-free equilibrium of the fuzzy SIR model

This page identifies the equilibrium without infection in the fuzzy SIR model for COVID-19 with vaccination, protocol adherence and treatment. In this model, transmission, recovery and disease-induced death depend on the viral load of an infective.

**Model.** Let $S, I, R \ge 0$ be population proportions and let $\Omega \ge 0$ denote the viral load of an infective. Fix a birth/death rate $\mu > 0$, vaccine effectiveness $\tau \in [0,1)$, adherence to health protocols $\pi \in [0,1)$ and treatment effectiveness $\theta \in [0,1]$, and put $c = (1-\tau)(1-\pi) > 0$. Transmission $\beta(\Omega) \ge 0$, recovery $\gamma(\Omega) \ge 0$ and disease-induced death $\mu_C(\Omega) \ge 0$ are functions of $\Omega$ (fuzzy membership functions), and

$$\begin{aligned}
\dot S &= \mu - c\,\beta(\Omega) S I - (\mu+\tau+\pi) S,\\
\dot I &= c\,\beta(\Omega) S I - \big(\mu + \mu_C(\Omega) + \theta + \gamma(\Omega)\big) I,\\
\dot R &= \big(\theta + \gamma(\Omega)\big) I + (\pi+\tau) S - \mu R.
\end{aligned}$$

An equilibrium of this system with $I = 0$ is called disease-free.

**Lemma.** Fix $\Omega$. The disease-free equilibrium is $E_0 = \left(\frac{\mu}{\pi+\tau+\mu},\, 0,\, \frac{\pi+\tau}{\pi+\tau+\mu}\right)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Muhammad Abdy, Syafruddin Side, Suwardi Annas, Wahyuddin Nur, Wahidah Sanusi, "An SIR epidemic model for COVID-19 spread with fuzzy parameter: the case of Indonesia", *Advances in Difference Equations* (2021), Section "The disease-free equilibrium point for the SIR fuzzy model", Equation (15). <https://doi.org/10.1186/s13662-021-03263-6>. PMCID: PMC7877290.
